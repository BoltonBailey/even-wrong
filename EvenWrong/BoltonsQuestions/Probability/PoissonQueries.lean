/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.BoltonsQuestions.Geometry.PlaneRegion
public import VCVio.OracleComp.Coercions.Add.Basic
public import VCVio.OracleComp.EvalDist
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-! # A lazy data structure for a Poisson process on the plane

This file is meant to capture a question I have
about making a data structure to handle sampling a Poisson process on a plane.

I want it to be possible to query the structure with a polygon in the plane,
and the structure returns a count (and also updates some internal state)
so that across all queries, the probability distribution over results returned
are consistent with counts coming from intersecting each polygon with a
preexisting Poisson process in the plane.

Side note: Of course in order to do this,
the structure has to at least be able to sample a univariate Poisson distribution
(in order to return something for the first query, for example).
Awkwardly, if the first query has unit area (so Poisson with mean 1),
the probabilities are not rational numbers.
So to make this possible, we formalize the structure as having access to the ability
to generically query poisson random variables on rational means, along with any uniform die roll.

An approach to this would be the following:

1. Maintain a collection of bounded polygons,
  with information on the number of points in each region
2. When a new polygon is queried,
  refine all polygons so that the boundaries do not straddle the edges of the new query.
  Do this by subdividing polygons and subdividing the count of the larger polygon amongst its
  subpolygons by binomial distribution, respecting the relative areas.
3. If any area of the new query falls outside what has been queried before,
  do a new Poisson draw for that.

The main **Question**s this file was designed to answer are:

1. Can we make the above precise, in terms of the vcvio query model, and how the polygons are
  subdivided and tracked.
2. In what senses is this optimal?

TODOs include checking the AI has done this right
TODO: What field for the polygon vertices? ℚ? Algebraic?
[E, L](https://timothychow.net/closedform.pdf), some abstract computable field?


-/

@[expose] public section

namespace PoissonQueries

open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open PlaneRegion (toSet polygon inter diff area)
open scoped ENNReal NNReal NNRat

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {R : Type}

/-! ## Oracles for weightings of the plane -/

/-- The interface of queries with answers in `M`. Here `R` is a computable representation of
regions of the plane, such as `PolygonalRegion`. -/
abbrev regionSpec (R M : Type) : OracleSpec R := R →ₒ M

/-- A stateful oracle answering queries in `R` with values in `M`, using the effects of the monad
`m` (for example, access to sources of randomness). -/
structure RegionOracle (R : Type) (m : Type → Type) (M : Type) where
  /-- The internal state. -/
  State : Type
  /-- The state before any queries. -/
  init : State
  /-- Answer a query and update the state. -/
  impl : QueryImpl (regionSpec R M) (StateT State m)

/-- Ask a list of queries in order, returning the answers. -/
def askAll {M : Type} : {n : ℕ} → (Fin n → R) → OracleComp (regionSpec R M) (Fin n → M)
  | 0, _ => pure Fin.elim0
  | _ + 1, qs => do
    let a ← (regionSpec R M).query (qs 0)
    let as ← askAll (Fin.tail qs)
    pure (Fin.cons a as)

namespace RegionOracle

section Defs

variable {m : Type → Type} [Monad m] {M : Type}

/-- Run a client, which may choose its queries adaptively, against the oracle. -/
def run (O : RegionOracle R m M) {α : Type} (A : OracleComp (regionSpec R M) α) : m α :=
  (simulateQ O.impl A).run' O.init

variable [EvalDistSemantics m] [MeasurableSpace M]

/-- The joint distribution of the answers to queries asked in the given order. -/
noncomputable def law (O : RegionOracle R m M) {n : ℕ} (qs : Fin n → R) :
    Measure (Fin n → M) :=
  𝒟[O.run (askAll qs)]

/-- **Coherence.** Asking the queries in another order gives the same joint distribution, once each
answer is matched to its query. -/
def IsCoherent (O : RegionOracle R m M) : Prop :=
  ∀ (n : ℕ) (qs : Fin n → R) (π : Equiv.Perm (Fin n)),
    O.law (qs ∘ π) = (O.law qs).map (· ∘ π)

/-- Asking a query again gives the same answer, whatever was asked in between. -/
def IsRepeatable (O : RegionOracle R m M) : Prop :=
  ∀ (n : ℕ) (qs : Fin n → R) (i j : Fin n), qs i = qs j → ∀ᵐ a ∂O.law qs, a i = a j

/-- The answers add up over regions which do not overlap. -/
structure IsAdditive [PlaneRegion R] [AddCommMonoid M] (O : RegionOracle R m M) : Prop where
  /-- Regions without area have weight zero. -/
  null : ∀ (n : ℕ) (qs : Fin n → R) (i : Fin n), area (qs i) = 0 → ∀ᵐ a ∂O.law qs, a i = 0
  /-- If `u` is the union of `i` and `j`, which do not overlap, then its weight is their sum. -/
  union : ∀ (n : ℕ) (qs : Fin n → R) (i j u : Fin n), area (inter (qs i) (qs j)) = 0 →
    toSet (qs u) =ᵐ[volume] (toSet (qs i) ∪ toSet (qs j) : Set ℝ²) →
    ∀ᵐ a ∂O.law qs, a u = a i + a j

/-- The oracle answers as if a value `X q` for every query `q` had been sampled in advance. -/
structure Realizes (O : RegionOracle R m M) {Ω : Type*} [MeasurableSpace Ω]
    (X : R → Ω → M) (P : Measure Ω) : Prop where
  /-- The values are random variables. -/
  aemeasurable : ∀ q, AEMeasurable (X q) P
  /-- The answers have the joint distribution of the values. -/
  law_eq : ∀ (n : ℕ) (qs : Fin n → R), O.law qs = P.map fun ω i => X (qs i) ω

/-- Answers sampled in advance do not depend on the order in which they are read. -/
theorem Realizes.isCoherent {O : RegionOracle R m M} {Ω : Type*} [MeasurableSpace Ω]
    {X : R → Ω → M} {P : Measure Ω} (h : O.Realizes X P) : O.IsCoherent := by
  intro n qs π
  rw [h.law_eq, h.law_eq, AEMeasurable.map_map_of_aemeasurable
    (Measurable.aemeasurable (by fun_prop)) (AEMeasurable.of_eval fun i => h.aemeasurable _)]
  rfl

/-- Answers sampled in advance do not change when read again. -/
theorem Realizes.isRepeatable [MeasurableEq M] {O : RegionOracle R m M} {Ω : Type*}
    [MeasurableSpace Ω] {X : R → Ω → M} {P : Measure Ω} (h : O.Realizes X P) :
    O.IsRepeatable := by
  intro n qs i j hij
  rw [h.law_eq, ae_map_iff (AEMeasurable.of_eval fun i => h.aemeasurable _)
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))]
  simp [hij]

end Defs

/-! ### What coherence means -/

section Coherence

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} [spec.AnswerMeasure] {M : Type} [MeasurableSpace M]

/-- The stateless oracle drawing a fresh answer to every query. -/
def fresh (draw : R → OracleComp spec M) : RegionOracle R (OracleComp spec) M where
  State := Unit
  init := ()
  impl q := StateT.lift (draw q)

/-- Fresh answers are independent, so their order does not matter. -/
theorem fresh_isCoherent (draw : R → OracleComp spec M) : (fresh draw).IsCoherent := by
  sorry

/-- Fresh answers are only repeatable if they are deterministic, so coherence does not imply
repeatability. -/
theorem fresh_isRepeatable_iff [StandardBorelSpace M] (draw : R → OracleComp spec M) :
    (fresh draw).IsRepeatable ↔ ∀ q, ∃ x, 𝒟[draw q] = Measure.dirac x := by
  sorry

/-- The coherent and repeatable oracles are those which could have sampled a value for every query
in advance, by the Kolmogorov extension theorem. -/
theorem isCoherent_and_isRepeatable_iff [StandardBorelSpace M]
    (O : RegionOracle R (OracleComp spec) M) :
    O.IsCoherent ∧ O.IsRepeatable ↔
      ∃ P : Measure (R → M), IsProbabilityMeasure P ∧ O.Realizes (fun q w => w q) P := by
  sorry

/-- The queries in `IsCoherent` are fixed in advance, but nothing more can be learned by choosing
them adaptively: any client sees what it would if the values had been sampled in advance. -/
theorem Realizes.evalDist_run [Countable M] [DiscreteMeasurableSpace M]
    {O : RegionOracle R (OracleComp spec) M} {Ω : Type*} [MeasurableSpace Ω] {X : R → Ω → M}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : O.Realizes X P) {α : Type} [MeasurableSpace α]
    (A : OracleComp (regionSpec R M) α) :
    𝒟[O.run A] = P.map fun ω => evalWithAnswerFn (spec := regionSpec R M) (fun q => X q ω) A := by
  sorry

end Coherence

end RegionOracle

/-! ## Sampling oracles -/

/-- An oracle for sampling a Poisson distribution of a given rational mean. -/
abbrev poissonSpec : OracleSpec ℚ≥0 := ℚ≥0 →ₒ ℕ

/-- The intended distributions of the Poisson samples. -/
noncomputable instance : OracleSpec.AnswerMeasure poissonSpec where
  toMeasure mean := poissonMeasure (mean : ℝ≥0)
  isProbabilityMeasure _ := inferInstance

/-- The sampling oracles: any uniform die roll (`unifSpec`), plus Poisson draws on rational
means. -/
abbrev sampleSpec := unifSpec + poissonSpec

/-- Sample a Bernoulli trial of rational probability `p ∈ [0, 1]` using a single uniform die
roll. -/
def sampleBernoulli (p : ℚ) : OracleComp unifSpec Bool := do
  let r ← unifSpec.query (p.den - 1)
  pure (decide ((r : ℕ) < p.num.toNat))

/-- Sample `Binomial(n, p)` for a rational probability `p ∈ [0, 1]` using `n` uniform die
rolls. -/
def sampleBinomial : ℕ → ℚ → OracleComp unifSpec ℕ
  | 0, _ => pure 0
  | n + 1, p => do
    let b ← sampleBernoulli p
    let k ← sampleBinomial n p
    pure (if b then k + 1 else k)

/-! ## The lazy Poisson oracle -/

/-- A region of the plane with a known count of points. -/
structure Cell (R : Type) where
  /-- The region. -/
  region : R
  /-- The number of points in the region. -/
  count : ℕ

/-- The state of the oracle. The regions do not overlap and have positive area. -/
abbrev State (R : Type) := List (Cell R)

variable [PlaneRegion R]

/-- Split a cell along the query `Q`: the new cells and the count falling inside `Q`. -/
def splitCell (Q : R) (c : Cell R) : OracleComp sampleSpec (List (Cell R) × ℕ) := do
  let inside := inter c.region Q
  let k ← liftComp (sampleBinomial c.count (area inside / area c.region : ℚ≥0)) sampleSpec
  pure ([⟨inside, k⟩, ⟨diff c.region Q, c.count - k⟩], k)

/-- Split every cell along the query `Q`: the new cells and the count falling inside `Q`. -/
def splitAll (Q : R) : State R → OracleComp sampleSpec (State R × ℕ)
  | [] => pure ([], 0)
  | c :: cs => do
    let a ← splitCell Q c
    let b ← splitAll Q cs
    pure (a.1 ++ b.1, a.2 + b.2)

/-- The part of the query `Q` outside of the regions queried so far. -/
def outside (Q : R) (σ : State R) : R :=
  σ.foldl (fun r c => diff r c.region) Q

/-- Answer a query in a process of rational intensity `rate`, returning the count inside `Q`.
Regions of zero area are dropped, since they almost surely contain no points; otherwise the number
of regions would double with every query. -/
def lazyAnswer (rate : ℚ≥0) (Q : R) : StateT (State R) (OracleComp sampleSpec) ℕ := do
  let σ ← get
  let a ← splitAll Q σ
  let new := outside Q σ
  let k : ℕ ← liftComp (poissonSpec.query (rate * area new) : OracleComp poissonSpec ℕ) sampleSpec
  set ((⟨new, k⟩ :: a.1).filter fun c => 0 < area c.region)
  pure (a.2 + k)

variable (R) in
/-- The lazy oracle for the counts of a Poisson process of rational intensity `rate`. -/
def lazyPoisson (rate : ℚ≥0) : RegionOracle R (OracleComp sampleSpec) ℕ where
  State := State R
  init := []
  impl Q := lazyAnswer rate Q

/-! ## Correctness -/

/-- `N` gives the counts of a Poisson process of intensity `rate` on sets of finite area. -/
structure IsPoissonCounts {Ω : Type*} [MeasurableSpace Ω] (rate : ℝ≥0) (N : Set ℝ² → Ω → ℕ)
    (P : Measure Ω) : Prop where
  /-- Counts are Poisson with mean proportional to area. -/
  map_eq : ∀ A, MeasurableSet A → volume A ≠ ∞ →
    P.map (N A) = poissonMeasure (rate * (volume A).toNNReal)
  /-- The counts in disjoint regions are independent. -/
  iIndepFun : ∀ {ι : Type} [Fintype ι] (A : ι → Set ℝ²), (∀ i, MeasurableSet (A i)) →
    (∀ i, volume (A i) ≠ ∞) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    iIndepFun (fun i => N (A i)) P
  /-- Counts add up over disjoint regions. -/
  add : ∀ A B, MeasurableSet A → MeasurableSet B → volume A ≠ ∞ → volume B ≠ ∞ → Disjoint A B →
    ∀ᵐ ω ∂P, N (A ∪ B) ω = N A ω + N B ω

/-- Poisson processes exist. -/
theorem exists_isPoissonCounts (rate : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Set ℝ² → Ω → ℕ),
      IsProbabilityMeasure P ∧ IsPoissonCounts rate N P := by
  sorry

/-- **Correctness.** The oracle's answers have the same joint law as the counts of a true Poisson
process. -/
theorem lazyPoisson_realizes {Ω : Type*} [MeasurableSpace Ω] {rate : ℚ≥0} {N : Set ℝ² → Ω → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : IsPoissonCounts (rate : ℝ≥0) N P) :
    (lazyPoisson R rate).Realizes (fun q => N (toSet q)) P := by
  sorry

/-- The lazy Poisson oracle is coherent. -/
theorem lazyPoisson_isCoherent (rate : ℚ≥0) : (lazyPoisson R rate).IsCoherent := by
  obtain ⟨Ω, _, P, N, _, hN⟩ := exists_isPoissonCounts (rate : ℝ≥0)
  exact (lazyPoisson_realizes hN).isCoherent

/-- The lazy Poisson oracle is repeatable. -/
theorem lazyPoisson_isRepeatable (rate : ℚ≥0) : (lazyPoisson R rate).IsRepeatable := by
  obtain ⟨Ω, _, P, N, _, hN⟩ := exists_isPoissonCounts (rate : ℝ≥0)
  exact (lazyPoisson_realizes hN).isRepeatable

/-- The counts of the lazy Poisson oracle add up. -/
theorem lazyPoisson_isAdditive (rate : ℚ≥0) : (lazyPoisson R rate).IsAdditive := by
  sorry

/-! ## Cost of the lazy Poisson oracle -/

variable (R) in
/-- The possible states after answering the polygons `Vs` in order. -/
def finalStates (rate : ℚ≥0) (Vs : List (List (ℚ × ℚ))) : Set (State R) :=
  support (Prod.snd <$> (Vs.mapM fun V => lazyAnswer rate (polygon V : R)).run [])

/-- `k` lines cut the plane in at most `1 + k + (k choose 2)` parts, and the boundaries of the
polygons lie on at most as many lines as they have vertices. This counts regions, not the size of
their representations. -/
theorem length_le_of_mem_finalStates (rate : ℚ≥0) (Vs : List (List (ℚ × ℚ))) (σ : State R)
    (hσ : σ ∈ finalStates R rate Vs) :
    σ.length ≤ 1 + (Vs.map List.length).sum + (Vs.map List.length).sum.choose 2 := by
  sorry

/-- The quadratic bound on the number of regions is tight up to a constant, for this oracle. -/
theorem exists_length_ge_of_mem_finalStates (rate : ℚ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ Vs : List (List (ℚ × ℚ)), (Vs.map List.length).sum = 3 * k ∧
      ∀ σ ∈ finalStates R rate Vs, c * (k : ℝ) ^ 2 ≤ σ.length := by
  sorry

end PoissonQueries
