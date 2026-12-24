/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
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



-/

@[expose] public section

namespace PoissonQueries

open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open scoped ENNReal NNReal NNRat

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Embed a rational point into the plane. -/
noncomputable def toPlane (v : Fin 2 → ℚ) : ℝ² :=
  WithLp.toLp 2 fun i => (v i : ℝ)

/-- A convex polygon with rational vertices. -/
noncomputable def polygon (vertices : Finset (Fin 2 → ℚ)) : Set ℝ² :=
  convexHull ℝ (toPlane '' (vertices : Set (Fin 2 → ℚ)))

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

/-- The rational value of a real number, or `0` if it is irrational. -/
noncomputable def realToRat (x : ℝ) : ℚ :=
  open Classical in if h : ∃ q : ℚ, (q : ℝ) = x then h.choose else 0

/-- The nonnegative rational value of an extended nonnegative real, or `0` if it is not a
nonnegative rational. -/
noncomputable def ennrealToNNRat (x : ℝ≥0∞) : ℚ≥0 :=
  open Classical in if h : ∃ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) = x then h.choose else 0

/-! ## The structure -/

/-- A region of the plane with a known count of points. -/
structure Cell where
  /-- The region. -/
  region : Set ℝ²
  /-- The number of points in the region. -/
  count : ℕ

/-- The state of the structure. -/
abbrev State := List Cell

/-- Split a cell along the query `Q`: the new cells and the count falling inside `Q`. -/
noncomputable def splitCell (Q : Set ℝ²) (c : Cell) : OracleComp sampleSpec (List Cell × ℕ) := do
  let p := realToRat (volume.real (c.region ∩ Q) / volume.real c.region)
  let k ← liftComp (sampleBinomial c.count p) sampleSpec
  pure ([⟨c.region ∩ Q, k⟩, ⟨c.region \ Q, c.count - k⟩], k)

/-- Split every cell along the query `Q`: the new cells and the count falling inside `Q`. -/
noncomputable def splitAll (Q : Set ℝ²) : State → OracleComp sampleSpec (State × ℕ)
  | [] => pure ([], 0)
  | c :: cs => do
    let a ← splitCell Q c
    let b ← splitAll Q cs
    pure (a.1 ++ b.1, a.2 + b.2)

/-- The part of the query `Q` outside of the regions queried so far. -/
def outside (Q : Set ℝ²) (σ : State) : Set ℝ² :=
  Q \ ⋃ c ∈ σ, c.region

/-- Answer a query in a process of rational intensity `rate`, returning the count inside `Q`. -/
noncomputable def query (rate : ℚ≥0) (Q : Set ℝ²) : StateT State (OracleComp sampleSpec) ℕ := do
  let σ ← get
  let a ← splitAll Q σ
  let k : ℕ ← liftComp (poissonSpec.query (rate * ennrealToNNRat (volume (outside Q σ))) :
    OracleComp poissonSpec ℕ) sampleSpec
  set (⟨outside Q σ, k⟩ :: a.1)
  pure (a.2 + k)

/-- Answer a list of queries in turn, starting from the empty state. -/
noncomputable def run (rate : ℚ≥0) (Qs : List (Set ℝ²)) : OracleComp sampleSpec (List ℕ) :=
  (Qs.mapM (query rate)).run' []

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

/-- **Correctness.** The structure's answers to any list of rational polygons have the same joint
law as the counts of a true Poisson process. -/
theorem probOutput_run_eq {Ω : Type*} [MeasurableSpace Ω] {rate : ℚ≥0} {N : Set ℝ² → Ω → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : IsPoissonCounts (rate : ℝ≥0) N P)
    (qs : List (Finset (Fin 2 → ℚ))) (l : List ℕ) :
    Pr{let z ← run rate (qs.map polygon)}[z = l] =
      P {ω | (qs.map fun q => N (polygon q) ω) = l} := by
  sorry

/-! ## Cost of the structure -/

/-- The regions held by the structure, which do not depend on the random counts. -/
def regionsAfter : List (Set ℝ²) → List (Set ℝ²) → List (Set ℝ²)
  | [], rs => rs
  | Q :: Qs, rs =>
    regionsAfter Qs ((Q \ ⋃ r ∈ rs, r) :: rs.flatMap fun r => [r ∩ Q, r \ Q])

/-- The regions of positive area held after answering `qs`. -/
noncomputable def positiveCells (qs : List (Finset (Fin 2 → ℚ))) : List (Set ℝ²) :=
  open Classical in ((regionsAfter (qs.map polygon) []).filter fun r => 0 < volume r).dedup

/-- The regions are those of the structure's final state, whatever counts were sampled. -/
theorem map_region_mem_support (rate : ℚ≥0) (qs : List (Finset (Fin 2 → ℚ))) (σ : State)
    (hσ : σ ∈ support (((qs.map polygon).mapM (query rate)).run [] >>= fun a => pure a.2)) :
    σ.map Cell.region = regionsAfter (qs.map polygon) [] := by
  sorry

/-- `m` lines cut the plane in at most `1 + m + (m choose 2)` parts, and the boundaries of the
polygons lie on at most as many lines as they have vertices. -/
theorem positiveCells_length_le (qs : List (Finset (Fin 2 → ℚ))) :
    (positiveCells qs).length ≤
      1 + (qs.map Finset.card).sum + (qs.map Finset.card).sum.choose 2 := by
  sorry

/-- The quadratic bound on the number of regions is tight up to a constant. -/
theorem exists_many_positiveCells :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ qs : List (Finset (Fin 2 → ℚ)), (qs.map Finset.card).sum = 3 * m ∧
      c * (m : ℝ) ^ 2 ≤ (positiveCells qs).length := by
  sorry

end PoissonQueries
