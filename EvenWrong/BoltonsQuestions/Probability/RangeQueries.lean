/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import VCVio.OracleComp.EvalDist
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Coinductive.Machine

/-! # Lazily sampling Gaussians and Wiener processes

Similar questions to the poisson queries file. For a [1D Wiener process](https://en.wikipedia.org/wiki/Wiener_process), we want to make a data structure so that it can be queryable whether we are in a certain rational-endpoints provided range at a certain rational-valued provided time.

Here's my proposed approach:

- Maintain the delta for interval (t_i, t_{i+1}) (i.e. delta_i = f(t_{i+1}) - f(t_i) )
  as a gaussian conditioned on an upper and lower bound value
  delta_i ~ N(0, sqrt(t_{i+1} - t_i)) | x in [l, u].
- At any time we can refine the bounds
  by approximating the probability of being above or below l+u/2 when in this conditional distribution.
- If we ever need to introduce a point t_j in (t_i, t_{i+1})
  - We treat delta_a = f(t_{j}) - f(t_i) and delta_b = f(t_{i+1}) - f(t_j) as new gaussians,
  and refine bounds on these new gaussians
  until it is clear whether their sum is inside or outside the [l, u] interval
  - We argue hand-wavingly that this will eventually terminate
  because the "true value" of the sum can't be right on top of u or l.
  - Then if we are outside the [l, u], we consider this rejection sample and try again
- If we ever need to refine a bound on a composite f(t_{i+k}) - f(t_i),
 we just refine bounds on all the atoms.


## TODO

It seems like a problem here
is that to carry out the rejection sampling will take a long time once the bounds are very refined.
Is there anything with better time complexity?

Perhaps we could consider a polytope over the space of possible intervals,
and cast it to higher dimensions when we split intervals?

does all this need problematic computations
that potentially run infinitely with with zero probability,
but not never, causing lean to complain about termination?

check the ais work below

-/

@[expose] public section

namespace RangeQueries

open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open scoped ENNReal NNReal

/-! ## Bounded time -/

/-- A computation flipping fair coins gives each outcome a dyadic probability. -/
theorem probOutput_coin_dyadic {α : Type} (oa : OracleComp coinSpec α) (x : α) :
    ∃ m k : ℕ, Pr{let z ← oa}[z = x] = m / 2 ^ k := by
  sorry

/-- So no computation flipping fair coins samples a non-dyadic probability. -/
theorem probOutput_coin_ne {α : Type} {p : ℝ≥0∞} (hp : ∀ m k : ℕ, p ≠ m / 2 ^ k)
    (oa : OracleComp coinSpec α) (x : α) : Pr{let z ← oa}[z = x] ≠ p := by
  obtain ⟨m, k, h⟩ := probOutput_coin_dyadic oa x
  rw [h]
  exact (hp m k).symm

/-- The probability that a Gaussian of mean zero and variance `v` lies in the interval. -/
noncomputable def intervalProb (v : ℝ≥0) (a b : ℚ) : ℝ :=
  (gaussianReal 0 v).real (Set.Icc (a : ℝ) b)

/-- **Question.** Some rational interval has irrational standard Gaussian probability. Note this
concerns the arithmetic of the error function at rational points, which may be difficult. -/
theorem exists_intervalProb_irrational : ∃ a b : ℚ, a < b ∧ Irrational (intervalProb 1 a b) := by
  sorry

/-- **Question.** Some nondegenerate Gaussian has algebraic probabilities on all rational
intervals. -/
theorem exists_variance_algebraic :
    ∃ v : ℝ≥0, v ≠ 0 ∧ ∀ a b : ℚ, IsAlgebraic ℚ (intervalProb v a b) := by
  sorry

/-! ## Unbounded time -/

/-- The fair-coin computation running a machine for at most `k` flips, returning `none` if the
machine has not halted by then. -/
def runFor (M : OracleMachine coinSpec Unit Bool) (k : ℕ) : OracleComp coinSpec (Option Bool) :=
  ofFreeM (M.unroll k (M.init ()))

/-- The probability that the machine eventually halts with `b`. -/
noncomputable def outputProb (M : OracleMachine coinSpec Unit Bool) (b : Bool) : ℝ≥0∞ :=
  ⨆ k, Pr{let z ← runFor M k}[z = some b]

/-- The expected number of flips, as the sum over `k` of the probability that more than `k` flips
are needed. -/
noncomputable def expectedFlips (M : OracleMachine coinSpec Unit Bool) : ℝ≥0∞ :=
  ∑' k, Pr{let z ← runFor M k}[z = none]

/-- Compare fair bits to the binary expansion of `p`, stopping at the first difference. -/
theorem exists_machine_outputProb_eq (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ M : OracleMachine coinSpec Unit Bool, outputProb M true = ENNReal.ofReal p ∧
      outputProb M false = ENNReal.ofReal (1 - p) ∧ expectedFlips M ≤ 2 := by
  sorry

/-- Gaussian interval probabilities are uniformly computable. -/
theorem gaussian_interval_computable :
    ∃ f : ℚ × ℚ → ℕ → ℚ, Computable₂ f ∧
      ∀ a b k, |(f (a, b) k : ℝ) - intervalProb 1 a b| ≤ 1 / (k + 1) := by
  sorry

/-! ## Lazy range queries for one random variable -/

/-- An oracle for biased coins: querying `p` returns `true` with probability `p`. -/
abbrev bernoulliSpec : OracleSpec unitInterval := unitInterval →ₒ Bool

/-- The intended distributions of the biased coins. -/
noncomputable instance : OracleSpec.AnswerMeasure bernoulliSpec where
  toMeasure p := bernoulliMeasure true false p
  isProbabilityMeasure _ := inferInstance

/-- The conditional probability of the next range, given that the value lies in `J`. -/
noncomputable def rangeProb (ν : Measure ℝ) (J I : Set ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (ν.real (J ∩ I) / ν.real J)

/-- Lazily answer whether the value is in `I`. The state is the set the value is known to lie in. -/
noncomputable def rangeQuery (ν : Measure ℝ) (I : Set ℝ) :
    StateT (Set ℝ) (OracleComp bernoulliSpec) Bool := do
  let J ← get
  let b ← bernoulliSpec.query (rangeProb ν J I)
  set (if b then J ∩ I else J \ I)
  pure b

open Classical in
/-- **Correctness.** Lazy answers have the same joint law as answers from a single sample. -/
theorem probOutput_rangeQueries (ν : Measure ℝ) [IsProbabilityMeasure ν] (Is : List (Set ℝ))
    (hI : ∀ I ∈ Is, MeasurableSet I) (l : List Bool) :
    Pr{let z ← (Is.mapM (rangeQuery ν)).run' Set.univ}[z = l] =
      ν {x | Is.map (fun I => decide (x ∈ I)) = l} := by
  sorry

/-! ## Lazy range queries for a Wiener process -/

/-- A range query: the time, and the two ends of the range. -/
abbrev RangeQuery := ℚ × ℚ × ℚ

/-- A range query with its answer. -/
abbrev RangeAnswer := RangeQuery × Bool

open Classical in
/-- Whether the process was in the range at the time of the query. -/
noncomputable def answer {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (q : RangeQuery) : Bool :=
  decide (B (q.1 : ℝ).toNNReal ω ∈ Set.Icc (q.2.1 : ℝ) q.2.2)

/-- The event that a process gives the listed answers. -/
def answersEvent {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (h : List RangeAnswer) : Set Ω :=
  {ω | ∀ a ∈ h, answer B ω a.1 = a.2}

/-- Lazily answer a range query, conditioning on the answers so far, which are the state. -/
noncomputable def brownianQuery {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (q : RangeQuery) :
    StateT (List RangeAnswer) (OracleComp bernoulliSpec) Bool := do
  let h ← get
  let p := Set.projIcc 0 1 zero_le_one
    (P.real (answersEvent B ((q, true) :: h)) / P.real (answersEvent B h))
  let b ← bernoulliSpec.query p
  set ((q, b) :: h)
  pure b

/-- **Correctness.** Lazy answers have the same joint law as the answers of the process. -/
theorem probOutput_brownianQueries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P)
    (qs : List RangeQuery) (l : List Bool) :
    Pr{let z ← (qs.mapM (brownianQuery P B)).run' []}[z = l] = P {ω | qs.map (answer B ω) = l} := by
  sorry

/-- The probabilities of finite sets of answers from a Wiener process are uniformly computable, and
so therefore are the conditional probabilities needed to answer each further query. -/
theorem brownian_event_computable :
    ∃ f : List RangeAnswer → ℕ → ℚ, Computable₂ f ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P → ∀ h k,
          |(f h k : ℝ) - P.real (answersEvent B h)| ≤ 1 / (k + 1) := by
  sorry

/-! ## Streaming the support -/

/-- An enumeration of the support of `p` in nonincreasing order of probability, padded with `none`
if the support is finite. -/
structure SupportStream {α : Type*} (p : PMF α) (f : ℕ → Option α) : Prop where
  /-- Each element of the support occurs. -/
  mem : ∀ x ∈ p.support, ∃ n, f n = some x
  /-- Only elements of the support occur. -/
  mem_support : ∀ n x, f n = some x → x ∈ p.support
  /-- No element occurs twice. -/
  inj : ∀ m n x, f m = some x → f n = some x → m = n
  /-- Probabilities are nonincreasing, with `none` having probability zero. -/
  antitone : Antitone fun n => (f n).elim 0 p

/-- A countably supported distribution can always be streamed: only finitely many outcomes have
probability above any given value. -/
theorem exists_supportStream {α : Type*} (p : PMF α) : ∃ f, SupportStream p f := by
  sorry

/-- The total probability of the first `n` entries of a stream. -/
noncomputable def partialSum {α : Type*} (p : PMF α) (f : ℕ → Option α) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, (f i).elim 0 p

/-- Walk along the stream until the running total of probabilities passes `u`. This reads only
finitely much of the stream, and of the Dedekind cut of `u`, though with no bound in advance. -/
noncomputable def streamSample {α : Type*} (p : PMF α) (f : ℕ → Option α) (u : ℝ) : Option α :=
  f (sInf {n | ENNReal.ofReal u < partialSum p f (n + 1)})

/-- Applied to a uniform real, the walk along a stream samples the distribution. -/
theorem map_streamSample_eq {α : Type*} (p : PMF α) {f : ℕ → Option α} (hf : SupportStream p f)
    (x : α) :
    volume ({u ∈ Set.Icc (0 : ℝ) 1 | streamSample p f u = some x}) = p x := by
  sorry

end RangeQueries
