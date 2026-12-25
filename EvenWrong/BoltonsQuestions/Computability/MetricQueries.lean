/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import VCVio.OracleComp.ProbComp
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.Structures
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.SimSemantics.Append

/-! # Nearest neighbors in a queryable metric space

My notes:

- Math/CS **Question**s regarding metric spaces and query complexity
  - Algorithmic problem: We have a finite set endowed with a queryable metric space struture.
    We would like to compute for every point its k nearest neighbors k << n.
    How do we do this with "minimal" query complexity?
    - Observations
      - What does "minimal" mean?
      - Clearly if we knew the additional information in advance that all distances were between 1 and 2, then no set of queries would guarantee any additional information by the triangle inequality.
        So worst case we will have to query every pair.
      - Two ways to rescue the question:
        - assume some prior probability distribution over the metric space and minimize with respect to that.
        - Give some method with expected queries which is some function of size of the minimum set of pairs, such that if those pairs were known, then one could prove the k neighbors
    - Strategies:
      - Always choose the pair of points that reduces some measure of entropy the most.
      - Always choose the pair of points with greatest variance in distance, per the current posterior.
      - Try to locate distant points first, then use them to establish lower bounds on distances of other points.
  - relevant to
    - metric on prediction markets described [here](https://thequantummilkman.substack.com/p/my-thoughts-on-prediction-market)
    - Data structure for tracking convex sets
  - What priors on a finite metric space might we assume for convenience?
    - Fix a distribution on a Euclidean space and draw points independently from it?
    - Generated from a random pre-distance on each pair of points?
      - I.e. take the minimal path through a graph where each edge has a random weight.
        - Strangely, haven't seen this def?
    - For every pair of points, draw a distance from uniform on the unit interval and condition of the triangle inequality being satisfied?
      - **Question**: What is the probability that the triangle inequality is satisfied here?
      - [This paper asks this question for a similar class of finite bounded metric spaces](https://arxiv.org/pdf/2104.01689)


TODO check the ai output against this

---

We have a finite set with a metric that we can only access by querying the distance of a pair of
points. How few queries suffice to compute the `k` nearest neighbors of every point?

Algorithms are VCVio oracle computations against the distance oracle `distSpec`. Running one
against a metric means answering its queries with `simulateQ`, and queries are counted with
`QueryImpl.withUnitCost`. Randomized algorithms additionally query `unifSpec`, and only the
distance queries are counted.

In the worst case we must query every pair: if all distances are between `1` and `2`, the triangle
inequality says nothing about an unqueried pair (`worst_case_queries`). There are two ways to rescue
the question:

* Assume a prior on metrics and minimize the expected number of queries (`optimalExpectedQueries`,
  or `optimalUniversalExpectedQueries` when the algorithm must be correct on every metric and hence
  also certify its answer via the triangle inequality). Two priors are stated here. For Gaussian
  points in Euclidean space, exact distances to a few landmarks determine everything, so linearly
  many queries suffice (`euclidean_queries_le`), while requiring correctness on all metrics gives
  the subtler certification question (`euclidean_universal_queries_isBigO`). More interesting is
  the shortest path metric of random edge weights (`pathMetric`).
* Compare against the smallest set of pairs that proves the answer (`minCertificate`).

The greedy strategies at the end of the file are defined for finitely supported priors, so that the
posterior is elementary: conditioning on the exact value of a distance is otherwise an event of
probability zero.

This is relevant to the metric on prediction markets described
[here](https://thequantummilkman.substack.com/p/my-thoughts-on-prediction-market).
-/

@[expose] public section

namespace MetricQueries

open Filter MeasureTheory ProbabilityTheory Asymptotics OracleSpec OracleComp
open scoped ENNReal

variable {n : ℕ}

/-- A candidate distance function on `n` points. -/
abbrev Dist (n : ℕ) := Fin n → Fin n → ℝ

/-- The metric axioms. -/
structure IsMetric (d : Dist n) : Prop where
  self : ∀ i, d i i = 0
  pos : ∀ i j, i ≠ j → 0 < d i j
  symm : ∀ i j, d i j = d j i
  triangle : ∀ i j l, d i l ≤ d i j + d j l

/-- `N i` is a set of `k` nearest neighbors of `i`, for each point `i`. -/
structure IsNearest (d : Dist n) (k : ℕ) (N : Fin n → Finset (Fin n)) : Prop where
  card : ∀ i, (N i).card = k
  not_self : ∀ i, i ∉ N i
  le : ∀ i, ∀ a ∈ N i, ∀ b, b ≠ i → b ∉ N i → d i a ≤ d i b

/-! ## Algorithms -/

/-- The distance oracle: querying a pair of points returns their distance. -/
abbrev distSpec (n : ℕ) : OracleSpec (Fin n × Fin n) := (Fin n × Fin n) →ₒ ℝ

/-- The distance oracle answering with the metric `d`. -/
def distImpl (d : Dist n) : QueryImpl (distSpec n) Id :=
  fun p => d p.1 p.2

/-- A deterministic adaptive query algorithm, returning the claimed nearest neighbors. Being an
`OracleComp`, it stops on every sequence of answers. -/
abbrev Algorithm (n : ℕ) := OracleComp (distSpec n) (Fin n → Finset (Fin n))

/-- The output of the algorithm against `d`. -/
def Algorithm.output (A : Algorithm n) (d : Dist n) : Fin n → Finset (Fin n) :=
  simulateQ (distImpl d) A

/-- The number of queries made against `d`. -/
def Algorithm.queries (A : Algorithm n) (d : Dist n) : ℕ :=
  (simulateQ (distImpl d).withUnitCost A).costs

/-- The algorithm outputs correct nearest neighbors against `d`. -/
def Algorithm.CorrectOn (A : Algorithm n) (k : ℕ) (d : Dist n) : Prop :=
  IsNearest d k (A.output d)

/-! ## The worst case -/

/-- Distances that are `0` on the diagonal, symmetric, and between `1` and `2` off the diagonal;
any such distance automatically satisfies the triangle inequality. -/
def IsNarrow (d : Dist n) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ ∀ i j, i ≠ j → d i j ∈ Set.Icc (1 : ℝ) 2

/-- Any narrow distance function is automatically a metric. -/
theorem IsNarrow.isMetric {d : Dist n} (hd : IsNarrow d) : IsMetric d where
  self := hd.1
  pos i j hij := by linarith [(hd.2.2 i j hij).1]
  symm := hd.2.1
  triangle i j l := by
    by_cases hil : i = l
    · subst hil; rw [hd.1]
      by_cases hij : i = j
      · subst hij; rw [hd.1]; linarith
      · have h1 := (hd.2.2 i j hij).1
        have h2 := (hd.2.2 j i (Ne.symm hij)).1
        linarith
    · by_cases hij : i = j
      · subst hij; rw [hd.1, zero_add]
      · by_cases hjl : j = l
        · subst hjl; rw [hd.1, add_zero]
        · have h1 := (hd.2.2 i l hil).2
          have h2 := (hd.2.2 i j hij).1
          have h3 := (hd.2.2 j l hjl).1
          linarith

/-- Any correct algorithm queries every pair on some metric, when `k` is nontrivial. -/
theorem worst_case_queries {k : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) (A : Algorithm n)
    (hA : ∀ d, IsMetric d → A.CorrectOn k d) :
    ∃ d, IsNarrow d ∧ n.choose 2 ≤ A.queries d := by
  sorry

/-- Equivalently, no correct algorithm has a total query bound below the number of pairs, which
VCVio states over all sequences of answers. -/
theorem not_isTotalQueryBound {k : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) (A : Algorithm n)
    (hA : ∀ d, IsMetric d → A.CorrectOn k d) : ¬IsTotalQueryBound A (n.choose 2 - 1) := by
  sorry

/-! ## Rescue 1: priors on metrics -/

section Prior

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expected number of queries when the metric is drawn according to `X`. -/
noncomputable def expectedQueries (P : Measure Ω) (X : Ω → Dist n) (A : Algorithm n) : ℝ≥0∞ :=
  ∫⁻ ω, (A.queries (X ω) : ℝ≥0∞) ∂P

/-- The least expected number of queries of an algorithm that is almost surely correct. -/
noncomputable def optimalExpectedQueries (P : Measure Ω) (X : Ω → Dist n) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (A : Algorithm n) (_ : ∀ᵐ ω ∂P, A.CorrectOn k (X ω)), expectedQueries P X A

/-- The least expected number of queries of an algorithm that is correct on every metric (not just
almost surely under the prior), so it must also certify its answer via the triangle inequality. -/
noncomputable def optimalUniversalExpectedQueries (P : Measure Ω) (X : Ω → Dist n) (k : ℕ) :
    ℝ≥0∞ :=
  ⨅ (A : Algorithm n) (_ : ∀ d, IsMetric d → A.CorrectOn k d), expectedQueries P X A

end Prior

/-- `n` independent standard Gaussian points in `D` dimensions. -/
noncomputable def gaussianPoints (n D : ℕ) : Measure (Fin n → Fin D → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- The Euclidean distances between points. -/
noncomputable def euclideanMetric {D : ℕ} (p : Fin n → Fin D → ℝ) : Dist n :=
  fun i j => dist (WithLp.toLp 2 (p i)) (WithLp.toLp 2 (p j))

/-- Exact distances to `D + 1` landmarks almost surely determine the configuration up to isometry,
and hence the answer, so exact Euclidean data needs only linearly many queries. -/
theorem euclidean_queries_le (n D k : ℕ) (hk : k < n) :
    optimalExpectedQueries (gaussianPoints n D) euclideanMetric k ≤ ((n * (D + 1) : ℕ) : ℝ≥0∞) := by
  sorry

/-- **Question.** If the algorithm must be correct on every metric, not just Euclidean ones, then
determining relative positions is not enough: it must also make queries certifying the `k` nearest
neighbors via the triangle inequality. Do linearly many queries in expectation still suffice? -/
theorem euclidean_universal_queries_isBigO (D k : ℕ) :
    (fun n : ℕ =>
      (optimalUniversalExpectedQueries (gaussianPoints n D) euclideanMetric k).toReal)
      =O[atTop] fun n : ℕ => (n : ℝ) := by
  sorry

/-- The length of the path from `i` to `j` through the given intermediate points. -/
noncomputable def pathLength (w : Dist n) : Fin n → List (Fin n) → Fin n → ℝ
  | i, [], j => w i j
  | i, x :: xs, j => w i x + pathLength w x xs j

/-- The shortest path metric for edge weights `w`. -/
noncomputable def pathMetric (w : Dist n) : Dist n :=
  fun i j => if i = j then 0 else ⨅ l : List (Fin n), pathLength w i l j

/-- Positive symmetric weights give a metric. -/
theorem isMetric_pathMetric {w : Dist n} (hpos : ∀ i j, 0 < w i j) (hsymm : ∀ i j, w i j = w j i) :
    IsMetric (pathMetric w) := by
  sorry

/-- Independent rate-one exponential weights on each ordered pair of points. -/
noncomputable def expWeights (n : ℕ) : Measure (Dist n) :=
  Measure.pi fun _ => Measure.pi fun _ => expMeasure 1

/-- The metric of random edge weights, using the weight drawn for each unordered pair. -/
noncomputable def randomPathMetric (ω : Dist n) : Dist n :=
  pathMetric fun i j => ω (min i j) (max i j)

/-- **Question.** On random path metrics, are asymptotically fewer than all pairs needed? -/
theorem randomPath_queries_isLittleO (k : ℕ) :
    (fun n : ℕ => (optimalExpectedQueries (expWeights n) randomPathMetric k).toReal)
      =o[atTop] fun n : ℕ => (n : ℝ) ^ 2 := by
  sorry

/-! ## Rescue 2: certificates -/

/-- Knowing the distances of the pairs in `E` proves that some `N` is a correct answer. -/
def Certifies (d : Dist n) (k : ℕ) (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ N, ∀ d', IsMetric d' → (∀ p ∈ E, d' p.1 p.2 = d p.1 p.2) → IsNearest d' k N

/-- The size of the smallest set of pairs which proves the answer. -/
noncomputable def minCertificate (d : Dist n) (k : ℕ) : ℕ :=
  sInf {c | ∃ E, Certifies d k E ∧ E.card = c}

/-- An algorithm correct on all metrics must query a certificate. -/
theorem minCertificate_le_queries {k : ℕ} (A : Algorithm n)
    (hA : ∀ d, IsMetric d → A.CorrectOn k d) {d : Dist n} (hd : IsMetric d) :
    minCertificate d k ≤ A.queries d := by
  sorry

/-- A randomized algorithm, with access to uniform sampling as well as to distances. -/
abbrev RandAlgorithm (n : ℕ) := OracleComp (unifSpec + distSpec n) (Fin n → Finset (Fin n))

/-- Answer the distance queries of a randomized algorithm with the metric `d`. -/
def randImpl (d : Dist n) : QueryImpl (unifSpec + distSpec n) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (fun p => pure (d p.1 p.2) : QueryImpl (distSpec n) ProbComp)

/-- Only distance queries are counted. -/
def distCost : (unifSpec + distSpec n).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The possible outputs of a randomized algorithm against `d`. -/
def RandAlgorithm.outputs (A : RandAlgorithm n) (d : Dist n) : Set (Fin n → Finset (Fin n)) :=
  support (simulateQ (randImpl d) A)

/-- The expected number of distance queries of a randomized algorithm against `d`. -/
noncomputable def RandAlgorithm.expectedQueries (A : RandAlgorithm n) (d : Dist n) : ℝ≥0∞ :=
  AddWriterT.expectedCostNat (simulateQ ((randImpl d).withAddCost distCost) A)

/-- **Question.** Some randomized algorithm, always correct, uses a number of queries in expectation
that is within a polylogarithmic factor of the certificate size, on every metric. -/
theorem exists_instance_optimal :
    ∃ C : ℕ, ∀ n k : ℕ, k < n → ∃ A : RandAlgorithm n,
      (∀ d, IsMetric d → ∀ N ∈ A.outputs d, IsNearest d k N) ∧
      ∀ d, IsMetric d → A.expectedQueries d ≤
        ENNReal.ofReal (C * (minCertificate d k + 1) * (Real.log n + 1) ^ C) := by
  sorry

/-! ## Strategies -/

/-- The strategy of locating distant points relies on this: a landmark `l` far from `a` and close to
`b` gives a lower bound on the distance of `a` and `b` without querying them. -/
theorem landmark_lower_bound {d : Dist n} (hd : IsMetric d) (a b l : Fin n) :
    |d a l - d b l| ≤ d a b := by
  have h1 := hd.triangle a b l
  have h2 := hd.triangle b a l
  rw [hd.symm b a] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Greedy

/-- The queries made so far and their answers, most recent first, as a VCVio query log. -/
abbrev Transcript (n : ℕ) := QueryLog (distSpec n)

/-- A strategy chooses the next query, or stops, and its answer, from the transcript so far. -/
structure Strategy (n : ℕ) where
  /-- The next pair to query, or `none` to stop. -/
  next : Transcript n → Option (Fin n × Fin n)
  /-- The claimed nearest neighbors, given all of the answers. -/
  output : Transcript n → Fin n → Finset (Fin n)

/-- Run a strategy for at most `fuel` queries, continuing from the transcript `h`. -/
def Strategy.toComp (s : Strategy n) : ℕ → Transcript n → Algorithm n
  | 0, h => pure (s.output h)
  | fuel + 1, h =>
    match s.next h with
    | none => pure (s.output h)
    | some p => do
      let r ← (distSpec n).query p
      s.toComp fuel (⟨p, r⟩ :: h)

/-- The algorithm given by a strategy. A greedy strategy, as below, never queries a pair whose
distance is already known before it stops, so `n * n` queries are enough. -/
def Strategy.toAlgorithm (s : Strategy n) : Algorithm n :=
  s.toComp (n * n) []

open Classical in
/-- The prior weight of the metrics consistent with a transcript. -/
noncomputable def mass {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n)
    (h : Transcript n) : ℝ :=
  ∑ θ, if ∀ a ∈ h, X θ a.1.1 a.1.2 = a.2 then w θ else 0

open Classical in
/-- The posterior probability of `θ` given a transcript. -/
noncomputable def posterior {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n)
    (h : Transcript n) (θ : Θ) : ℝ :=
  if ∀ a ∈ h, X θ a.1.1 a.1.2 = a.2 then w θ / mass w X h else 0

/-- The posterior variance of the distance of `p`. -/
noncomputable def varianceScore {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n)
    (h : Transcript n) (p : Fin n × Fin n) : ℝ :=
  (∑ θ, posterior w X h θ * X θ p.1 p.2 ^ 2) - (∑ θ, posterior w X h θ * X θ p.1 p.2) ^ 2

/-- The entropy of the posterior. -/
noncomputable def entropy {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n)
    (h : Transcript n) : ℝ :=
  ∑ θ, Real.negMulLog (posterior w X h θ)

/-- The expected reduction in entropy from querying `p`. -/
noncomputable def entropyScore {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n)
    (h : Transcript n) (p : Fin n × Fin n) : ℝ :=
  entropy w X h - ∑ θ, posterior w X h θ * entropy w X (⟨p, X θ p.1 p.2⟩ :: h)

/-- All metrics consistent with a transcript share a correct answer, which is then output. -/
def Resolved {Θ : Type*} [Fintype Θ] (X : Θ → Dist n) (w : Θ → ℝ) (k : ℕ) (s : Strategy n)
    (h : Transcript n) : Prop :=
  ∀ θ, 0 < posterior w X h θ → IsNearest (X θ) k (s.output h)

/-- The strategy outputs a shared answer if there is one, stops once resolved, and otherwise
queries a pair of maximal score. -/
def IsGreedy {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n) (k : ℕ)
    (score : Transcript n → Fin n × Fin n → ℝ) (s : Strategy n) : Prop :=
  ∀ h, (∀ N, (∀ θ, 0 < posterior w X h θ → IsNearest (X θ) k N) → Resolved X w k s h) ∧
    (s.next h = none ↔ Resolved X w k s h) ∧
    ∀ p, s.next h = some p → ∀ q, score h q ≤ score h p

/-- The expected number of queries under a finite prior. -/
noncomputable def finiteExpectedQueries {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n)
    (A : Algorithm n) : ℝ≥0∞ :=
  ∑ θ, ENNReal.ofReal (w θ) * (A.queries (X θ) : ℝ≥0∞)

/-- The least expected number of queries under a finite prior. -/
noncomputable def finiteOptimal {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n) (k : ℕ) :
    ℝ≥0∞ :=
  ⨅ (A : Algorithm n) (_ : ∀ θ, 0 < w θ → A.CorrectOn k (X θ)), finiteExpectedQueries w X A

/-- A prior given by probability weights on finitely many metrics. -/
structure IsFinitePrior {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n) : Prop where
  nonneg : ∀ θ, 0 ≤ w θ
  sum_eq_one : ∑ θ, w θ = 1
  isMetric : ∀ θ, IsMetric (X θ)

/-- **Question.** Is greedily reducing entropy within a logarithmic factor of optimal? -/
theorem entropy_greedy_approx :
    ∃ C : ℕ, ∀ (n k : ℕ) (Θ : Type) [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n),
      IsFinitePrior w X → ∀ s, IsGreedy w X k (entropyScore w X) s →
        finiteExpectedQueries w X s.toAlgorithm ≤
          ENNReal.ofReal (C * (Real.log (Fintype.card Θ) + 1)) * finiteOptimal w X k := by
  sorry

/-- **Question.** Is greedily querying the most uncertain distance within a logarithmic factor of
optimal? -/
theorem variance_greedy_approx :
    ∃ C : ℕ, ∀ (n k : ℕ) (Θ : Type) [Fintype Θ] (w : Θ → ℝ) (X : Θ → Dist n),
      IsFinitePrior w X → ∀ s, IsGreedy w X k (varianceScore w X) s →
        finiteExpectedQueries w X s.toAlgorithm ≤
          ENNReal.ofReal (C * (Real.log (Fintype.card Θ) + 1)) * finiteOptimal w X k := by
  sorry

end Greedy

end MetricQueries
