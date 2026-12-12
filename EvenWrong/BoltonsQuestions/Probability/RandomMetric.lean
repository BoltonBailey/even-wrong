/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.BoltonsQuestions.Computability.MetricQueries

/-! # Random distances satisfying the triangle inequality

This file asks, for every pair of points,
draw a distance from uniform on the unit interval
What is the probability that the triangle inequality is satisfied here?

I was interested in this because I wanted to know
if such metric spaces could be efficiently sampled.

## Prior Work

AI summary:

> Scaling by `2`, `2 ^ (n choose 2) * triangleProb n` is the volume of the metric polytope of
[Kozma, Meyerovitch, Peled and Samotij, *What does a typical metric space look
like?*](https://arxiv.org/pdf/2104.01689), the metric spaces on `n` points with diameter at most
`2`. They show that its logarithm is between `(1 / 6 + o(1)) n ^ (3 / 2)` and `O(n ^ (3 / 2))`, which
determines `triangleProb n` up to a factor of `exp (Θ (n ^ (3 / 2)))`
(`log_volume_le`, `le_log_volume`). The second-order constant, and any exact formula, are the open
part of the question.

## TODO

Check the AI formalization:

Add questions:

- How efficiently can the value be exactly computed?
- How efficiently can draws from this distribution be sampled?

And maybe also interesting questions from the paper like:

Is the volume decreasing?

And maybe also

- How efficiently can we sample the restriction to [1/2, 2]? [0.9, 2]?

-/

@[expose] public section

namespace RandomMetric

open MeasureTheory Filter Asymptotics MetricQueries
open scoped ENNReal

variable {n : ℕ}

/-- The unordered pairs of distinct points, of which there are `n.choose 2`
(`Sym2.card_subtype_not_diag`). -/
abbrev Pair (n : ℕ) := {z : Sym2 (Fin n) // ¬z.IsDiag}

/-- The distance function given by a choice of distance for each pair. -/
def toDist (x : Pair n → ℝ) : Dist n :=
  fun i j => if h : i = j then 0 else x ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- The choices of distances in the unit interval satisfying the triangle inequality. -/
def triangleSet (n : ℕ) : Set (Pair n → ℝ) :=
  {x | (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i j l, toDist x i l ≤ toDist x i j + toDist x j l}

/-- The probability that uniform random distances satisfy the triangle inequality. -/
noncomputable def triangleProb (n : ℕ) : ℝ :=
  volume.real (triangleSet n)

/-- The prior on metrics: uniform distances, conditioned on the triangle inequality. Distances are
almost surely positive, so this is almost surely a metric. -/
noncomputable def uniformMetric (n : ℕ) : Measure (Pair n → ℝ) :=
  (volume (triangleSet n))⁻¹ • volume.restrict (triangleSet n)

/-- The conditioned prior is almost surely a metric. -/
theorem ae_isMetric_uniformMetric (n : ℕ) : ∀ᵐ x ∂uniformMetric n, IsMetric (toDist x) := by
  sorry

/-! ## Small cases -/

/-- With at most two points there is no triangle to check. -/
theorem triangleProb_of_le_two (hn : n ≤ 2) : triangleProb n = 1 := by
  sorry

/-- Three uniform distances fail the triangle inequality when one exceeds the sum of the other two,
which has probability `1 / 6` for each of the three. -/
theorem triangleProb_three : triangleProb 3 = 1 / 2 := by
  sorry

/-- The probability is a volume of a polytope with rational vertices, so it is rational. -/
theorem triangleProb_rational (n : ℕ) : ∃ q : ℚ, triangleProb n = q := by
  sorry

/-! ## Asymptotics -/

/-- The upper bound of Kozma, Meyerovitch, Peled and Samotij on the volume of the metric
polytope. -/
theorem log_volume_le :
    ∃ C : ℝ, ∀ n, 2 ≤ n →
      Real.log (2 ^ n.choose 2 * triangleProb n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  sorry

/-- The lower bound of Kozma, Meyerovitch, Peled and Samotij on the volume of the metric
polytope. -/
theorem le_log_volume (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 6 - ε) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ Real.log (2 ^ n.choose 2 * triangleProb n) := by
  sorry

/-- **Question.** Is there a second-order constant? -/
theorem exists_tendsto_log_volume :
    ∃ c : ℝ, Tendsto (fun n : ℕ => Real.log (2 ^ n.choose 2 * triangleProb n) /
      (n : ℝ) ^ (3 / 2 : ℝ)) atTop (nhds c) := by
  sorry

/-! ## Queries under the conditioned prior -/

/-- **Question.** Under the conditioned prior, are asymptotically fewer than all pairs needed to
find nearest neighbors? Most distances are close to the maximum, which suggests not. -/
theorem uniformMetric_queries_isLittleO (k : ℕ) :
    (fun n : ℕ => (optimalExpectedQueries (uniformMetric n) toDist k).toReal)
      =o[atTop] fun n : ℕ => (n : ℝ) ^ 2 := by
  sorry

end RandomMetric
