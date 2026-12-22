/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Sphere packing density and kissing numbers in general dimension

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

Entry #65 of [Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems),
listed there without a Lean statement.

In dimension `d`, what is the maximum density `Δ(d)` of a packing of congruent spheres in `ℝ^d`,
and what is the maximum number `τ(d)` of non-overlapping unit spheres tangent to a central unit
sphere (the *kissing number*)?

Exact values of `Δ(d)` are known only in dimensions `1`, `2` (Thue / Fejes Tóth), `3` (Hales),
`8` (Viazovska) and `24` (Cohn–Kumar–Miller–Radchenko–Viazovska). Asymptotically there is an
exponential gap between the Minkowski–Hlawka lower bound `Ω(2^{-d})` (improved by a `d log d`
factor by Campos–Jenssen–Michelen–Sahasrabudhe) and the Kabatiansky–Levenshtein upper bound
`2^{-(0.5990… + o(1)) d}`. Exact kissing numbers `τ(d)` are known only in dimensions `1, 2, 3, 4,
8, 24`.
-/

@[expose] public section

namespace SpherePacking

open Filter
open scoped ENNReal

/-! ## Kissing numbers -/

/-- `k` non-overlapping unit spheres can simultaneously touch the unit sphere at the origin in
`ℝ^d`: their centres lie at norm `2` and are pairwise at distance at least `2`. -/
def IsKissingConfig (d k : ℕ) : Prop :=
  ∃ x : Fin k → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖x i‖ = 2) ∧ (∀ i j, i ≠ j → 2 ≤ dist (x i) (x j))

/-- The *kissing number* `τ(d)`: the maximum number of unit spheres in `ℝ^d` that can touch a
central unit sphere without overlapping. -/
noncomputable def kissingNumber (d : ℕ) : ℕ :=
  sSup {k : ℕ | IsKissingConfig d k}

/-! ## Sphere packing density -/

/-- `S ⊆ ℝ^d` is a *unit sphere packing* if distinct centres are at distance at least `2`, so the
open unit balls around points of `S` are pairwise disjoint. -/
def IsUnitPacking (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 ≤ dist x y

/-- The upper density of a unit sphere packing `S ⊆ ℝ^d`. Because the volume of a ball of radius
`R` is `R^d` times the volume of a unit ball, the dimensional constant cancels and the covered
fraction inside `closedBall 0 R` is `#(S ∩ closedBall 0 R) / R^d`. -/
noncomputable def packingDensity (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    ((S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).ncard : ℝ≥0∞) /
      ENNReal.ofReal (R ^ d)) atTop

/-- The optimal sphere packing density `Δ(d)` in dimension `d`. -/
noncomputable def spherePackingDensity (d : ℕ) : ℝ≥0∞ :=
  ⨆ (S : Set (EuclideanSpace ℝ (Fin d))) (_ : IsUnitPacking d S), packingDensity d S

/-! ## Challenges — Asymptotics (open) -/

/-- **Does sphere packing density beat `2^{-d}` exponentially?** A central open problem in
high-dimensional geometry: whether `Δ(d)` decays strictly slower than `2^{-d}` in the exponent. -/
theorem exists_exp_improvement_over_minkowski :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 - ε) * (d : ℝ))) ≤ spherePackingDensity d := by
  sorry

/-- The "even wrong" companion: `Δ(d)` has asymptotic exponent at most `-1` (i.e. `2^{-(1-o(1))d}`
cannot be exceeded). -/
theorem not_exists_exp_improvement_over_minkowski :
    ¬∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 - ε) * (d : ℝ))) ≤ spherePackingDensity d := by
  sorry

/-- **Does the asymptotic kissing-number exponent exist?** Whether `lim_{d → ∞} (log₂ τ(d)) / d`
exists is open; it is known to lie in `[0.2075…, 0.4014…]`. -/
theorem exists_kissing_exponent :
    ∃ c : ℝ, Tendsto (fun d : ℕ => Real.logb 2 (kissingNumber d) / (d : ℝ)) atTop (nhds c) := by
  sorry

/-! ## Challenges — Known theorems and sanity checks -/

/-- The `1`-dimensional packing density is `1` (intervals tile `ℝ`). -/
theorem spherePackingDensity_one : spherePackingDensity 1 = 1 := by
  sorry

/-- Thue / Fejes Tóth: optimal planar disk packing density is `π / (2 √3)`. -/
theorem spherePackingDensity_two :
    spherePackingDensity 2 = ENNReal.ofReal (Real.pi / (2 * Real.sqrt 3)) := by
  sorry

/-- Kepler's conjecture (Hales): optimal `3`-dimensional sphere packing density is `π / (3 √2)`. -/
theorem spherePackingDensity_three :
    spherePackingDensity 3 = ENNReal.ofReal (Real.pi / (3 * Real.sqrt 2)) := by
  sorry

/-- Viazovska (2016): optimal `8`-dimensional sphere packing density is `π⁴ / 384`. -/
theorem spherePackingDensity_eight :
    spherePackingDensity 8 = ENNReal.ofReal (Real.pi ^ 4 / 384) := by
  sorry

/-- Cohn–Kumar–Miller–Radchenko–Viazovska (2016): optimal `24`-dimensional density is
`π¹² / 12!`. -/
theorem spherePackingDensity_twentyFour :
    spherePackingDensity 24 = ENNReal.ofReal (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) := by
  sorry

/-- Minkowski–Hlawka lower bound: `2^{-d} ≤ Δ(d)` for every `d ≥ 1`. -/
theorem minkowski_hlawka (d : ℕ) (hd : 1 ≤ d) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) ≤ spherePackingDensity d := by
  sorry

/-- Kabatiansky–Levenshtein upper bound (1978): `Δ(d) = O(2^{-0.599 d})`. -/
theorem kabatiansky_levenshtein :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ d : ℕ, 1 ≤ d →
      spherePackingDensity d ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (-(0.599 : ℝ) * (d : ℝ))) := by
  sorry

/-- Small exact kissing numbers: `τ(1) = 2`, `τ(2) = 6`, `τ(3) = 12`, `τ(4) = 24` (Musin). -/
theorem kissingNumber_small :
    kissingNumber 1 = 2 ∧ kissingNumber 2 = 6 ∧ kissingNumber 3 = 12 ∧ kissingNumber 4 = 24 := by
  sorry

/-- Known bounds in dimension `5`: `40 ≤ τ(5) ≤ 44`; the exact value is open. -/
theorem kissingNumber_five_bounds : 40 ≤ kissingNumber 5 ∧ kissingNumber 5 ≤ 44 := by
  sorry

end SpherePacking
