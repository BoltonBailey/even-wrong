/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Stein's Fourier restriction conjecture

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

Entry #44 of [Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems),
listed there without a Lean statement.

Stein's restriction conjecture asks for the sharp `L^p(S^{d-1}) → L^q(ℝ^d)` boundedness range of
the Fourier extension operator on the unit sphere `S^{d-1} ⊆ ℝ^d`:
`E f (ξ) = ∫_{S^{d-1}} f(x) e^{-2π i ⟪x, ξ⟫} dσ(x)`.
Necessary conditions from the constant function (`q > 2d / (d - 1)`) and Knapp examples
(`((d + 1) / (d - 1)) / q ≤ 1 - 1 / p`) are conjectured to be sufficient in every dimension
`d ≥ 2`. The planar case `d = 2` was proved by Fefferman and Zygmund; the `L^2` case (`p = 2`,
`q ≥ 2(d + 1)/(d - 1)`) is the Tomas–Stein theorem; the full conjecture for `d ≥ 3` is open.

We use the `(d - 1)`-dimensional Hausdorff measure `μH[d - 1]` restricted to `Metric.sphere 0 1`
as surface measure on `S^{d-1}` (which coincides with standard spherical measure up to a constant).
-/

@[expose] public section

namespace RestrictionConjecture

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- The surface measure on the unit sphere `S^{d-1} ⊆ ℝ^d`, given by restricting `(d - 1)`-
dimensional Hausdorff measure to `Metric.sphere 0 1`. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (μH[(d - 1 : ℕ)]).restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- The Fourier *extension operator* associated with the unit sphere `S^{d-1} ⊆ ℝ^d`. -/
noncomputable def extensionOp (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, f x * Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫) ∂(sphereMeasure d)

/-- The conjectured `L^p(S^{d-1}) → L^q(ℝ^d)` restriction estimate holds for `(d, p, q)`. -/
def HasExtensionBound (d : ℕ) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Continuous f →
    eLpNorm (extensionOp f) q volume ≤ C * eLpNorm f p (sphereMeasure d)

/-! ## Challenges -/

/-- **Stein's Fourier restriction conjecture.** For every `d ≥ 2` and every `p, q ∈ [1, ∞]`
satisfying `q > 2d / (d - 1)` and `((d + 1) / (d - 1)) · q⁻¹ ≤ 1 - p⁻¹`, the spherical Fourier
extension operator is bounded from `L^p(S^{d-1})` to `L^q(ℝ^d)`. -/
theorem restriction_conjecture (d : ℕ) (hd : 2 ≤ d) (p q : ℝ≥0∞) (hp : 1 ≤ p)
    (hq : (2 * d : ℝ≥0∞) / (d - 1 : ℕ) < q)
    (hknapp : ((d + 1 : ℕ) : ℝ≥0∞) / (d - 1 : ℕ) * q⁻¹ ≤ 1 - p⁻¹) :
    HasExtensionBound d p q := by
  sorry

/-- **Fefferman–Zygmund theorem** (`d = 2`): the restriction conjecture holds in the plane (`q > 4`
and `3 / q ≤ 1 - 1 / p`). This is known. -/
theorem fefferman_zygmund (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 4 < q)
    (hknapp : 3 * q⁻¹ ≤ 1 - p⁻¹) :
    HasExtensionBound 2 p q := by
  sorry

/-- **Tomas–Stein theorem**: for every `d ≥ 2`, the `L^2(S^{d-1}) → L^q(ℝ^d)` extension estimate
holds at the critical exponent `q = 2(d + 1) / (d - 1)`. This is known. -/
theorem tomas_stein (d : ℕ) (hd : 2 ≤ d) :
    HasExtensionBound d 2 ((2 * (d + 1) : ℝ≥0∞) / (d - 1 : ℕ)) := by
  sorry

/-- **Necessity of the threshold `q > 2d / (d - 1)`:** the extension of the constant function `1`
on `S^{d-1}` fails to lie in `L^q(ℝ^d)` whenever `0 < q ≤ 2d / (d - 1)`. This is the "even wrong"
guardrail ruling out lowering `q`. -/
theorem extensionOp_one_not_in_Lq (d : ℕ) (hd : 2 ≤ d) (q : ℝ≥0∞) (hq0 : 0 < q)
    (hq : q ≤ (2 * d : ℝ≥0∞) / (d - 1 : ℕ)) :
    eLpNorm (extensionOp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ))) q volume = ⊤ := by
  sorry

/-- The trivial `L^1(S^{d-1}) → L^∞(ℝ^d)` bound holds with constant `1` (sanity check on the
definitions). -/
theorem hasExtensionBound_one_top (d : ℕ) : HasExtensionBound d 1 ⊤ := by
  sorry

end RestrictionConjecture
