/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# NotWrong.Geometry.ContinuousY

Progress towards `ContinuousY.exists_not_hasY` from
`EvenWrong.BoltonsQuestions.Geometry.ContinuousY`, which is not yet solved here, so this module
has no comparator config.

The intended argument: the triples of paths have continuum cardinality, so transfinite induction
diagonalizes against all of them. Concretely, a Bernstein set meets every uncountable closed set, as
does its complement, and the image of a nonconstant path is such a set. Hence the coloring by a
Bernstein set has no nonconstant monochromatic path, and so no `Y`
(`ContinuousY.not_hasY_of_noMonoPath`, proved below).

The missing step is the existence of a Bernstein set, which Mathlib does not have.

This module does not import `EvenWrong`; the definitions are re-declared verbatim from
`EvenWrong.BoltonsQuestions.Geometry.ContinuousY`.
-/

@[expose] public section

namespace ContinuousY

/-! ## Definitions re-declared from `EvenWrong` (comparator-friendly) -/

/-- The triangular board, in barycentric coordinates. -/
abbrev triangle : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The side of the board opposite vertex `i`. -/
def side (i : Fin 3) : Set (Fin 3 → ℝ) :=
  {x | x ∈ triangle ∧ x i = 0}

/-- The points of the board with color `b`. -/
def colorClass (c : (Fin 3 → ℝ) → Bool) (b : Bool) : Set (Fin 3 → ℝ) :=
  {x | x ∈ triangle ∧ c x = b}

/-- Some point of the board is joined to each of the three sides by a path of its own color. -/
def HasY (c : (Fin 3 → ℝ) → Bool) : Prop :=
  ∃ b, ∃ p ∈ colorClass c b, ∀ i, ∃ q ∈ side i, q ∈ colorClass c b ∧ JoinedIn (colorClass c b) p q

/-! ## Towards `exists_not_hasY` -/

/-- Every monochromatic path in the coloring is constant. -/
def NoMonoPath (c : (Fin 3 → ℝ) → Bool) : Prop :=
  ∀ b p q, JoinedIn (colorClass c b) p q → p = q

/-- If monochromatic paths are constant there is no `Y`, as no point lies on all three sides. -/
theorem not_hasY_of_noMonoPath {c : (Fin 3 → ℝ) → Bool} (hc : NoMonoPath c) : ¬HasY c := by
  rintro ⟨b, p, hp, h⟩
  have hzero : ∀ i, p i = 0 := by
    intro i
    obtain ⟨q, hq, -, hj⟩ := h i
    rw [hc b p q hj]
    exact hq.2
  have hsum := hp.1.2
  simp [hzero] at hsum

end ContinuousY
