/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Rupert polyhedra

A convex polyhedron is *Rupert* if a copy of it can pass through a straight hole cut in it. For a
fixed polyhedron with algebraic vertices this is a first-order statement about the reals, so it is
in principle decidable by quantifier elimination.

The question of whether every convex polyhedron is Rupert was resolved negatively by
[Steininger and Yurkevich](https://arxiv.org/abs/2508.18475), and a
[Lean proof](https://github.com/jcreedcmu/Noperthedron) is cited by `formal_conjectures`.

The definitions follow `FormalConjectures.Paper.Rupert`, which cannot be imported here as it is not
a `module`.
-/

@[expose] public section

namespace Rupert

open scoped Matrix

/-- The rotations of three-dimensional space. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The result of rotating a subset of three-dimensional space, projecting it to the plane, and
translating it. -/
def shadow (X : Set (Fin 3 → ℝ)) (offset : Fin 2 → ℝ) (rotation : SO3) : Set (Fin 2 → ℝ) :=
  (fun p => offset + (rotation.1 *ᵥ p) ∘ Fin.castSucc) '' X

/-- The convex hull of `vertices` is Rupert when some shadow of it fits in the interior of another
of its shadows. -/
def IsRupert (vertices : Finset (Fin 3 → ℝ)) : Prop :=
  ∃ (inner : SO3) (offset : Fin 2 → ℝ) (outer : SO3),
    shadow (convexHull ℝ vertices) offset inner ⊆ interior (shadow (convexHull ℝ vertices) 0 outer)

open Classical in
/-- The vertices of the unit cube. -/
noncomputable def cube : Finset (Fin 3 → ℝ) :=
  Finset.univ.image fun b : Fin 3 → Bool => fun i => if b i then 1 else 0

/-- Prince Rupert's cube. -/
theorem isRupert_cube : IsRupert cube := by
  sorry

/-- Not every convex polyhedron is Rupert. -/
theorem exists_not_isRupert :
    ∃ vertices : Finset (Fin 3 → ℝ),
      (interior (convexHull ℝ (vertices : Set (Fin 3 → ℝ)))).Nonempty ∧ ¬IsRupert vertices := by
  sorry

end Rupert
