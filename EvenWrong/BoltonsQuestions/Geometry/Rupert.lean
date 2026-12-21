/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Rupert polyhedra

A convex polyhedron is *Rupert* if a copy of it can pass through a straight hole cut in it.
Equivalently, some orthogonal projection (shadow) of the polyhedron fits inside the interior of
another of its orthogonal projections. For a fixed polyhedron with algebraic vertices this is a
first-order statement about the reals, so it is in principle decidable by quantifier elimination.

The question of whether every convex polyhedron is Rupert was resolved negatively by
[Steininger and Yurkevich](https://arxiv.org/abs/2508.18475), with a
[Lean formalization](https://github.com/jcreedcmu/Noperthedron).

The definitions are adapted from `FormalConjectures.Paper.Rupert` in `formal_conjectures`.
-/

@[expose] public section

namespace Rupert

open scoped Matrix

/-- The group of rotations of three-dimensional space. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The result of rotating a subset of three-dimensional space, projecting it onto the xy-plane,
and translating it by `offset`. -/
def shadow (X : Set (ℝ × ℝ × ℝ)) (offset : ℝ × ℝ) (rotation : SO3) : Set (ℝ × ℝ) :=
  (fun (x, y, z) =>
    let p := rotation.1 *ᵥ ![x, y, z]
    offset + (p 0, p 1)) '' X

/-- A subset of three-dimensional space is Rupert when some shadow of it fits in the interior of
another of its shadows. -/
def IsRupert (X : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∃ (inner : SO3) (offset : ℝ × ℝ) (outer : SO3),
    shadow X offset inner ⊆ interior (shadow X 0 outer)

/-- The unit cube `[0, 1]³`. -/
def cube : Set (ℝ × ℝ × ℝ) :=
  {(x, y, z) | (x ∈ unitInterval) ∧ (y ∈ unitInterval) ∧ (z ∈ unitInterval)}

/-- The unit cube is Rupert. -/
theorem isRupert_cube : IsRupert cube := by
  sorry

/-- Not every convex polyhedron with nonempty interior is Rupert. -/
theorem exists_not_isRupert :
    ∃ vertices : Finset (ℝ × ℝ × ℝ),
      (interior (convexHull ℝ (vertices : Set (ℝ × ℝ × ℝ)))).Nonempty ∧
        ¬IsRupert (convexHull ℝ (vertices : Set (ℝ × ℝ × ℝ))) := by
  sorry

end Rupert
