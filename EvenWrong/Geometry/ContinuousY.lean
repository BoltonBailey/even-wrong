/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # The game of Y on a continuous board

In the game of Y, players color the cells of a triangular board, and a player wins by connecting
all three sides with a single color; a full board always has a winner.

This file asks about a continuous version of this theorem.
If we two-color a continuous triangle,
is there necessarily a point with monochromatic paths to all three sides?

We also state two versions for tame colorings, which are limits of the discrete game.
See also Hamkins and Leonessa, *Infinite Hex is a draw*.
-/

@[expose] public section

namespace ContinuousY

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

/-- **Question.** Every two-coloring of the triangle has a `Y`. -/
theorem forall_hasY : ∀ c, HasY c := by
  sorry

/-- **Question.** The negation of `forall_hasY`: some two-coloring of the triangle has no `Y`. -/
theorem exists_not_hasY : ∃ c, ¬HasY c := by
  sorry

/-- For closed color classes, some connected monochromatic set meets all three sides. -/
theorem exists_connected_of_isClosed (A B : Set (Fin 3 → ℝ)) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : triangle ⊆ A ∪ B) :
    ∃ C : Set (Fin 3 → ℝ), IsConnected C ∧ C ⊆ triangle ∧ (C ⊆ A ∨ C ⊆ B) ∧
      ∀ i, (C ∩ side i).Nonempty := by
  sorry

/-- A coloring is polygonal when one color class is a finite union of convex polygons. -/
def IsPolygonal (c : (Fin 3 → ℝ) → Bool) : Prop :=
  ∃ polygons : Finset (Finset (Fin 3 → ℝ)),
    colorClass c true = triangle ∩ ⋃ s ∈ polygons, convexHull ℝ (s : Set (Fin 3 → ℝ))

/-- Polygonal colorings have a `Y`. -/
theorem hasY_of_isPolygonal {c : (Fin 3 → ℝ) → Bool} (hc : IsPolygonal c) : HasY c := by
  sorry

end ContinuousY
