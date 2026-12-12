/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Packing unit squares in a square

What is the smallest square containing `n` non-overlapping unit squares? For fixed `n` this is a
first-order question about the reals, so it is in principle solvable by quantifier elimination. In
particular the optimal side length is always algebraic (`minSide_isAlgebraic`).

The definitions follow `FormalConjectures.Wikipedia.SquarePacking` in `formal_conjectures`, which
cannot be imported here as it is not a `module`.

## The case `n = 17`

[The Squares Project](https://jlevy.github.io/squares/) reports two candidate proofs from
October 2026 that Bidwell's 1998 packing is optimal, one of them in Lean, with
`s(17) = 4.67553009360455…`. As of writing, its register has not recorded an independent replay.
-/

@[expose] public section

namespace SquarePacking

/-- The Euclidean plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The open axis-aligned square with the given side length. Squares are open so that packed
squares may touch along their boundaries. -/
def Square (side : ℝ) : Set E :=
  {p | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/-- `n` pairwise disjoint isometric copies of the unit square inside `S`. -/
structure Packing (n : ℕ) (S : Set E) where
  /-- The isometries placing each unit square. -/
  embeddings : Fin n → (E ≃ᵢ E)
  /-- The placed squares are pairwise disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' Square 1) (embeddings j '' Square 1)
  /-- The placed squares lie inside `S`. -/
  inside : ∀ i, embeddings i '' Square 1 ⊆ S

/-- The side lengths of squares that can hold `n` unit squares. -/
def feasibleSides (n : ℕ) : Set ℝ :=
  {x | Nonempty (Packing n (Square x))}

/-- The smallest side length of a square that can hold `n` unit squares. -/
noncomputable def minSide (n : ℕ) : ℝ :=
  sInf (feasibleSides n)

/-- By compactness, an optimal packing exists. -/
theorem isLeast_minSide (n : ℕ) (hn : 0 < n) : IsLeast (feasibleSides n) (minSide n) := by
  sorry

/-- Feasibility of a side length is first-order over the reals, so by quantifier elimination the
optimal side length is algebraic. -/
theorem minSide_isAlgebraic (n : ℕ) (hn : 0 < n) : IsAlgebraic ℚ (minSide n) := by
  sorry

/-- Seventeen unit squares fit in a square of side `4.6756` (Bidwell, 1998). -/
theorem minSide_seventeen_le : minSide 17 ≤ 4.6756 := by
  sorry

/-- The reported value of `s(17)`, to the precision quoted above: Bidwell's packing is optimal. -/
theorem minSide_seventeen_mem :
    minSide 17 ∈ Set.Icc (4.67553009360455 : ℝ) 4.67553009360456 := by
  sorry

end SquarePacking
