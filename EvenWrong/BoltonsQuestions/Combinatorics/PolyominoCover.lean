/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Rationality of the minimal piercing density of a polyomino

This file concerns the [Blocking Polyominoes problem](https://tinyurl.com/3nka6h5e)
[h/t](https://discord.com/channels/1154493176548184134/1212222267405242399/1516546341692772494).

We work on the planar integer grid `ℤ × ℤ`. A **polyomino** is a finite, nonempty, edge-connected
set of grid cells. A subset `S ⊆ ℤ × ℤ` **blocks** a polyomino `P` when `S` meets every placement
of `P` on the grid, where placements may be translated, rotated and reflected, as in Golomb's
original problem and in Klamkin and Liu, *Polyominoes on the infinite checkerboard* (1980); such
an `S` is called a *transversal*. Among all transversals one looks for the one of smallest
**density** — the limiting proportion of grid points it occupies.

The claim formalized here (left as `sorry`) is:

> For every polyomino in the plane, the minimal density of a subset of the integer grid that
> touches every placement of that polyomino is rational.


This is the discrete analogue of a covering/piercing problem; the rationality reflects the fact that
an optimal transversal can be taken to be periodic.

We also ask whether the density is algebraic, and whether it is computable.

See also this
[Math StackExchange question](https://math.stackexchange.com/questions/5136087/blocking-v-pentominoes-on-an-infinite-square-grid)
and [this paper](https://www.sciencedirect.com/science/article/pii/0097316582900759).


# TODO

- state the variants where placements may only be translated, or only translated and rotated.
  These differ for polyominoes without the corresponding symmetries.
- Change the definitions of computable to use cslib derived notions?
- Add complexity of the algorithms if they exist?

-/

@[expose] public section

namespace PolyominoCover

/-! ## Polyominoes -/

/-- Two grid cells are *edge-adjacent* when they differ by exactly one in a single coordinate
(rook adjacency for a single step). -/
def Adjacent (a b : ℤ × ℤ) : Prop :=
  (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1

/-- A set of cells is *connected* when any two of its cells are joined by a path of edge-adjacent
cells that stays inside the set. -/
def IsConnected (P : Set (ℤ × ℤ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ Adjacent x y) a b

/-- A polyomino: a finite, nonempty, edge-connected set of cells in the planar integer grid. -/
structure Polyomino where
  /-- The cells making up the polyomino. -/
  cells : Set (ℤ × ℤ)
  finite : cells.Finite
  nonempty : cells.Nonempty
  connected : IsConnected cells

/-! ## Placements and transversals -/

/-- One of the eight symmetries of the grid fixing the origin: optionally swap the coordinates,
then optionally negate each of them. -/
def orient (swap neg₁ neg₂ : Bool) (x : ℤ × ℤ) : ℤ × ℤ :=
  let y := if swap then (x.2, x.1) else x
  (if neg₁ then -y.1 else y.1, if neg₂ then -y.2 else y.2)

/-- The translate of a cell set `P` by a vector `v`. -/
def translate (P : Set (ℤ × ℤ)) (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  (· + v) '' P

/-- `S` is a *transversal* of `P` when it meets every placement of `P`: every image of `P` under a
symmetry of the grid, i.e. a rotation or reflection followed by a translation. -/
def IsTransversal (P : Set (ℤ × ℤ)) (S : Set (ℤ × ℤ)) : Prop :=
  ∀ (swap neg₁ neg₂ : Bool) (v : ℤ × ℤ), (S ∩ translate (orient swap neg₁ neg₂ '' P) v).Nonempty

/-! ## Density

The density of a subset of the grid is measured against axis-aligned square boxes centred at the
origin, taking the limit superior of the occupied proportion as the boxes grow. -/

/-- The `(2n+1) × (2n+1)` axis-aligned box of grid cells centred at the origin. -/
noncomputable def boxFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))

open Classical in
/-- The number of cells of `S` lying in the box of radius `n`. -/
noncomputable def boxCount (S : Set (ℤ × ℤ)) (n : ℕ) : ℕ :=
  ((boxFinset n).filter (· ∈ S)).card

/-- The (upper) density of a subset of the grid: the limit superior, as the box grows, of the
proportion of box cells occupied by `S`. -/
noncomputable def upperDensity (S : Set (ℤ × ℤ)) : ℝ :=
  Filter.limsup (fun n : ℕ => (boxCount S n : ℝ) / ((boxFinset n).card : ℝ)) Filter.atTop

/-- The minimal density of a transversal of `P`: the infimum of the densities of subsets of the
grid that touch every placement of `P`. -/
noncomputable def minimalDensity (P : Set (ℤ × ℤ)) : ℝ :=
  sInf (upperDensity '' { S | IsTransversal P S })

/-! ## The claim -/

/-- For any polyomino in the plane, the minimal density of a subset of the integer grid that touches
every placement of that polyomino is rational.
-/
theorem minimalDensity_rational (P : Polyomino) :
    ∃ q : ℚ, minimalDensity P.cells = (q : ℝ) := by
  sorry

/-- A weakening of `minimalDensity_rational`: the minimal density is algebraic. -/
theorem minimalDensity_algebraic (P : Polyomino) : IsAlgebraic ℚ (minimalDensity P.cells) := by
  sorry

/-- **Question.** For every polyomino, the minimal density is a computable real: it can be
approximated to any precision by an algorithm, which may depend on the polyomino. This follows from
`minimalDensity_rational`, and also from `minimalDensity_approx_computable`. -/
theorem minimalDensity_computable (P : Polyomino) :
    ∃ f : ℕ → ℚ, Computable f ∧ ∀ k, |(f k : ℝ) - minimalDensity P.cells| ≤ 1 / (k + 1) := by
  sorry

/-- **Question.** The uniform version of `minimalDensity_computable`: a single algorithm, given the
list of cells of the polyomino, approximates the minimal density to any precision. -/
theorem minimalDensity_approx_computable :
    ∃ f : List (ℤ × ℤ) → ℕ → ℚ, Computable₂ f ∧ ∀ (P : Polyomino) (l : List (ℤ × ℤ)),
      {x | x ∈ l} = P.cells → ∀ k, |(f l k : ℝ) - minimalDensity P.cells| ≤ 1 / (k + 1) := by
  sorry

/-- **Question.** The stronger form: an algorithm computes the exact, rational, minimal density. -/
theorem minimalDensity_exact_computable :
    ∃ f : List (ℤ × ℤ) → ℚ, Computable f ∧ ∀ (P : Polyomino) (l : List (ℤ × ℤ)),
      {x | x ∈ l} = P.cells → (f l : ℝ) = minimalDensity P.cells := by
  sorry

end PolyominoCover
