/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.ToMathlib.DirectAffineIsometryEquiv

/-! # Rationality of the minimal piercing density of a polyomino

This file concerns the [Blocking Polyominoes problem](https://tinyurl.com/3nka6h5e)
[h/t](https://discord.com/channels/1154493176548184134/1212222267405242399/1516546341692772494).

We work on the planar integer grid `ℤ × ℤ`. A **polyomino** is a finite, nonempty, edge-connected
set of grid cells. A subset `S ⊆ ℤ × ℤ` **blocks** a polyomino `P` when `S` meets every placement
of `P` on the grid; such an `S` is called a *transversal*. Among all transversals one looks for the
one of smallest **density** — the limiting proportion of grid points it occupies.

We state three placement variants (which can differ for polyominoes lacking the corresponding
symmetries):
- **All grid isometries** (`f : (ℤ × ℤ) ≃ᵢ (ℤ × ℤ)`): translations, rotations, and reflections,
  as in Golomb's original problem and Klamkin and Liu, *Polyominoes on the infinite checkerboard*
  (1980).
- **Direct grid isometries** (`f : (ℤ × ℤ) ≃ᵃⁱ⁺[ℤ] (ℤ × ℤ)`): translations and rotations only,
  excluding reflections.
- **Translations only** (`v : ℤ × ℤ`): axis-aligned translates of `P`.

For each variant we ask whether the minimal density is always rational (reflecting that an optimal
transversal can be taken to be periodic), algebraic, and computable (individually, uniformly by
approximation, and uniformly as an exact rational).

See also this
[Math StackExchange question](https://math.stackexchange.com/questions/5136087/blocking-v-pentominoes-on-an-infinite-square-grid)
and [this paper](https://www.sciencedirect.com/science/article/pii/0097316582900759).

# TODO

- Revisit computability/complexity statements once `cslib` has high-level `PolyTime`/complexity
  classes on `List`/`ℚ` (currently using Mathlib's `Computable`).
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

/-! ## Placements and transversals

On `ℤ × ℤ` equipped with its default `L∞` (`Prod`) metric, a bijective isometry
`f : (ℤ × ℤ) ≃ᵢ (ℤ × ℤ)` is a grid symmetry (rotation or reflection) followed by a translation,
while a direct affine isometry `f : (ℤ × ℤ) ≃ᵃⁱ⁺[ℤ] (ℤ × ℤ)` excludes reflections (rotations and
translations only). -/

/-- `S` is a *transversal* of `P` under all grid isometries: it meets every image of `P` under a
rotation or reflection followed by a translation. -/
def IsTransversal (P S : Set (ℤ × ℤ)) : Prop :=
  ∀ f : (ℤ × ℤ) ≃ᵢ (ℤ × ℤ), (S ∩ f '' P).Nonempty

/-- `S` is a *direct transversal* of `P` under orientation-preserving grid isometries: it meets
every image of `P` under a rotation followed by a translation (excluding reflections). -/
def IsDirectTransversal (P S : Set (ℤ × ℤ)) : Prop :=
  ∀ f : (ℤ × ℤ) ≃ᵃⁱ⁺[ℤ] (ℤ × ℤ), (S ∩ f '' P).Nonempty

/-- `S` is a *translation transversal* of `P` when it meets every translate of `P`. -/
def IsTranslationTransversal (P S : Set (ℤ × ℤ)) : Prop :=
  ∀ v : ℤ × ℤ, (S ∩ (· + v) '' P).Nonempty

theorem IsTransversal.toDirect {P S : Set (ℤ × ℤ)} (h : IsTransversal P S) :
    IsDirectTransversal P S :=
  fun f => h f.toIsometryEquiv

theorem IsDirectTransversal.toTranslation {P S : Set (ℤ × ℤ)} (h : IsDirectTransversal P S) :
    IsTranslationTransversal P S := by
  intro v
  have hv := h (DirectAffineIsometryEquiv.constVAdd ℤ (ℤ × ℤ) v)
  simpa [DirectAffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_comm] using hv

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

/-- The minimal density of a transversal of `P` under all grid isometries (translations, rotations,
and reflections). -/
noncomputable def minimalDensity (P : Set (ℤ × ℤ)) : ℝ :=
  sInf (upperDensity '' { S | IsTransversal P S })

/-- The minimal density of a direct transversal of `P` under orientation-preserving grid isometries
(translations and rotations, excluding reflections). -/
noncomputable def minimalDirectDensity (P : Set (ℤ × ℤ)) : ℝ :=
  sInf (upperDensity '' { S | IsDirectTransversal P S })

/-- The minimal density of a translation transversal of `P` (translations only). -/
noncomputable def minimalTranslationDensity (P : Set (ℤ × ℤ)) : ℝ :=
  sInf (upperDensity '' { S | IsTranslationTransversal P S })

/-! ## Comparison between placement variants -/

/-- Requiring fewer placements cannot increase the minimal density: allowing reflections can only
raise the density relative to rotations and translations alone. -/
theorem minimalDirectDensity_le_minimalDensity (P : Polyomino) :
    minimalDirectDensity P.cells ≤ minimalDensity P.cells := by
  sorry

/-- Allowing rotations can only raise the minimal density relative to translations alone. -/
theorem minimalTranslationDensity_le_minimalDirectDensity (P : Polyomino) :
    minimalTranslationDensity P.cells ≤ minimalDirectDensity P.cells := by
  sorry

/-- There exists a polyomino for which allowing reflections strictly increases the minimal
transversal density compared to rotations and translations only. -/
theorem exists_minimalDirectDensity_lt_minimalDensity :
    ∃ P : Polyomino, minimalDirectDensity P.cells < minimalDensity P.cells := by
  sorry

/-- There exists a polyomino for which allowing rotations strictly increases the minimal
transversal density compared to translations only. -/
theorem exists_minimalTranslationDensity_lt_minimalDirectDensity :
    ∃ P : Polyomino, minimalTranslationDensity P.cells < minimalDirectDensity P.cells := by
  sorry

/-! ## All isometries (translations, rotations, and reflections) -/

/-- For any polyomino in the plane, the minimal density of a subset of the integer grid that touches
every isometric placement of that polyomino is rational. -/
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

/-! ## Direct isometries (translations and rotations, no reflections) -/

/-- **Question.** Under translations and rotations only (excluding reflections), is the minimal
transversal density always rational? -/
theorem minimalDirectDensity_rational (P : Polyomino) :
    ∃ q : ℚ, minimalDirectDensity P.cells = (q : ℝ) := by
  sorry

/-- A weakening of `minimalDirectDensity_rational`: the minimal direct density is algebraic. -/
theorem minimalDirectDensity_algebraic (P : Polyomino) :
    IsAlgebraic ℚ (minimalDirectDensity P.cells) := by
  sorry

/-- **Question.** For every polyomino, is the minimal direct density a computable real? -/
theorem minimalDirectDensity_computable (P : Polyomino) :
    ∃ f : ℕ → ℚ, Computable f ∧
      ∀ k, |(f k : ℝ) - minimalDirectDensity P.cells| ≤ 1 / (k + 1) := by
  sorry

/-- **Question.** Uniform approximation of `minimalDirectDensity` given the list of cells. -/
theorem minimalDirectDensity_approx_computable :
    ∃ f : List (ℤ × ℤ) → ℕ → ℚ, Computable₂ f ∧ ∀ (P : Polyomino) (l : List (ℤ × ℤ)),
      {x | x ∈ l} = P.cells → ∀ k, |(f l k : ℝ) - minimalDirectDensity P.cells| ≤ 1 / (k + 1) := by
  sorry

/-- **Question.** Exact computation of the rational `minimalDirectDensity`. -/
theorem minimalDirectDensity_exact_computable :
    ∃ f : List (ℤ × ℤ) → ℚ, Computable f ∧ ∀ (P : Polyomino) (l : List (ℤ × ℤ)),
      {x | x ∈ l} = P.cells → (f l : ℝ) = minimalDirectDensity P.cells := by
  sorry

/-! ## Translations only -/

/-- **Question.** Under translations only, is the minimal transversal density always rational? -/
theorem minimalTranslationDensity_rational (P : Polyomino) :
    ∃ q : ℚ, minimalTranslationDensity P.cells = (q : ℝ) := by
  sorry

/-- A weakening of `minimalTranslationDensity_rational`: the minimal translation density is
algebraic. -/
theorem minimalTranslationDensity_algebraic (P : Polyomino) :
    IsAlgebraic ℚ (minimalTranslationDensity P.cells) := by
  sorry

/-- **Question.** For every polyomino, is the minimal translation density a computable real? -/
theorem minimalTranslationDensity_computable (P : Polyomino) :
    ∃ f : ℕ → ℚ, Computable f ∧
      ∀ k, |(f k : ℝ) - minimalTranslationDensity P.cells| ≤ 1 / (k + 1) := by
  sorry

/-- **Question.** Uniform approximation of `minimalTranslationDensity` given the list of cells. -/
theorem minimalTranslationDensity_approx_computable :
    ∃ f : List (ℤ × ℤ) → ℕ → ℚ, Computable₂ f ∧ ∀ (P : Polyomino) (l : List (ℤ × ℤ)),
      {x | x ∈ l} = P.cells →
      ∀ k, |(f l k : ℝ) - minimalTranslationDensity P.cells| ≤ 1 / (k + 1) := by
  sorry

/-- **Question.** Exact computation of the rational `minimalTranslationDensity`. -/
theorem minimalTranslationDensity_exact_computable :
    ∃ f : List (ℤ × ℤ) → ℚ, Computable f ∧ ∀ (P : Polyomino) (l : List (ℤ × ℤ)),
      {x | x ∈ l} = P.cells → (f l : ℝ) = minimalTranslationDensity P.cells := by
  sorry

end PolyominoCover
