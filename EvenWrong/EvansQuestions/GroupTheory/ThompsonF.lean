/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Amenability of Thompson's group `F`

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

Entry #56 of [Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems),
listed there without a Lean statement.

Thompson's group `F` has the finite presentation
`F = ⟨a, b | [a b⁻¹, a⁻¹ b a] = 1, [a b⁻¹, a⁻² b a²] = 1⟩`.
By the Brin–Squier theorem `F` contains no non-abelian free subgroup `F₂`, so it was a celebrated
candidate for the von Neumann–Day problem; whether `F` itself is amenable has remained one of the
most notorious open questions in geometric group theory (Geoghegan, 1979).

We state amenability for discrete groups via the Følner criterion, which is elementary and
equivalent to the existence of a left-invariant mean on `ℓ^∞(G)`.
-/

@[expose] public section

namespace ThompsonF

open FreeGroup

/-- The commutator `x * y * x⁻¹ * y⁻¹` in a group. -/
def comm {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

/-- The two defining relators of Thompson's group `F` on generators `a = of 0`, `b = of 1`:
`[a b⁻¹, a⁻¹ b a]` and `[a b⁻¹, a⁻² b a²]`. -/
def relators : Set (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  {comm (a * b⁻¹) (a⁻¹ * b * a), comm (a * b⁻¹) (a⁻¹ * a⁻¹ * b * a * a)}

/-- **Thompson's group `F`**, defined by its standard two-generator, two-relator presentation. -/
abbrev F : Type :=
  PresentedGroup relators

open scoped Classical in
/-- A discrete group `G` is *amenable* (Følner's criterion) if for every finite subset `S ⊆ G` and
every `ε > 0`, there is a nonempty finite subset `K ⊆ G` whose left translates by elements of `S`
barely leave `K`: `|(s • K) \ K| < ε · |K|` for all `s ∈ S`. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε →
    ∃ K : Finset G, K.Nonempty ∧
      ∀ s ∈ S, (((K.image (s * ·)) \ K).card : ℝ) < ε * (K.card : ℝ)

/-! ## Challenges -/

/-- **Is Thompson's group `F` amenable?** -/
theorem isAmenable_F : IsAmenable F := by
  sorry

/-- **Is Thompson's group `F` non-amenable?** The "even wrong" companion to
`ThompsonF.isAmenable_F`; exactly one of the two is true. -/
theorem not_isAmenable_F : ¬IsAmenable F := by
  sorry

/-- Every abelian group is amenable (a sanity check on the Følner definition). -/
theorem isAmenable_of_commGroup (G : Type*) [CommGroup G] : IsAmenable G := by
  sorry

/-- The free group of rank `2` is *not* amenable (the guardrail showing `IsAmenable` is nontrivial).
-/
theorem not_isAmenable_freeGroup_two : ¬IsAmenable (FreeGroup (Fin 2)) := by
  sorry

/-- **Brin–Squier theorem** (1985): Thompson's group `F` contains no subgroup isomorphic to the
free group of rank `2`. This is known, and explains why non-amenability of `F` cannot be deduced
from a free subgroup. -/
theorem no_freeGroup_two_embedding (φ : FreeGroup (Fin 2) →* F) :
    ¬Function.Injective φ := by
  sorry

/-- Sanity check on the presentation: `F` is infinite. -/
theorem infinite_F : Infinite F := by
  sorry

end ThompsonF
