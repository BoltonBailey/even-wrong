/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.Candidates

/-!
# Pure equality

The theory of `ℕ` in the empty language. Every permutation of `ℕ` is an automorphism, so given the
values `xs` of `n` variables, a quantifier only needs to range over the values `xs` and one other
value, which can be found in `0, …, n`.
-/

@[expose] public section

namespace FODecide.PureEquality

open FirstOrder FirstOrder.Language

attribute [local instance] Language.emptyStructure

/-- The candidates for a new variable: the earlier values, and `0, …, n`. -/
def cand (n : ℕ) (xs : Fin n → ℕ) : List ℕ := List.ofFn xs ++ List.range (n + 1)

theorem exists_cand (n : ℕ) (xs : Fin n → ℕ) (x : ℕ) :
    ∃ σ : ℕ ≃[Language.empty] ℕ, (∀ i, σ (xs i) = xs i) ∧ σ x ∈ cand n xs := by
  by_cases hx : x ∈ Set.range xs
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨Language.Equiv.refl _ _, fun _ => rfl, by simp [cand]⟩
  · have hcard : (Finset.univ.image xs).card < (Finset.range (n + 1)).card := by
      have := Finset.card_image_le (s := Finset.univ) (f := xs)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      simp only [Finset.card_range]
      omega
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨StrongHomClass.toEquiv (Equiv.swap x y), fun i => ?_, ?_⟩
    · have h1 : xs i ≠ x := fun h => hx ⟨i, h⟩
      have h2 : xs i ≠ y := fun h => hyx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · change Equiv.swap x y x ∈ cand n xs
      rw [Equiv.swap_apply_left]
      simpa [cand] using Or.inr (Finset.mem_range.1 hy)

/-- There are no relation symbols. -/
def rel {l : ℕ} (R : Language.empty.Relations l) (_ : Fin l → ℕ) : Bool := Empty.elim R

theorem rel_iff {l : ℕ} (R : Language.empty.Relations l) (xs : Fin l → ℕ) :
    rel R xs = true ↔ Structure.RelMap R xs :=
  Empty.elim R

/-- The decision procedure for `Th(ℕ)` in the empty language. -/
def dp : DecisionProcedure Language.empty ℕ :=
  DecisionProcedure.ofCandidates rel cand rel_iff exists_cand

theorem dp_isComplete : dp.IsComplete :=
  DecisionProcedure.ofCandidates_isComplete _ _ _ _

end FODecide.PureEquality
