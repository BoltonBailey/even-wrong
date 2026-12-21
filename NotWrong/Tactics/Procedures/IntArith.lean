/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.Presburger
public import NotWrong.Tactics.Procedures.LinearReal

/-!
# Presburger arithmetic on `ℤ` and `ℕ`

`Th(ℤ, 0, 1, +, ≤)`, `Th(ℕ, 0, 1, +, ≤)` and `Th(ℤ, 0, +, -)`, decided by Cooper's algorithm
(`NotWrong.Tactics.Procedures.Presburger`). Over `ℕ` the quantifiers range over the nonnegative
integers.
-/

@[expose] public section

namespace FODecide.Presburger

open FirstOrder FirstOrder.Language Structure FODecide.Theories FODecide.LinearQE PF

/-- The atom `≤` over `ℤ`: `a ≤ b ↔ a - b - 1 < 0`. -/
def atomLe {l : ℕ} : orderedAddLang.Relations l → (Fin l → Lin) → PF
  | LERel.le, ls => mkLt (((ls 0).sub (ls 1)).add (Lin.const (-1)))

/-- Quantified variables range over all integers. -/
def domInt : PF := .tt

/-- Quantified variables range over the nonnegative integers. -/
def domNat : PF := .not (.lt (Lin.var 0))

/-! ### `(ℤ, 0, 1, +, ≤)` -/

theorem specIntOA : Spec (M := ℤ) id linOA atomLe domInt where
  inj := Function.injective_id
  dom_iff z ρ := by simp [domInt, eval]
  lin_eval t xs := linOA_eval (K := ℤ) t xs
  atom_iff R ts xs := by
    cases R
    simp only [atomLe, eval_mkLt, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Int.cast_id]
    rw [show ∀ x : Fin _ → ℤ, envOf (id ∘ x) = envOf x from fun _ => rfl, linOA_eval (K := ℤ),
      linOA_eval (K := ℤ)]
    change _ ↔ tval xs (ts 0) ≤ tval xs (ts 1)
    omega

/-- The decision procedure for `Th(ℤ, 0, 1, +, ≤)`. -/
def intDP : DecisionProcedure orderedAddLang ℤ :=
  DecisionProcedure.ofPresburger id linOA atomLe domInt specIntOA

theorem intDP_isComplete : intDP.IsComplete :=
  DecisionProcedure.ofPresburger_isComplete _ _ _ _ _

/-! ### `(ℕ, 0, 1, +, ≤)` -/

theorem linOA_eval_nat {n : ℕ} (t : orderedAddLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    (linOA t).eval (envOf (((↑) : ℕ → ℤ) ∘ xs)) = ((tval xs t : ℕ) : ℤ) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact eval_var_envOf _ i
  | func f ts ih =>
    cases f with
    | zero => simp [linOA]; rfl
    | one => simp [linOA]; rfl
    | add =>
      simp only [linOA, Lin.eval_add, ih]
      change _ = ((tval xs (ts 0) + tval xs (ts 1) : ℕ) : ℤ)
      push_cast
      rfl

theorem specNatOA : Spec (M := ℕ) (↑) linOA atomLe domNat where
  inj := Nat.cast_injective
  dom_iff z ρ := by
    simp only [domNat, eval, Lin.eval_var, cons, not_lt]
    exact ⟨fun h => ⟨z.toNat, Int.toNat_of_nonneg h⟩, by rintro ⟨m, rfl⟩; positivity⟩
  lin_eval t xs := linOA_eval_nat t xs
  atom_iff R ts xs := by
    cases R
    simp only [atomLe, eval_mkLt, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Int.cast_id,
      linOA_eval_nat]
    change _ ↔ tval xs (ts 0) ≤ tval xs (ts 1)
    omega

/-- The decision procedure for `Th(ℕ, 0, 1, +, ≤)`. -/
def natDP : DecisionProcedure orderedAddLang ℕ :=
  DecisionProcedure.ofPresburger (↑) linOA (fun {_} => atomLe) domNat specNatOA

theorem natDP_isComplete : natDP.IsComplete :=
  DecisionProcedure.ofPresburger_isComplete _ _ _ _ _

/-! ### `(ℤ, 0, +, -)` -/

/-- There are no relation symbols. -/
def atomNone {l : ℕ} (R : addGroupLang.Relations l) (_ : Fin l → Lin) : PF := Empty.elim R

theorem specIntAG : Spec (M := ℤ) id linAG atomNone domInt where
  inj := Function.injective_id
  dom_iff z ρ := by simp [domInt, eval]
  lin_eval t xs := linAG_eval (K := ℤ) t xs
  atom_iff R := Empty.elim R

/-- The decision procedure for `Th(ℤ, 0, +, -)`. -/
def intAddDP : DecisionProcedure addGroupLang ℤ :=
  DecisionProcedure.ofPresburger id linAG atomNone domInt specIntAG

theorem intAddDP_isComplete : intAddDP.IsComplete :=
  DecisionProcedure.ofPresburger_isComplete _ _ _ _ _

end FODecide.Presburger
