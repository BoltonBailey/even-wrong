/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import EvenWrong.Tactics.Finite
public import EvenWrong.Tactics.Tactic

/-!
# Example: `fo_decide` on `Fin 3`

The language of ordered rings (`0`, `1`, `+`, `*`, `≤`) interpreted in `Fin 3`, decided by the
brute-force procedure `FODecide.finite`. This file shows everything a new structure has to
provide:
1. the language and the structure;
2. one `@[fo_interp]` lemma per symbol, saying how it is written in Lean;
3. a decision procedure, tagged `@[fo_decision_procedure]`.
-/

@[expose] public section

namespace FODecide.Examples.FinThree

open FirstOrder FirstOrder.Language

/-- Function symbols: constants `0` and `1`, binary `+` and `*`. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

/-- Relation symbols: binary `≤`. -/
inductive Rel : ℕ → Type
  | le : Rel 2

/-- The language of ordered rings. -/
def L : Language := ⟨Func, Rel⟩

instance : L.Structure (Fin 3) where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .le, x => x 0 ≤ x 1

instance (n : ℕ) (R : L.Relations n) (x : Fin n → Fin 3) : Decidable (Structure.RelMap R x) := by
  change Rel n at R
  cases R
  exact inferInstanceAs (Decidable (x 0 ≤ x 1))

@[fo_interp] theorem funMap_zero : Structure.funMap (L := L) Func.zero ![] = (0 : Fin 3) := rfl
@[fo_interp] theorem funMap_one : Structure.funMap (L := L) Func.one ![] = (1 : Fin 3) := rfl
@[fo_interp] theorem funMap_add (a b : Fin 3) :
    Structure.funMap (L := L) Func.add ![a, b] = a + b := rfl
@[fo_interp] theorem funMap_mul (a b : Fin 3) :
    Structure.funMap (L := L) Func.mul ![a, b] = a * b := rfl
@[fo_interp] theorem relMap_le (a b : Fin 3) :
    Structure.RelMap (L := L) Rel.le ![a, b] ↔ a ≤ b := Iff.rfl

/-- Brute force over the three elements. -/
@[fo_decision_procedure]
def decide : DecisionProcedure L (Fin 3) :=
  finite (List.finRange 3) List.mem_finRange

example : ∀ a b : Fin 3, a + b = b + a := by fo_decide

example : ∀ a : Fin 3, ∃ b : Fin 3, a + b = 0 := by fo_decide using decide

example : ∀ a : Fin 3, a ≠ 0 → ∃ b : Fin 3, a * b = 1 := by fo_decide

example : ¬∀ a b : Fin 3, a ≤ b → a + 1 ≤ b + 1 := by fo_decide

example : ∃ a : Fin 3, ∀ b : Fin 3, a ≤ b ∧ (a * b = a) := by fo_decide

example : (∀ a : Fin 3, a * a = a) ↔ False := by fo_decide

end FODecide.Examples.FinThree
