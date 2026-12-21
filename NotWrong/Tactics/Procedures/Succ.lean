/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.DiscreteOrder
public import EvenWrong.Tactics.Languages

/-!
# Successor: `Th(ℕ, S, 0)`

Every term is `S^a 0` or `S^a x`, so an atomic formula with terms of depth at most `m` only asks
whether the difference of two values (or of a value and `0`) is a given number of absolute value at
most `m`. The game of `(ℕ, ≤)` with differences clamped to `2 ^ (k + m)` answers these, so the
candidates of `(ℕ, ≤)` at depth `k + m` decide the sentences whose terms have depth at most `m`.
-/

@[expose] public section

namespace FODecide.Succ

open FirstOrder FirstOrder.Language Structure FODecide.Theories FODecide.DiscreteOrder
  FODecide.DiscreteOrder.Nat

/-- Every term is `S^a` applied to `0` or to a variable. -/
theorem tval_eq {n : ℕ} (t : succLang.Term (Empty ⊕ Fin n)) :
    ∃ b : Fin (n + 1), ∃ a ≤ tdepth t, ∀ xs : Fin n → ℕ, ((tval xs t : ℕ) : ℤ) = lift xs b + a := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact ⟨i.succ, 0, Nat.zero_le _, fun xs => by simp [tval]⟩
  | @func l f ts ih =>
    cases f with
    | zero => exact ⟨0, 0, Nat.zero_le _, fun xs => by simp only [lift_zero]; rfl⟩
    | succ =>
      obtain ⟨b, a, ha, h⟩ := ih 0
      refine ⟨b, a + 1, Nat.succ_le_of_lt (ha.trans_lt (tdepth_le_of_func 0)), fun xs => ?_⟩
      change ((tval xs (ts 0) + 1 : ℕ) : ℤ) = _
      push_cast
      rw [h]
      ring

theorem eq_iff_of_cap {c : ℕ} {d d' e : ℤ} (h : cap c d = cap c d') (he : |e| < 2 ^ c) :
    d = e ↔ d' = e := by
  rw [abs_lt] at he
  simp only [cap] at h
  omega

/-- The game of `(ℕ, ≤)` with differences clamped to `2 ^ (k + m)` respects the terms of depth at
most `m`. -/
def backForth (m : ℕ) : BackForthBelow succLang ℕ ℕ m where
  E k _ xs ys := Gap (k + m) (lift xs) (lift ys)
  eq_iff k _ xs ys h t₁ t₂ h₁ h₂ := by
    obtain ⟨b₁, a₁, ha₁, e₁⟩ := tval_eq t₁
    obtain ⟨b₂, a₂, ha₂, e₂⟩ := tval_eq t₂
    have hm : (m : ℤ) < 2 ^ (k + m) := by
      have := Nat.lt_two_pow_self (n := m)
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_add_left m k)
      exact_mod_cast (by omega : m < 2 ^ (k + m))
    have := eq_iff_of_cap (h b₁ b₂) (e := (a₁ : ℤ) - a₂) (by rw [abs_lt]; constructor <;> omega)
    rw [← Nat.cast_inj (R := ℤ), ← Nat.cast_inj (R := ℤ) (m := tval ys t₁), e₁, e₁, e₂, e₂]
    constructor <;> intro e <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;>
      linarith
  rel_iff _ _ _ _ _ _ R := Empty.elim R
  forth k _ xs ys h x := by
    rw [show k + 1 + m = k + m + 1 by omega] at h
    obtain ⟨y, -, hy⟩ := forth h x
    exact ⟨y, hy⟩
  back k _ xs ys h y := by
    rw [show k + 1 + m = k + m + 1 by omega] at h
    obtain ⟨x, -, hx⟩ := forth h.symm y
    exact ⟨x, hx.symm⟩

/-- The candidates of `(ℕ, ≤)` at depth `k + m`. -/
def cand (m k n : ℕ) (xs : Fin n → ℕ) : List ℕ := Nat.cand (k + m) n xs

theorem exists_cand (m k n : ℕ) (xs : Fin n → ℕ) (x : ℕ) :
    ∃ y ∈ cand m k n xs, (backForth m).E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y) :=
  Nat.exists_cand (k + m) n xs x

/-- There are no relation symbols. -/
def rel {l : ℕ} (R : succLang.Relations l) (_ : Fin l → ℕ) : Bool := Empty.elim R

theorem rel_iff {l : ℕ} (R : succLang.Relations l) (xs : Fin l → ℕ) :
    rel R xs = true ↔ RelMap R xs :=
  Empty.elim R

/-- The decision procedure for `Th(ℕ, S, 0)`. -/
def dp : DecisionProcedure succLang ℕ :=
  DecisionProcedure.ofBackForthBelow rel cand rel_iff backForth exists_cand

theorem dp_isComplete : dp.IsComplete :=
  DecisionProcedure.ofBackForthBelow_isComplete _ _ _ _ _

end FODecide.Succ
