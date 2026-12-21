/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.BackForth

/-!
# Discrete orders: `Th(ℤ, ≤)` and `Th(ℕ, ≤)`

Two tuples of integers survive `k` rounds of the Ehrenfeucht–Fraïssé game on `(ℤ, ≤)` when their
pairwise differences agree after clamping to `[-2^k, 2^k]`. In the next round a new value either
lies within `2^k` of an earlier value, and is copied at the same offset, or lies more than `2^k`
from all of them, and is copied `2^k` past the nearest earlier value. So a quantifier over a body
of depth `k` only needs to range over the values within `2^k` of the earlier values (and `0`).
For `ℕ` the point `0` is added to both tuples.
-/

@[expose] public section

namespace FODecide.DiscreteOrder

open FirstOrder FirstOrder.Language Structure

attribute [local instance] Language.orderStructure

/-! ### Clamped differences -/

/-- `d` clamped to `[-2 ^ k, 2 ^ k]`. -/
def cap (k : ℕ) (d : ℤ) : ℤ := max (-2 ^ k) (min d (2 ^ k))

theorem cap_succ {k : ℕ} {a b : ℤ} (h : cap (k + 1) a = cap (k + 1) b) : cap k a = cap k b := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap, pow_succ] at h ⊢
  omega

theorem cap_neg (k : ℕ) (a : ℤ) : cap k (-a) = -cap k a := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap]
  omega

theorem cap_eq_zero_iff {k : ℕ} {a b : ℤ} (h : cap k a = cap k b) : a = 0 ↔ b = 0 := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap] at h
  omega

theorem cap_nonneg_iff {k : ℕ} {a b : ℤ} (h : cap k a = cap k b) : 0 ≤ a ↔ 0 ≤ b := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap] at h
  omega

theorem cap_shift {k : ℕ} {a b e : ℤ} (h : cap (k + 1) a = cap (k + 1) b) (he : |e| ≤ 2 ^ k) :
    cap k (e + a) = cap k (e + b) := by
  rw [abs_le] at he
  simp only [cap, pow_succ] at h ⊢
  omega

theorem cap_of_le {k : ℕ} {a : ℤ} (h : 2 ^ k ≤ a) : cap k a = 2 ^ k := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap]
  omega

theorem cap_of_le_neg {k : ℕ} {a : ℤ} (h : a ≤ -2 ^ k) : cap k a = -2 ^ k := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap]
  omega

theorem le_of_cap {k : ℕ} {a b : ℤ} (h : cap k a = cap k b) (ha : 2 ^ k ≤ a) : 2 ^ k ≤ b := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [cap] at h
  omega

/-! ### The game on `ℤ` -/

/-- The tuples `xs` and `ys` have the same clamped pairwise differences. -/
def Gap (k : ℕ) {n : ℕ} (xs ys : Fin n → ℤ) : Prop :=
  ∀ i j, cap k (xs j - xs i) = cap k (ys j - ys i)

theorem Gap.refl (k : ℕ) {n : ℕ} (xs : Fin n → ℤ) : Gap k xs xs := fun _ _ => rfl

theorem Gap.symm {k n : ℕ} {xs ys : Fin n → ℤ} (h : Gap k xs ys) : Gap k ys xs :=
  fun i j => (h i j).symm

theorem Gap.mono {k n : ℕ} {xs ys : Fin n → ℤ} (h : Gap (k + 1) xs ys) : Gap k xs ys :=
  fun i j => cap_succ (h i j)

theorem Gap.snoc {k n : ℕ} {xs ys : Fin n → ℤ} (h : Gap k xs ys) {x y : ℤ}
    (hx : ∀ j, cap k (x - xs j) = cap k (y - ys j)) :
    Gap k (Fin.snoc xs x) (Fin.snoc ys y) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc, sub_self] <;>
    first
    | exact h _ _
    | exact hx _
    | rw [← neg_sub, cap_neg, hx, ← cap_neg, neg_sub]

/-- A value far from all the `xs` can be copied to any value on the same sides of the `ys`, far
from them. -/
theorem copy_far {k n : ℕ} {xs ys : Fin n → ℤ} {x y : ℤ} (hfar : ∀ i, 2 ^ k < |x - xs i|)
    (hy : ∀ j, (xs j < x → 2 ^ k ≤ y - ys j) ∧ (x < xs j → 2 ^ k ≤ ys j - y)) (j : Fin n) :
    cap k (x - xs j) = cap k (y - ys j) := by
  have hj := hfar j
  have hne : xs j ≠ x := fun e => by
    rw [e, sub_self, abs_zero] at hj
    exact absurd hj (not_lt.2 (by positivity))
  rw [lt_abs] at hj
  rcases lt_or_gt_of_ne hne with h | h
  · rw [cap_of_le (by omega), cap_of_le ((hy j).1 h)]
  · rw [cap_of_le_neg (by omega), cap_of_le_neg (by linarith [(hy j).2 h])]

/-- The forth step: `x` can be answered by a `y` within `2 ^ k` of some `ys i`, or by `0`. -/
theorem Gap.forth {k n : ℕ} {xs ys : Fin n → ℤ} (h : Gap (k + 1) xs ys) (x : ℤ) :
    ∃ y, (y = 0 ∨ ∃ i, |y - ys i| ≤ 2 ^ k) ∧ ∀ j, cap k (x - xs j) = cap k (y - ys j) := by
  classical
  have hK : (0 : ℤ) < 2 ^ k := by positivity
  have hK2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  by_cases hnear : ∃ i, |x - xs i| ≤ 2 ^ k
  · obtain ⟨i, hi⟩ := hnear
    refine ⟨ys i + (x - xs i), Or.inr ⟨i, by simpa using hi⟩, fun j => ?_⟩
    have := cap_shift (h j i) hi
    rw [show x - xs j = x - xs i + (xs i - xs j) by ring,
      show ys i + (x - xs i) - ys j = x - xs i + (ys i - ys j) by ring]
    exact this
  push Not at hnear
  -- order facts transported from `xs` to `ys`
  have hle : ∀ i j, xs i ≤ xs j → ys i ≤ ys j := fun i j hij => by
    have := (cap_nonneg_iff (h i j)).1 (by linarith)
    linarith
  by_cases hL : ∃ i, xs i < x
  · obtain ⟨lo, hlo, hlomax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => xs i < x) xs
      (by obtain ⟨i, hi⟩ := hL; exact ⟨i, by simp [hi]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlo hlomax
    refine ⟨ys lo + 2 ^ k, Or.inr ⟨lo, by simp [abs_of_pos hK]⟩, copy_far hnear fun j => ⟨?_, ?_⟩⟩
    · intro hj
      linarith [hle _ _ (hlomax j hj)]
    · intro hj
      obtain ⟨hi, hhi, hhimin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i => x < xs i) xs ⟨j, by simp [hj]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhi hhimin
      have h1 := hnear hi
      have h2 := hnear lo
      rw [abs_of_neg (by linarith)] at h1
      rw [abs_of_pos (by linarith)] at h2
      have hgap := le_of_cap (h lo hi) (by rw [hK2]; linarith)
      rw [hK2] at hgap
      linarith [hle _ _ (hhimin j hj)]
  · push Not at hL
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, Or.inl rfl, fun j => j.elim0⟩
    obtain ⟨hi, -, hhimin⟩ := Finset.exists_min_image Finset.univ xs
      (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩)
    refine ⟨ys hi - 2 ^ k, Or.inr ⟨hi, by simp [abs_of_pos hK]⟩, copy_far hnear fun j => ⟨?_, ?_⟩⟩
    · intro hj
      exact absurd (hL j) (not_le.2 hj)
    · intro _
      linarith [hle _ _ (hhimin j (Finset.mem_univ _))]

/-- Every term of the language of orders is a variable. -/
theorem term_eq_var {n : ℕ} (t : Language.order.Term (Empty ⊕ Fin n)) :
    ∃ i, t = Term.var (Sum.inr i) := by
  rcases t with (e | i) | ⟨f, _⟩
  · exact e.elim
  · exact ⟨i, rfl⟩
  · exact Empty.elim f

/-! ### `(ℤ, ≤)` -/

namespace Int

/-- The Ehrenfeucht–Fraïssé system of `(ℤ, ≤)`. -/
def backForth : BackForth Language.order ℤ ℤ where
  E k _ xs ys := Gap k xs ys
  eq_iff _ _ xs ys h t₁ t₂ := by
    obtain ⟨i, rfl⟩ := term_eq_var t₁
    obtain ⟨j, rfl⟩ := term_eq_var t₂
    have := cap_eq_zero_iff (h i j)
    change xs i = xs j ↔ ys i = ys j
    rw [eq_comm, ← sub_eq_zero (a := xs j), eq_comm (a := ys i), ← sub_eq_zero (a := ys j)]
    exact this
  rel_iff _ _ xs ys h l R ts := by
    cases R
    obtain ⟨i, hi⟩ := term_eq_var (ts 0)
    obtain ⟨j, hj⟩ := term_eq_var (ts 1)
    change tval xs (ts 0) ≤ tval xs (ts 1) ↔ tval ys (ts 0) ≤ tval ys (ts 1)
    rw [hi, hj]
    change xs i ≤ xs j ↔ ys i ≤ ys j
    rw [← sub_nonneg, ← sub_nonneg (a := ys j)]
    exact cap_nonneg_iff (h i j)
  forth _ _ xs ys h x := by
    obtain ⟨y, -, hy⟩ := Gap.forth h x
    exact ⟨y, h.mono.snoc hy⟩
  back _ _ xs ys h y := by
    obtain ⟨x, -, hx⟩ := Gap.forth h.symm y
    exact ⟨x, (h.symm.mono.snoc hx).symm⟩

/-- The candidates: `0`, and the values within `2 ^ k` of the earlier values. -/
def cand (k n : ℕ) (xs : Fin n → ℤ) : List ℤ :=
  0 :: (List.ofFn xs).flatMap fun a =>
    (List.range (2 * 2 ^ k + 1)).map fun d : ℕ => a + (d : ℤ) - 2 ^ k

theorem mem_cand {k n : ℕ} {xs : Fin n → ℤ} {y : ℤ} (hy : y = 0 ∨ ∃ i, |y - xs i| ≤ 2 ^ k) :
    y ∈ cand k n xs := by
  rcases hy with rfl | ⟨i, hi⟩
  · exact List.mem_cons_self
  refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨xs i, by simp, ?_⟩)
  rw [abs_le] at hi
  have e : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  rw [← e] at hi ⊢
  generalize 2 ^ k = K at hi ⊢
  rw [List.mem_map]
  exact ⟨(y - xs i + K).toNat, List.mem_range.2 (by omega), by omega⟩

theorem exists_cand (k n : ℕ) (xs : Fin n → ℤ) (x : ℤ) :
    ∃ y ∈ cand k n xs, backForth.E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y) := by
  obtain ⟨y, hy0, hy⟩ := Gap.forth (Gap.refl (k + 1) xs) x
  exact ⟨y, mem_cand hy0, (Gap.refl k xs).snoc hy⟩

/-- Deciding `≤`. -/
def rel {l : ℕ} (R : Language.order.Relations l) (xs : Fin l → ℤ) : Bool :=
  match l, R with
  | _, .le => decide (xs 0 ≤ xs 1)

theorem rel_iff {l : ℕ} (R : Language.order.Relations l) (xs : Fin l → ℤ) :
    rel R xs = true ↔ RelMap R xs := by
  cases R
  simp [rel, Structure.RelMap]

/-- The decision procedure for `Th(ℤ, ≤)`. -/
def dp : DecisionProcedure Language.order ℤ :=
  DecisionProcedure.ofBackForth rel cand rel_iff backForth exists_cand

theorem dp_isComplete : dp.IsComplete :=
  DecisionProcedure.ofBackForth_isComplete _ _ _ _ _

end Int

/-! ### `(ℕ, ≤)` -/

namespace Nat

/-- The tuple with `0` added in front, as integers. -/
def lift {n : ℕ} (xs : Fin n → ℕ) : Fin (n + 1) → ℤ := Fin.cons 0 fun i => (xs i : ℤ)

@[simp] theorem lift_zero {n : ℕ} (xs : Fin n → ℕ) : lift xs 0 = 0 := rfl

@[simp] theorem lift_succ {n : ℕ} (xs : Fin n → ℕ) (i : Fin n) : lift xs i.succ = xs i := rfl

theorem lift_snoc {n : ℕ} (xs : Fin n → ℕ) (x : ℕ) :
    lift (Fin.snoc xs x) = Fin.snoc (lift xs) (x : ℤ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [lift_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc, lift_zero]
  · rw [lift_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, lift_succ]

/-- The forth step on `ℕ`: the answer is at most `2 ^ k`, or within `2 ^ k` of some `ys i`. -/
theorem forth {k n : ℕ} {xs ys : Fin n → ℕ} (h : Gap (k + 1) (lift xs) (lift ys)) (x : ℕ) :
    ∃ y : ℕ, (y ≤ 2 ^ k ∨ ∃ i, (y : ℤ) - ys i ≤ 2 ^ k ∧ (ys i : ℤ) - y ≤ 2 ^ k) ∧
      Gap k (lift (Fin.snoc xs x)) (lift (Fin.snoc ys y)) := by
  obtain ⟨y, hy0, hy⟩ := Gap.forth h (x : ℤ)
  have hpos : 0 ≤ y := by
    have := (cap_nonneg_iff (hy 0)).1 (by simp)
    simpa using this
  refine ⟨y.toNat, ?_, ?_⟩
  · have e : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
    rcases hy0 with rfl | ⟨i, hi⟩
    · exact Or.inl (by simp)
    rw [abs_le] at hi
    refine Fin.cases (fun hi => Or.inl ?_) (fun i hi => Or.inr ⟨i, ?_⟩) i hi
    · rw [lift_zero] at hi
      rw [← e] at hi
      omega
    · rw [lift_succ] at hi
      rw [Int.toNat_of_nonneg hpos]
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  · rw [lift_snoc, lift_snoc, Int.toNat_of_nonneg hpos]
    exact h.mono.snoc hy

/-- The Ehrenfeucht–Fraïssé system of `(ℕ, ≤)`. -/
def backForth : BackForth Language.order ℕ ℕ where
  E k _ xs ys := Gap k (lift xs) (lift ys)
  eq_iff _ _ xs ys h t₁ t₂ := by
    obtain ⟨i, rfl⟩ := term_eq_var t₁
    obtain ⟨j, rfl⟩ := term_eq_var t₂
    have := cap_eq_zero_iff (h i.succ j.succ)
    change xs i = xs j ↔ ys i = ys j
    simp only [lift_succ, sub_eq_zero, Nat.cast_inj] at this
    rw [eq_comm, this, eq_comm]
  rel_iff _ _ xs ys h l R ts := by
    cases R
    obtain ⟨i, hi⟩ := term_eq_var (ts 0)
    obtain ⟨j, hj⟩ := term_eq_var (ts 1)
    change tval xs (ts 0) ≤ tval xs (ts 1) ↔ tval ys (ts 0) ≤ tval ys (ts 1)
    rw [hi, hj]
    change xs i ≤ xs j ↔ ys i ≤ ys j
    have := cap_nonneg_iff (h i.succ j.succ)
    simpa only [lift_succ, sub_nonneg, Nat.cast_le] using this
  forth _ _ xs ys h x := by
    obtain ⟨y, -, hy⟩ := forth h x
    exact ⟨y, hy⟩
  back _ _ xs ys h y := by
    obtain ⟨x, -, hx⟩ := forth h.symm y
    exact ⟨x, hx.symm⟩

/-- The candidates: the values up to `2 ^ k`, and the values within `2 ^ k` of the earlier
values. -/
def cand (k n : ℕ) (xs : Fin n → ℕ) : List ℕ :=
  List.range (2 ^ k + 1) ++
    (List.ofFn xs).flatMap fun a => (List.range (2 * 2 ^ k + 1)).map fun d => a + d - 2 ^ k

theorem exists_cand (k n : ℕ) (xs : Fin n → ℕ) (x : ℕ) :
    ∃ y ∈ cand k n xs, backForth.E k (n + 1) (Fin.snoc xs x) (Fin.snoc xs y) := by
  obtain ⟨y, hy0, hy⟩ := forth (Gap.refl (k + 1) (lift xs)) x
  refine ⟨y, ?_, hy⟩
  rcases hy0 with hy0 | ⟨i, hi⟩
  · exact List.mem_append_left _ (List.mem_range.2 (by omega))
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨xs i, by simp, ?_⟩)
  have e : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  rw [← e] at hi
  generalize 2 ^ k = K at hi ⊢
  exact List.mem_map.2 ⟨y + K - xs i, List.mem_range.2 (by omega), by omega⟩

/-- Deciding `≤`. -/
def rel {l : ℕ} (R : Language.order.Relations l) (xs : Fin l → ℕ) : Bool :=
  match l, R with
  | _, .le => decide (xs 0 ≤ xs 1)

theorem rel_iff {l : ℕ} (R : Language.order.Relations l) (xs : Fin l → ℕ) :
    rel R xs = true ↔ RelMap R xs := by
  cases R
  simp [rel, Structure.RelMap]

/-- The decision procedure for `Th(ℕ, ≤)`. -/
def dp : DecisionProcedure Language.order ℕ :=
  DecisionProcedure.ofBackForth rel cand rel_iff backForth exists_cand

theorem dp_isComplete : dp.IsComplete :=
  DecisionProcedure.ofBackForth_isComplete _ _ _ _ _

end Nat

end FODecide.DiscreteOrder
