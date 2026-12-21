/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Theories.Arithmetic

/-!
# Hilbert's tenth problem

The existential theory of `(ℤ, 0, 1, +, ×)` is undecidable (Matiyasevich, Robinson, Davis,
Putnam). Mathlib proves that exponentiation is Diophantine (`Dioph.pow_dioph`); here we add:

* binomial coefficients and factorials are Diophantine;
* **Davis's bounded universal quantifier theorem**: Diophantine sets are closed under `∀ y < n`;
* hence the graph of every primitive recursive function is Diophantine, and so is the halting
  problem;
* hence a decision procedure for existential sentences of `ℤ` would decide the halting problem.
-/

@[expose] public section

namespace FODecide.H10

open Finset

/-! ### Number theory -/

section NumberTheory

/-- Base-`U` digits of a number with digits `d`. -/
theorem digit_eq (U : ℕ) (hU : 0 < U) :
    ∀ (k N : ℕ) (d : ℕ → ℕ), (∀ i, d i < U) →
      (∑ i ∈ range N, d i * U ^ i) / U ^ k % U = if k < N then d k else 0 := by
  intro k
  induction k with
  | zero =>
    intro N d hd
    cases N with
    | zero => simp
    | succ N =>
      rw [sum_range_succ']
      simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one, Nat.div_one]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd 0)]
      simp
  | succ k ih =>
    intro N d hd
    cases N with
    | zero => simp
    | succ N =>
      rw [sum_range_succ']
      have : ∑ i ∈ range N, d (i + 1) * U ^ (i + 1) = U * ∑ i ∈ range N, d (i + 1) * U ^ i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [this, pow_zero, mul_one, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_left _ _ hU, Nat.div_eq_of_lt (hd 0), Nat.zero_add,
        ih N (fun i => d (i + 1)) fun i => hd _]
      simp

/-- Binomial coefficients as base-`U` digits of `(U + 1) ^ n`. -/
theorem choose_eq_digit (n k : ℕ) :
    n.choose k = (2 ^ n + 1 + 1) ^ n / (2 ^ n + 1) ^ k % (2 ^ n + 1) := by
  have h := add_pow (2 ^ n + 1) 1 n
  simp only [one_pow, mul_one, Nat.cast_id] at h
  rw [h, show ∑ m ∈ range (n + 1), (2 ^ n + 1) ^ m * (n.choose m : ℕ) =
    ∑ m ∈ range (n + 1), n.choose m * (2 ^ n + 1) ^ m from sum_congr rfl fun _ _ => by ring,
    digit_eq _ (by positivity) k (n + 1) _ fun i => Nat.lt_succ_of_le (Nat.choose_le_two_pow n i)]
  split_ifs with hk
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

theorem pow_mul_le_descFactorial (r : ℕ) :
    ∀ n, r ^ n * r ≤ r.descFactorial n * r + n * n * r ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : r.descFactorial n * r ≤ r.descFactorial (n + 1) + n * r.descFactorial n := by
      rw [Nat.descFactorial_succ]
      have : r ≤ (r - n) + n := by omega
      calc r.descFactorial n * r ≤ r.descFactorial n * ((r - n) + n) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have h2 : n * r.descFactorial n ≤ n * r ^ n :=
      Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow r n)
    calc r ^ (n + 1) * r = (r ^ n * r) * r := by ring
      _ ≤ (r.descFactorial n * r + n * n * r ^ n) * r := Nat.mul_le_mul_right _ ih
      _ = (r.descFactorial n * r) * r + n * n * r ^ (n + 1) := by ring
      _ ≤ (r.descFactorial (n + 1) + n * r ^ n) * r + n * n * r ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (h1.trans (Nat.add_le_add_left h2 _))) _
      _ ≤ r.descFactorial (n + 1) * r + (n + 1) * (n + 1) * r ^ (n + 1) := by
          rw [pow_succ]; nlinarith [Nat.zero_le (r ^ n * r)]

/-- The factorial from binomial coefficients. -/
theorem factorial_eq_div (n r : ℕ) (hr : (n.factorial + 1) * (n * n) < r) :
    n.factorial = r ^ n / r.choose n := by
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
  have hD := Nat.descFactorial_eq_factorial_mul_choose r n
  have hL := pow_mul_le_descFactorial r n
  have hle := Nat.descFactorial_le_pow r n
  have hf := Nat.factorial_pos n
  have hp : 0 < r ^ n := by positivity
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · exact hD ▸ hle
  · have h1 : (n.factorial + 1) * (r ^ n * r) ≤ (n.factorial + 1) * (r.descFactorial n * r) +
        (n.factorial + 1) * (n * n) * r ^ n := by nlinarith
    have h2 : (n.factorial + 1) * (n * n) * r ^ n < r * r ^ n := Nat.mul_lt_mul_of_pos_right hr hp
    have h3 : n.factorial * r * r ^ n < n.factorial * r * ((n.factorial + 1) * r.choose n) := by
      rw [hD] at h1
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h3

theorem factorial_bound (n : ℕ) : (n.factorial + 1) * (n * n) < (n + 1) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n.factorial + 1 ≤ (n + 1) ^ n := by
    have := Nat.factorial_le_pow n
    have : n ^ n < (n + 1) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self n) hn.ne'
    omega
  have h2 : n * n < (n + 1) ^ 2 := by nlinarith
  calc (n.factorial + 1) * (n * n) < (n + 1) ^ n * (n + 1) ^ 2 :=
        Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)
    _ = (n + 1) ^ (n + 2) := by ring

theorem factorial_eq (n : ℕ) :
    n.factorial = ((n + 1) ^ (n + 2)) ^ n / ((n + 1) ^ (n + 2)).choose n :=
  factorial_eq_div n _ (factorial_bound n)

/-- The product `∏ k < n, (1 + (k + 1) t)`. -/
def PP (n t : ℕ) : ℕ := ∏ k ∈ range n, (1 + (k + 1) * t)

theorem PP_le (n t : ℕ) : PP n t ≤ (1 + n * t) ^ n := by
  have := prod_le_pow_card (range n) (fun k => 1 + (k + 1) * t) (1 + n * t) fun k hk => by
    have := mem_range.1 hk
    have : (k + 1) * t ≤ n * t := Nat.mul_le_mul_right _ this
    omega
  rwa [card_range] at this

theorem PP_modEq (n t w N : ℕ) (hw : w * t ≡ 1 [MOD N]) :
    PP n t ≡ t ^ n * (n.factorial * (w + n).choose n) [MOD N] := by
  have h : PP n t ≡ ∏ k ∈ range n, (w * t + (k + 1) * t) [MOD N] :=
    Nat.ModEq.prod fun k _ => Nat.ModEq.add_right _ hw.symm
  have e : ∏ k ∈ range n, (w * t + (k + 1) * t) = t ^ n * (n.factorial * (w + n).choose n) := by
    calc ∏ k ∈ range n, (w * t + (k + 1) * t) = ∏ k ∈ range n, (t * (w + 1 + k)) :=
          prod_congr rfl fun _ _ => by ring
      _ = t ^ n * ∏ k ∈ range n, (w + 1 + k) := by rw [prod_mul_distrib, prod_const, card_range]
      _ = _ := by rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
  exact e ▸ h

/-- The product `PP n t` is the residue of a binomial coefficient. -/
theorem PP_iff (n t z : ℕ) (ht : 1 ≤ t) :
    z = PP n t ↔ z < t * (1 + n * t) ^ n + 1 ∧
      z ≡ t ^ n * (n.factorial * ((t * (1 + n * t) ^ n + 1 - (1 + n * t) ^ n) + n).choose n)
        [MOD t * (1 + n * t) ^ n + 1] := by
  set B := (1 + n * t) ^ n
  set N := t * B + 1
  have hw : (N - B) * t ≡ 1 [MOD N] := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have : (N - B) * (s + 1) = s * N + 1 := by
      simp only [N]
      rw [show (s + 1) * B + 1 - B = s * B + 1 by rw [Nat.add_mul, one_mul]; omega]
      ring
    rw [this]
    show (s * N + 1) % N = 1 % N
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  have hlt : PP n t < N := by
    have := PP_le n t
    have : B ≤ t * B := Nat.le_mul_of_pos_left _ ht
    omega
  constructor
  · rintro rfl
    exact ⟨hlt, PP_modEq n t _ N hw⟩
  · rintro ⟨hz, hm⟩
    exact Nat.ModEq.eq_of_lt_of_lt (hm.trans (PP_modEq n t _ N hw).symm) hz hlt

/-- A function respecting congruences, as polynomials do. -/
def Cong {m : ℕ} (F : ℕ → (Fin m → ℕ) → ℤ) : Prop :=
  ∀ (q k k' : ℕ) (x x' : Fin m → ℕ), k ≡ k' [MOD q] → (∀ i, x i ≡ x' i [MOD q]) →
    F k x ≡ F k' x' [ZMOD q]

theorem coprime_moduli (t n : ℕ) (ht : ∀ d, 0 < d → d ≤ n → d ∣ t) {k j : ℕ} (hk : k < n)
    (hj : j < n) (hkj : k ≠ j) : Nat.Coprime (1 + (k + 1) * t) (1 + (j + 1) * t) := by
  wlog h : k < j generalizing k j
  · exact (this hj hk hkj.symm (by omega)).symm
  set g := Nat.gcd (1 + (k + 1) * t) (1 + (j + 1) * t)
  have h1 : (g : ℤ) ∣ ((j - k : ℕ) : ℤ) := by
    have a := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (1 + (k + 1) * t) (1 + (j + 1) * t))
    have b := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (1 + (k + 1) * t) (1 + (j + 1) * t))
    have := dvd_sub (dvd_mul_of_dvd_right a ((j : ℤ) + 1)) (dvd_mul_of_dvd_right b ((k : ℤ) + 1))
    convert this using 1
    push_cast [Nat.cast_sub h.le]
    ring
  have h2 : g ∣ t := (Int.natCast_dvd_natCast.1 h1).trans (ht _ (by omega) (by omega))
  have h3 : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 (k + 1))).1 (by
    rw [Nat.add_comm]; exact Nat.gcd_dvd_left (1 + (k + 1) * t) (1 + (j + 1) * t))
  exact Nat.eq_one_of_dvd_one h3

theorem PP_dvd (t n : ℕ) (ht : ∀ d, 0 < d → d ≤ n → d ∣ t) (z : ℤ)
    (h : ∀ k < n, ((1 + (k + 1) * t : ℕ) : ℤ) ∣ z) : (PP n t : ℤ) ∣ z := by
  rw [PP, Nat.cast_prod]
  refine prod_dvd_of_coprime (fun k hk j hj hkj => ?_) fun k hk => h k (mem_range.1 hk)
  exact Nat.isCoprime_iff_coprime.2 (coprime_moduli t n ht (mem_range.1 hk) (mem_range.1 hj) hkj)

/-- **Davis's lemma**: a bounded universal quantifier in front of a bounded existential one is
equivalent to an existential condition (Chinese remainder theorem). -/
theorem davis {m : ℕ} (F : ℕ → (Fin m → ℕ) → ℤ) (hF : Cong F) (n u Q : ℕ) (hn : n ≤ Q)
    (hu : u < Q) (hQ : ∀ k < n, ∀ x : Fin m → ℕ, (∀ i, x i ≤ u) → |F k x| < Q) :
    (∀ k < n, ∃ x : Fin m → ℕ, (∀ i, x i ≤ u) ∧ F k x = 0) ↔
      ∃ (c : ℕ) (a : Fin m → ℕ), PP n Q.factorial ∣ 1 + (c + 1) * Q.factorial ∧
        (∀ i, PP n Q.factorial ∣ (a i).descFactorial (u + 1)) ∧
        (PP n Q.factorial : ℤ) ∣ F c a := by
  set t := Q.factorial
  have ht : ∀ d, 0 < d → d ≤ n → d ∣ t := fun d hd hdn => Nat.dvd_factorial hd (hdn.trans hn)
  have ht1 : 1 ≤ t := Nat.factorial_pos Q
  set M : ℕ → ℕ := fun k => 1 + (k + 1) * t
  have hM0 : ∀ k ∈ range n, M k ≠ 0 := fun k _ => by simp [M]
  have hpw : (↑(range n) : Set ℕ).Pairwise (Function.onFun Nat.Coprime M) :=
    fun k hk j hj hkj => coprime_moduli t n ht (mem_range.1 hk) (mem_range.1 hj) hkj
  constructor
  · intro h
    choose! xs hxs using h
    let c := Nat.chineseRemainderOfFinset (fun k => k) M (range n) hM0 hpw
    let a : Fin m → ℕ := fun i =>
      Nat.chineseRemainderOfFinset (fun k => xs k i) M (range n) hM0 hpw
    have hc : ∀ k < n, (c : ℕ) ≡ k [MOD M k] := fun k hk => c.2 k (mem_range.2 hk)
    have ha : ∀ i, ∀ k < n, a i ≡ xs k i [MOD M k] := fun i k hk =>
      (Nat.chineseRemainderOfFinset (fun k => xs k i) M (range n) hM0 hpw).2 k (mem_range.2 hk)
    refine ⟨c, a, ?_, fun i => ?_, ?_⟩
    · refine Int.natCast_dvd_natCast.1 (PP_dvd t n ht _ fun k hk => Int.natCast_dvd_natCast.2 ?_)
      have : 1 + ((c : ℕ) + 1) * t ≡ M k [MOD M k] :=
        Nat.ModEq.add_left 1 (Nat.ModEq.mul_right t (Nat.ModEq.add_right 1 (hc k hk)))
      exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))
    · refine Int.natCast_dvd_natCast.1 (PP_dvd t n ht _ fun k hk => Int.natCast_dvd_natCast.2 ?_)
      by_cases hlt : a i < u + 1
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
        exact dvd_zero _
      · have hx := (hxs k hk).1 i
        rw [Nat.descFactorial_eq_prod_range]
        exact ((Nat.modEq_iff_dvd' (by omega)).1 (ha i k hk).symm).trans
          (dvd_prod_of_mem _ (mem_range.2 (by omega)))
    · refine PP_dvd t n ht _ fun k hk => ?_
      have := hF (M k) c k a (xs k) (hc k hk) fun i => ha i k hk
      rw [(hxs k hk).2] at this
      exact Int.modEq_zero_iff_dvd.1 this
  · rintro ⟨c, a, h1, h2, h3⟩ k hk
    have hMk : M k ≠ 1 := by simp only [M]; nlinarith
    set p := (M k).minFac
    have hp : p.Prime := Nat.minFac_prime hMk
    have hpM : p ∣ M k := Nat.minFac_dvd _
    have hpP : p ∣ PP n t := hpM.trans (dvd_prod_of_mem _ (mem_range.2 hk))
    have hpt : ¬p ∣ t := fun h => hp.one_lt.ne'
      (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h (k + 1))).1 (by
        rw [Nat.add_comm]; exact hpM)))
    have hQp : Q < p := by
      by_contra hle
      exact hpt (Nat.dvd_factorial hp.pos (not_lt.1 hle))
    have hc : c ≡ k [MOD p] := by
      have e1 : 1 + (c + 1) * t ≡ 1 + (k + 1) * t [MOD p] :=
        (Nat.modEq_zero_iff_dvd.2 (hpP.trans h1)).trans (Nat.modEq_zero_iff_dvd.2 hpM).symm
      have e2 := Nat.ModEq.cancel_right_of_coprime
        ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
        (Nat.ModEq.add_left_cancel' 1 e1)
      exact Nat.ModEq.add_right_cancel' 1 e2
    refine ⟨fun i => a i % p, fun i => ?_, ?_⟩
    · show a i % p ≤ u
      by_cases hai : a i ≤ u
      · exact (Nat.mod_le _ _).trans hai
      · have := hpP.trans (h2 i)
        rw [Nat.descFactorial_eq_prod_range] at this
        obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 this
        have hj := mem_range.1 hj
        have e : a i ≡ j [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).2 hpj).symm
        rw [e, Nat.mod_eq_of_lt (by omega)]
        omega
    · have e := hF p k c (fun i => a i % p) a hc.symm fun i => Nat.mod_modEq _ _
      have hd : (p : ℤ) ∣ F c a := (Int.natCast_dvd_natCast.2 hpP).trans h3
      have hd' : (p : ℤ) ∣ F k fun i => a i % p :=
        by simpa using dvd_sub hd e.dvd
      refine Int.eq_zero_of_abs_lt_dvd hd' ?_
      have := hQ k hk (fun i => a i % p) fun i => by
        show a i % p ≤ u
        by_cases hai : a i ≤ u
        · exact (Nat.mod_le _ _).trans hai
        · have := hpP.trans (h2 i)
          rw [Nat.descFactorial_eq_prod_range] at this
          obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 this
          have hj := mem_range.1 hj
          have e : a i ≡ j [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).2 hpj).symm
          rw [e, Nat.mod_eq_of_lt (by omega)]
          omega
      exact this.trans (by exact_mod_cast hQp)

end NumberTheory



/-! ### Polynomials -/

section Poly

variable {γ : Type}

theorem isPoly_support {f : (γ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ s : Finset γ, ∀ v w : γ → ℕ, (∀ x ∈ s, v x = w x) → f v = f w := by
  classical
  induction hf with
  | proj i => exact ⟨{i}, fun v w h => by simp [h i (mem_singleton_self i)]⟩
  | const n => exact ⟨∅, fun _ _ _ => rfl⟩
  | sub _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s ∪ t, fun v w h => by
      dsimp only
      rw [hs v w fun x hx => h x (mem_union_left _ hx),
        ht v w fun x hx => h x (mem_union_right _ hx)]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s ∪ t, fun v w h => by
      dsimp only
      rw [hs v w fun x hx => h x (mem_union_left _ hx),
        ht v w fun x hx => h x (mem_union_right _ hx)]⟩

theorem isPoly_bound {f : (γ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ C d : ℕ, ∀ (w : γ → ℕ) (M : ℕ), (∀ x, w x ≤ M) → |f w| ≤ C * ((M : ℤ) + 1) ^ d := by
  induction hf with
  | proj i => exact ⟨1, 1, fun w M h => by
      rw [abs_of_nonneg (by positivity)]
      have := h i
      push_cast
      linarith [(Nat.cast_le (α := ℤ)).2 this]⟩
  | const n => exact ⟨n.natAbs, 0, fun _ _ _ => by simp⟩
  | sub _ _ ihf ihg =>
    obtain ⟨C₁, d₁, h₁⟩ := ihf
    obtain ⟨C₂, d₂, h₂⟩ := ihg
    refine ⟨C₁ + C₂, d₁ + d₂, fun w M h => ?_⟩
    have a := h₁ w M h
    have b := h₂ w M h
    have hM : (1 : ℤ) ≤ (M : ℤ) + 1 := by linarith [(M.cast_nonneg : (0 : ℤ) ≤ M)]
    have e1 : ((M : ℤ) + 1) ^ d₁ ≤ ((M : ℤ) + 1) ^ (d₁ + d₂) := pow_le_pow_right₀ hM (by omega)
    have e2 : ((M : ℤ) + 1) ^ d₂ ≤ ((M : ℤ) + 1) ^ (d₁ + d₂) := pow_le_pow_right₀ hM (by omega)
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ C₁ * ((M : ℤ) + 1) ^ (d₁ + d₂) + C₂ * ((M : ℤ) + 1) ^ (d₁ + d₂) := by
          gcongr
          · exact a.trans (by gcongr)
          · exact b.trans (by gcongr)
      _ = _ := by push_cast; ring
  | mul _ _ ihf ihg =>
    obtain ⟨C₁, d₁, h₁⟩ := ihf
    obtain ⟨C₂, d₂, h₂⟩ := ihg
    refine ⟨C₁ * C₂, d₁ + d₂, fun w M h => ?_⟩
    rw [abs_mul]
    calc _ ≤ (C₁ * ((M : ℤ) + 1) ^ d₁) * (C₂ * ((M : ℤ) + 1) ^ d₂) :=
          mul_le_mul (h₁ w M h) (h₂ w M h) (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

theorem isPoly_cong {f : (γ → ℕ) → ℤ} (hf : IsPoly f) (q : ℕ) (v w : γ → ℕ)
    (h : ∀ x, v x ≡ w x [MOD q]) : f v ≡ f w [ZMOD q] := by
  induction hf with
  | proj i => exact Int.natCast_modEq_iff.2 (h i)
  | const n => rfl
  | sub _ _ ihf ihg => exact ihf.sub ihg
  | mul _ _ ihf ihg => exact ihf.mul ihg

open Classical in
/-- A Diophantine set needs only finitely many dummy variables. -/
theorem dioph_fin {S : Set (γ → ℕ)} (hS : Dioph S) :
    ∃ (m : ℕ) (p : Poly (γ ⊕ Fin m)), ∀ v, v ∈ S ↔ ∃ x, p (Sum.elim v x) = 0 := by
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨s, hs⟩ := isPoly_support p.2
  let B := {b : β // Sum.inr b ∈ s}
  have : Finite B := Finite.of_injective (fun b : B => (⟨_, b.2⟩ : s)) fun b c h =>
    Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))
  let m := Nat.card B
  let e : B ≃ Fin m := Finite.equivFin B
  let g : β → Fin (m + 1) := fun b =>
    if h : Sum.inr b ∈ s then (e ⟨b, h⟩).castSucc else Fin.last m
  refine ⟨m + 1, p.map (Sum.elim Sum.inl (Sum.inr ∘ g)), fun v => (hp v).trans ?_⟩
  have hmap : ∀ x : Fin (m + 1) → ℕ,
      (Sum.elim v x) ∘ (Sum.elim Sum.inl (Sum.inr ∘ g)) = Sum.elim v (x ∘ g) := fun x => by
    funext y
    rcases y with y | y <;> rfl
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun j => if h : (j : ℕ) < m then t (e.symm ⟨j, h⟩).1 else 0, ?_⟩
    rw [Poly.map_apply, hmap, ← ht]
    refine hs _ _ fun y hy => ?_
    rcases y with y | b
    · rfl
    · simp [g, hy]
  · rintro ⟨x, hx⟩
    rw [Poly.map_apply, hmap] at hx
    exact ⟨_, hx⟩

end Poly

/-! ### Diophantine functions -/

section DiophFns

open Dioph

variable {α : Type} {f g : (α → ℕ) → ℕ}

theorem choose_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have h2 : DiophFn fun v => 2 ^ f v + 1 := add_dioph (pow_dioph (const_dioph 2) df) (const_dioph 1)
  have := mod_dioph (div_dioph (pow_dioph (add_dioph h2 (const_dioph 1)) df) (pow_dioph h2 dg)) h2
  have e : (fun v => (f v).choose (g v)) =
      fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) :=
    funext fun v => choose_eq_digit _ _
  rw [e]
  exact this

theorem factorial_dioph (df : DiophFn f) : DiophFn fun v => (f v).factorial := by
  have hr : DiophFn fun v => (f v + 1) ^ (f v + 2) :=
    pow_dioph (add_dioph df (const_dioph 1)) (add_dioph df (const_dioph 2))
  have := div_dioph (pow_dioph hr df) (choose_dioph hr df)
  have e : (fun v => (f v).factorial) =
      fun v => ((f v + 1) ^ (f v + 2)) ^ f v / ((f v + 1) ^ (f v + 2)).choose (f v) :=
    funext fun v => factorial_eq _
  rw [e]
  exact this

theorem descFactorial_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).descFactorial (g v) := by
  have := mul_dioph (factorial_dioph dg) (choose_dioph df dg)
  have e : (fun v => (f v).descFactorial (g v)) = fun v => (g v).factorial * (f v).choose (g v) :=
    funext fun v => Nat.descFactorial_eq_factorial_mul_choose _ _
  rw [e]
  exact this

theorem PP_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => PP (f v) (g v).factorial := by
  have hn : DiophFn fun w : Option α → ℕ => f (w ∘ some) := reindex_diophFn some df
  have ht : DiophFn fun w : Option α → ℕ => (g (w ∘ some)).factorial :=
    factorial_dioph (reindex_diophFn some dg)
  have hz : DiophFn fun w : Option α → ℕ => w none := proj_dioph none
  have hB : DiophFn fun w : Option α → ℕ =>
      (1 + f (w ∘ some) * (g (w ∘ some)).factorial) ^ f (w ∘ some) :=
    pow_dioph (add_dioph (const_dioph 1) (mul_dioph hn ht)) hn
  have hN : DiophFn fun w : Option α → ℕ =>
      (g (w ∘ some)).factorial * (1 + f (w ∘ some) * (g (w ∘ some)).factorial) ^ f (w ∘ some) +
        1 := add_dioph (mul_dioph ht hB) (const_dioph 1)
  have hR := mul_dioph (pow_dioph ht hn) (mul_dioph (factorial_dioph hn)
    (choose_dioph (add_dioph (sub_dioph hN hB) hn) hn))
  refine Dioph.ext (Dioph.inter (lt_dioph hz hN) (eq_dioph (mod_dioph hz hN) (mod_dioph hR hN)))
    fun w => ?_
  have := PP_iff (f (w ∘ some)) (g (w ∘ some)).factorial (w none) (Nat.factorial_pos _)
  exact (this.trans Iff.rfl).symm.trans eq_comm

end DiophFns

/-! ### Closure properties -/

section Closure

open Dioph

/-- Diophantine sets, as a family indexed by the type of variables. -/
def DD : ∀ α : Type, Set (α → ℕ) → Prop := fun _ S => Dioph S

theorem posDef_dioph : Arith.PosDef DD where
  eq i j := Dioph.of_no_dummies _ (Poly.proj i - Poly.proj j) fun v => by
    simp [sub_eq_zero]
  zero i := Dioph.of_no_dummies _ (Poly.proj i) fun v => by simp
  one i := Dioph.of_no_dummies _ (Poly.proj i - 1) fun v => by
    simp [sub_eq_zero]
  add i j k := Dioph.of_no_dummies _ (Poly.proj i + Poly.proj j - Poly.proj k) fun v => by
    simp [sub_eq_zero]
    exact_mod_cast Iff.rfl
  mul i j k := Dioph.of_no_dummies _ (Poly.proj i * Poly.proj j - Poly.proj k) fun v => by
    simp [sub_eq_zero]
    exact_mod_cast Iff.rfl
  iInter {α ι} _ _ {S} h := by
    classical
    have := Fintype.ofFinite ι
    refine Dioph.ext (Dioph.DiophList.forall ((univ.toList).map S) ?_) fun v => ?_
    · rw [List.forall_iff_forall_mem]
      intro T hT
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hT
      exact h j
    · simp [List.forall_iff_forall_mem]
  union hS hT := Dioph.union hS hT
  preimage f _ hS := Dioph.reindex_dioph _ f hS
  proj hS := Dioph.ex_dioph hS

/-- **Davis's bounded universal quantifier theorem.** -/
theorem ball_dioph {α : Type} [Finite α] {S : Set (α ⊕ Unit → ℕ)} (i : α) (hS : Dioph S) :
    Dioph {v | ∀ y < v i, Sum.elim v (fun _ => y) ∈ S} := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨m, p, hp⟩ := dioph_fin hS
  obtain ⟨C, d, hCd⟩ := isPoly_bound p.2
  let β := (Unit ⊕ Unit) ⊕ Fin m
  let Mi : α ⊕ β := Sum.inr (Sum.inl (Sum.inl ()))
  let ci : α ⊕ β := Sum.inr (Sum.inl (Sum.inr ()))
  let ai : Fin m → α ⊕ β := fun j => Sum.inr (Sum.inr j)
  let σ : (α ⊕ Unit) ⊕ Fin m → α ⊕ β := Sum.elim (Sum.elim Sum.inl fun _ => ci) ai
  let Qf : ℕ → ℕ := fun M => C * (M + 1) ^ d + M + 1
  let T : Set (α ⊕ β → ℕ) := {w | (∀ b, w (Sum.inl b) ≤ w Mi) ∧
    (PP (w (Sum.inl i)) (Qf (w Mi)).factorial ∣ 1 + (w ci + 1) * (Qf (w Mi)).factorial ∧
    ((∀ j, PP (w (Sum.inl i)) (Qf (w Mi)).factorial ∣ (w (ai j)).descFactorial (w Mi + 1)) ∧
    PP (w (Sum.inl i)) (Qf (w Mi)).factorial ∣ (p (w ∘ σ)).natAbs))}
  have hM : DiophFn fun w : α ⊕ β → ℕ => w Mi := proj_dioph Mi
  have hQ : DiophFn fun w : α ⊕ β → ℕ => Qf (w Mi) :=
    add_dioph (add_dioph (mul_dioph (const_dioph C)
      (pow_dioph (add_dioph hM (const_dioph 1)) (const_dioph d))) hM) (const_dioph 1)
  have hP := PP_dioph (proj_dioph (Sum.inl i)) hQ
  have hT : Dioph T := by
    have h1 : Dioph {w : α ⊕ β → ℕ | ∀ b, w (Sum.inl b) ≤ w Mi} :=
      Dioph.ext (posDef_dioph.iInter fun b => le_dioph (proj_dioph (Sum.inl b)) hM) fun w => by
        simp
    have h2 := dvd_dioph hP (add_dioph (const_dioph 1)
      (mul_dioph (add_dioph (proj_dioph ci) (const_dioph 1)) (factorial_dioph hQ)))
    have h3 : Dioph {w : α ⊕ β → ℕ | ∀ j,
        PP (w (Sum.inl i)) (Qf (w Mi)).factorial ∣ (w (ai j)).descFactorial (w Mi + 1)} :=
      Dioph.ext (posDef_dioph.iInter fun j => dvd_dioph hP
        (descFactorial_dioph (proj_dioph (ai j)) (add_dioph hM (const_dioph 1)))) fun w => by
        simp
    have h4 := dvd_dioph hP (abs_poly_dioph (p.map σ))
    exact Dioph.ext (h1.inter (h2.inter (h3.inter h4))) fun w => Iff.rfl
  refine Dioph.ext (Dioph.ex_dioph hT) fun v => ?_
  let F : ℕ → (Fin m → ℕ) → ℤ := fun k x => p (Sum.elim (Sum.elim v fun _ => k) x)
  have hF : Cong F := fun q k k' x x' hk hx => isPoly_cong p.2 q _ _ fun z => by
    rcases z with (b | _) | j
    · exact Nat.ModEq.refl _
    · exact hk
    · exact hx j
  have hS' : ∀ k, Sum.elim v (fun _ => k) ∈ S ↔ ∃ x, F k x = 0 := fun k => hp _
  have hbd : ∀ M, (∀ b, v b ≤ M) → ∀ k < v i, ∀ x : Fin m → ℕ, (∀ j, x j ≤ M) →
      |F k x| < Qf M := by
    intro M hv k hk x hx
    have := hCd (Sum.elim (Sum.elim v fun _ => k) x) M (by
      rintro ((b | _) | j)
      · exact hv b
      · exact (hk.trans_le (hv i)).le
      · exact hx j)
    calc |F k x| ≤ C * ((M : ℤ) + 1) ^ d := this
      _ < Qf M := by
        simp only [Qf]
        push_cast
        linarith [(M.cast_nonneg : (0 : ℤ) ≤ M)]
  have hQM : ∀ M, (∀ b, v b ≤ M) → v i ≤ Qf M ∧ M < Qf M := fun M hv => by
    have := hv i
    simp only [Qf]
    omega
  constructor
  · rintro ⟨e, hv, h1, h2, h3⟩ y hy
    let M := e (Sum.inl (Sum.inl ()))
    let c := e (Sum.inl (Sum.inr ()))
    let a : Fin m → ℕ := fun j => e (Sum.inr j)
    have hσ : Sum.elim v e ∘ σ = Sum.elim (Sum.elim v fun _ => c) a := by
      funext z
      rcases z with (b | _) | j <;> rfl
    rw [hσ] at h3
    obtain ⟨x, -, hx⟩ := (davis F hF (v i) M (Qf M) (hQM M hv).1 (hQM M hv).2
      (hbd M hv)).2 ⟨c, a, h1, h2, Int.natCast_dvd.2 h3⟩ y hy
    exact (hS' y).2 ⟨x, hx⟩
  · intro h
    choose! xs hxs using fun y hy => (hS' y).1 (h y hy)
    let M := univ.sup v + (range (v i)).sup fun y => univ.sup (xs y)
    have hv : ∀ b, v b ≤ M := fun b => (le_sup (mem_univ b)).trans (Nat.le_add_right _ _)
    have hx : ∀ y < v i, ∀ j, xs y j ≤ M := fun y hy j =>
      ((le_sup (f := xs y) (mem_univ j)).trans
        (le_sup (f := fun y => univ.sup (xs y)) (mem_range.2 hy))).trans (Nat.le_add_left _ _)
    obtain ⟨c, a, h1, h2, h3⟩ := (davis F hF (v i) M (Qf M) (hQM M hv).1 (hQM M hv).2
      (hbd M hv)).1 fun y hy => ⟨xs y, hx y hy, hxs y hy⟩
    refine ⟨Sum.elim (Sum.elim (fun _ => M) fun _ => c) a, hv, h1, h2, ?_⟩
    have hσ : Sum.elim v (Sum.elim (Sum.elim (fun _ => M) fun _ => c) a) ∘ σ =
        Sum.elim (Sum.elim v fun _ => c) a := by
      funext z
      rcases z with (b | _) | j <;> rfl
    show _ ∣ (p (_ ∘ σ)).natAbs
    rw [hσ]
    exact Int.natCast_dvd.1 h3

end Closure

/-! ### Primitive recursive functions -/

/-- `PosDef` together with bounded universal quantification. -/
structure ExDef (D : ∀ α : Type, Set (α → ℕ) → Prop) : Prop extends Arith.PosDef D where
  ball {α : Type} [Finite α] {S : Set (α ⊕ Unit → ℕ)} (i : α) :
    D (α ⊕ Unit) S → D α {v | ∀ y < v i, Sum.elim v (fun _ => y) ∈ S}

theorem exDef_dioph : ExDef DD := { posDef_dioph with ball := fun i hS => ball_dioph i hS }

namespace ExDef

open Arith Arith.PosDef Function

variable {D : ∀ α : Type, Set (α → ℕ) → Prop} (hD : ExDef D)
include hD

/-- Universal quantification bounded by a definable function. -/
theorem ball_fn {α : Type} [Finite α] {f : (α → ℕ) → ℕ} (hf : DFn D f)
    {S : Set (α ⊕ Unit → ℕ)} (h : D (α ⊕ Unit) S) {P : (α → ℕ) → ℕ → Prop}
    (e : ∀ v y, Sum.elim v (fun _ => y) ∈ S ↔ P v y) : D α {v | ∀ y < f v, P v y} := by
  let ι : α ⊕ Unit → (α ⊕ Unit) ⊕ Unit :=
    Sum.elim (fun a => Sum.inl (Sum.inl a)) fun _ => Sum.inr ()
  have h2 := hD.ball (Sum.inr ()) (hD.preimage ι h)
  have h3 := hD.inter hf h2
  refine dcongr (hD.ex h3 (P := fun v b => f v = b ∧ ∀ y < b, P v y) fun v b => ?_) fun v => ?_
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr Iff.rfl (forall₂_congr fun y _ => ?_)
    rw [← e]
    have : (Sum.elim (Sum.elim v fun _ => b) fun _ => y) ∘ ι = Sum.elim v fun _ => y := by
      funext z
      rcases z with z | z <;> rfl
    simp only [this]
  · exact ⟨fun ⟨b, hb, h⟩ => hb ▸ h, fun h => ⟨_, rfl, h⟩⟩

/-- The graph of a primitive recursive function is definable. -/
theorem dfn_of_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) : DFn D fun v : Unit → ℕ => f (v ()) := by
  induction hf with
  | zero => exact hD.dfn_zero
  | succ => exact hD.dfn_add (hD.dfn_var ()) hD.dfn_one
  | left => exact hD.dfn_unpair₁ (hD.dfn_var ())
  | right => exact hD.dfn_unpair₂ (hD.dfn_var ())
  | pair _ _ hf hg => exact hD.dfn_pair hf hg
  | comp _ _ hf hg => exact hD.dfn_comp₁ hf hg
  | @prec f g _ _ hf hg =>
    let β := (Unit ⊕ Unit) ⊕ Unit
    let a : (β → ℕ) → ℕ := fun w => w (Sum.inl (Sum.inl ()))
    let b : (β → ℕ) → ℕ := fun w => w (Sum.inl (Sum.inr ()))
    let s : (β → ℕ) → ℕ := fun w => w (Sum.inr ())
    have ha : DFn D a := hD.dfn_var _
    have hb : DFn D b := hD.dfn_var _
    have hs : DFn D s := hD.dfn_var _
    have hz := hD.dfn_unpair₁ ha
    have hn := hD.dfn_unpair₂ ha
    have h1 := hD.eqn (hD.dfn_beta hs hD.dfn_zero) (hD.dfn_comp₁ hf hz)
    have h3 := hD.eqn (hD.dfn_beta hs hn) hb
    let ι : β → β ⊕ Unit := Sum.inl
    let y : (β ⊕ Unit → ℕ) → ℕ := fun w => w (Sum.inr ())
    have hy : DFn D y := hD.dfn_var _
    have hs' := hD.dfn_pre hs ι
    have hstep := hD.eqn (hD.dfn_beta hs' (hD.dfn_add hy hD.dfn_one))
      (hD.dfn_comp₁ hg (hD.dfn_pair (hD.dfn_pre hz ι) (hD.dfn_pair hy (hD.dfn_beta hs' hy))))
    have h2 := hD.ball_fn hn hstep (P := fun w t => Nat.beta (s w) (t + 1) =
        g (Nat.pair (a w).unpair.1 (Nat.pair t (Nat.beta (s w) t)))) fun _ _ => Iff.rfl
    have hall := hD.ex (hD.and (hD.and h1 h2) h3)
      (P := fun w t => (Nat.beta t 0 = f (w (Sum.inl ())).unpair.1 ∧
        (∀ y, y < (w (Sum.inl ())).unpair.2 → Nat.beta t (y + 1) =
          g (Nat.pair (w (Sum.inl ())).unpair.1 (Nat.pair y (Nat.beta t y))))) ∧
        Nat.beta t (w (Sum.inl ())).unpair.2 = w (Sum.inr ())) fun _ _ => Iff.rfl
    refine dcongr hall fun w => ?_
    simp only [Set.mem_ofPred_eq, comp_apply, Nat.unpaired]
    rw [rec_eq_iff]
    simp only [and_assoc]

end ExDef

/-! ### Existential sentences of the ring of integers -/

section Reduction

open FirstOrder FirstOrder.Language Structure

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

set_option linter.concreteInstances false

/-- The term `1 + ⋯ + 1`. -/
def natTerm {β : Type} : ℕ → Language.ring.Term β
  | 0 => 0
  | k + 1 => natTerm k + 1

theorem realize_natTerm {β : Type} (v : β → ℤ) (k : ℕ) : (natTerm k).realize v = (k : ℤ) := by
  induction k with
  | zero => simp [natTerm]
  | succ k ih => simp [natTerm, ih]

/-- A term for an integer. -/
def intTerm {β : Type} (n : ℤ) : Language.ring.Term β :=
  if 0 ≤ n then natTerm n.toNat else -natTerm (-n).toNat

theorem realize_intTerm {β : Type} (v : β → ℤ) (n : ℤ) : (intTerm n).realize v = n := by
  unfold intTerm
  split_ifs with h
  · rw [realize_natTerm]
    omega
  · rw [FirstOrder.Ring.realize_neg, realize_natTerm]
    omega

/-- Every polynomial is given by a term. -/
theorem poly_term {γ : Type} {f : (γ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ t : Language.ring.Term γ, ∀ v : γ → ℕ, t.realize (fun x => (v x : ℤ)) = f v := by
  induction hf with
  | proj i => exact ⟨Term.var i, fun v => rfl⟩
  | const n => exact ⟨intTerm n, fun v => realize_intTerm _ _⟩
  | sub _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s + -t, fun v => by simp [hs, ht, sub_eq_add_neg]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s * t, fun v => by simp [hs, ht]⟩

theorem isExistential_exs {L : Language} {α : Type*} :
    ∀ {n} (φ : L.BoundedFormula α n), φ.IsExistential → φ.exs.IsExistential
  | 0, _, h => h
  | _ + 1, φ, h => isExistential_exs φ.ex h.ex

theorem listEncode_exs {L : Language} {α : Type*} : ∀ n, ∃ A B,
    ∀ φ : L.BoundedFormula α n, φ.exs.listEncode = A ++ φ.listEncode ++ B
  | 0 => ⟨[], [], fun φ => by simp [BoundedFormula.exs]⟩
  | n + 1 => by
    obtain ⟨A, B, h⟩ := listEncode_exs (L := L) (α := α) n
    refine ⟨A ++ [Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1), Sum.inr (Sum.inr 0)],
      [Sum.inr (Sum.inr (n + 3)), Sum.inr (Sum.inr (n + 2))] ++ B, fun φ => ?_⟩
    rw [BoundedFormula.exs, h]
    simp [BoundedFormula.listEncode]

/-- The sentence `∃ x y, x = k ∧ t(x, y₀₀² + ⋯ + y₀₃², …) = 0`, where the variables `y` stand for
integers whose sums of four squares are the natural number variables of `t`. -/
noncomputable def sq {m : ℕ} (j : Fin m) : Language.ring.Term (Unit ⊕ Fin m × Fin 4) :=
  let y : Fin 4 → Language.ring.Term (Unit ⊕ Fin m × Fin 4) := fun l => Term.var (Sum.inr (j, l))
  (y 0 * y 0 + y 1 * y 1) + (y 2 * y 2 + y 3 * y 3)

theorem realize_sq {m : ℕ} (u : Unit ⊕ Fin m × Fin 4 → ℤ) (j : Fin m) :
    (sq j).realize u = (u (Sum.inr (j, 0)) * u (Sum.inr (j, 0)) +
      u (Sum.inr (j, 1)) * u (Sum.inr (j, 1))) + (u (Sum.inr (j, 2)) * u (Sum.inr (j, 2)) +
      u (Sum.inr (j, 3)) * u (Sum.inr (j, 3))) := by
  simp [sq]

variable {m : ℕ} (t : Language.ring.Term (Unit ⊕ Fin m))

/-- The number of variables of the sentence. -/
noncomputable def NV (m : ℕ) : ℕ := Fintype.card (Unit ⊕ Fin m × Fin 4)

/-- The numbering of the variables of the sentence. -/
noncomputable def eV (m : ℕ) : (Unit ⊕ Fin m × Fin 4) ≃ Fin (NV m) := Fintype.equivFin _

/-- The matrix of the sentence. -/
noncomputable def mat (k : ℕ) : Language.ring.BoundedFormula Empty (NV m) :=
  (Arith.numeral FirstOrder.Ring.zeroFunc FirstOrder.Ring.oneFunc FirstOrder.Ring.addFunc k).bdEqual
      (Term.var (Sum.inr (eV m (Sum.inl ())))) ⊓
    ((t.subst (Sum.elim (fun _ => Term.var (Sum.inl ())) sq)).relabel (Sum.inr ∘ eV m)).bdEqual 0

/-- The existential sentence. -/
noncomputable def sent (k : ℕ) : Language.ring.Sentence := (mat t k).exs

theorem isExistential_sent (k : ℕ) : (sent t k).IsExistential :=
  isExistential_exs _ (BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
    (BoundedFormula.IsAtomic.equal _ _).isQF).isExistential

theorem listEncode_sent : ∃ P Q, ∀ k, (sent t k).listEncode = P ++ Sum.inl ⟨NV m,
    (Arith.numeral FirstOrder.Ring.zeroFunc FirstOrder.Ring.oneFunc FirstOrder.Ring.addFunc k :
      Language.ring.Term (Empty ⊕ Fin (NV m)))⟩ :: Q := by
  obtain ⟨A, B, h⟩ := listEncode_exs (L := Language.ring) (α := Empty) (NV m)
  let ψ : Language.ring.BoundedFormula Empty (NV m) :=
    ((t.subst (Sum.elim (fun _ => Term.var (Sum.inl ())) sq)).relabel (Sum.inr ∘ eV m)).bdEqual 0
  refine ⟨A ++ [Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0)],
    Sum.inl ⟨NV m, Term.var (Sum.inr (eV m (Sum.inl ())))⟩ :: Sum.inr (Sum.inr 0) ::
      (ψ.listEncode ++ [Sum.inr (Sum.inr (NV m + 2)), Sum.inr (Sum.inr (NV m + 2))]) ++ B,
    fun k => ?_⟩
  rw [sent, h]
  simp [mat, ψ, Min.min, BoundedFormula.not, Term.bdEqual, BoundedFormula.listEncode]

theorem realize_sent (k : ℕ) (f : (Unit ⊕ Fin m → ℕ) → ℤ)
    (ht : ∀ v : Unit ⊕ Fin m → ℕ, t.realize (fun x => (v x : ℤ)) = f v) :
    ℤ ⊨ sent t k ↔ ∃ x : Fin m → ℕ, f (Sum.elim (fun _ => k) x) = 0 := by
  have hnum := Arith.realize_numeral (ι := (Nat.cast : ℕ → ℤ)) (z := FirstOrder.Ring.zeroFunc)
    (o := FirstOrder.Ring.oneFunc) (a := FirstOrder.Ring.addFunc) (fun x => by simp)
    (fun x => by simp) (fun x m h0 h1 => by simp [h0, h1]) (n := NV m)
  simp only [Sentence.Realize, sent, BoundedFormula.realize_exs, mat,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    Term.realize_subst, Term.realize_var, FirstOrder.Ring.realize_zero, hnum]
  constructor
  · rintro ⟨xs, hk, h0⟩
    refine ⟨fun j => ((sq j).realize
      (Sum.elim (default : Empty → ℤ) xs ∘ Sum.inr ∘ ⇑(eV m))).toNat, ?_⟩
    rw [← ht, ← h0]
    congr 1
    funext z
    rcases z with _ | j
    · exact hk
    · simp only [Sum.elim_inr]
      rw [Int.toNat_of_nonneg (by
        rw [realize_sq]
        exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
          (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))]
      rfl
  · rintro ⟨x, hx⟩
    choose a b c d hsum using fun j => Nat.sum_four_squares (x j)
    let u : Unit ⊕ Fin m × Fin 4 → ℤ := Sum.elim (fun _ => k) fun jl =>
      ((![a jl.1, b jl.1, c jl.1, d jl.1] jl.2 : ℕ) : ℤ)
    refine ⟨u ∘ (eV m).symm, by simp [u], ?_⟩
    rw [← hx, ← ht]
    congr 1
    funext z
    rcases z with _ | j
    · simp [u]
    · simp only [Sum.elim_inr, realize_sq]
      simp [u, ← hsum j]
      ring

/-- The halting problem is Diophantine. -/
theorem dioph_halt : Dioph {v : Unit → ℕ | ∃ n, Arith.haltFn n = v () + 1} := by
  have hD := exDef_dioph
  have hH := hD.dfn_of_primrec Arith.primrec_haltFn
  have h := hD.eqn (hD.dfn_comp₁ hH (hD.dfn_var (Sum.inr ()))) (hD.dfn_add (hD.dfn_var (Sum.inl ()))
    hD.dfn_one)
  exact hD.ex h (P := fun v y => Arith.haltFn y = v () + 1) fun _ _ => Iff.rfl

/-- **Hilbert's tenth problem** (Matiyasevich, Robinson, Davis, Putnam): no computable predicate
agrees with truth in `ℤ` on existential sentences. -/
theorem not_computable_existential [Encodable (Σ i, Language.ring.Functions i)]
    [Encodable (Σ i, Language.ring.Relations i)] (q : ℕ → Prop) (hq : ComputablePred q) :
    ¬∀ φ : Language.ring.Sentence, φ.IsExistential →
      (q (Encodable.encode φ.listEncode) ↔ ℤ ⊨ φ) := by
  intro hφ
  obtain ⟨m, p, hp⟩ := dioph_fin dioph_halt
  obtain ⟨t, ht⟩ := poly_term p.2
  have key : ∀ c, ℤ ⊨ sent t c ↔ (Nat.Partrec.Code.eval (Denumerable.ofNat _ c) 0).Dom := by
    intro c
    rw [realize_sent t c p ht, ← Arith.exists_haltFn_iff]
    exact (hp fun _ => c).symm
  have hprim := Arith.primrec_encode_of_numeral _ _ _ (sent t) (listEncode_sent t)
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hq
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.2 ⟨fun c => f (Encodable.encode
    (sent t (Encodable.encode c)).listEncode), hf.comp (hprim.to_comp.comp Computable.encode),
    funext fun c => ?_⟩
  rw [eq_iff_iff, ← Denumerable.ofNat_encode c, ← key]
  simp only [Denumerable.ofNat_encode]
  exact (hφ _ (isExistential_sent t _)).symm

end Reduction

end FODecide.H10
