/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpDim1
public import NotWrong.Tactics.Procedures.RealExpInfinitesimal

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# 1D Exponential Polynomial Residue Transcendence (`expPoly1D_res_trans`)

For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms` and any bounded element
`u ∈ convexHullSubring hM hN ι` whose residue `res(u) ∈ ResField hM hN ι` is NOT in
`resEmb(M)` (i.e., `∀ c : M, ∃ m : M, 0 < m ∧ ι m ≤ |u - ι c|`), this module proves:
1. **`ev1_taylor_bound_in_M`**: Uniform quadratic Taylor bound for any 1D exponential polynomial
   `P ∈ M[X, Y]` at `u ∈ [-ι Rm, ι Rm]` with an explicit constant `CM ∈ M_{>0}` and step radius
   `δ₀ ∈ M_{>0}`.
2. **`expPoly1D_res_trans`**: For every nonzero `P : MvPolynomial (Fin (1 + 1)) M`,
   `P(u, e^u) ∉ m_V` (i.e., `∃ c₀ : M, 0 < c₀ ∧ ι c₀ ≤ |ev1 P_N u|`).
3. **`algIndep_res_pair`**: `{res(u), res(e^u)}` is algebraically independent over
   `(resEmb hM hN ι).fieldRange` in `ResField hM hN ι`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section ResTrans

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: power Lipschitz bound `|(u + h)^a - u^a| ≤ a * (R + 2)^a * |h|` for `|u| ≤ R`, `|h| ≤ 1`. -/
private lemma pow_lip_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u h R : K) (hR : 0 ≤ R) (hu : |u| ≤ R) (hh : |h| ≤ 1) (a : ℕ) :
    |(u + h) ^ a - u ^ a| ≤ (a : K) * (R + 2) ^ a * |h| := by
  have hR2 : (1 : K) ≤ R + 2 := by linarith
  have hR2_nn : (0 : K) ≤ R + 2 := by linarith
  induction a with
  | zero => simp
  | succ j ihj =>
      have h1 : (u + h) ^ (j + 1) - u ^ (j + 1) =
          (u + h) * ((u + h) ^ j - u ^ j) + h * u ^ j := by ring
      rw [h1]
      have huh : |u + h| ≤ R + 2 := by linarith [abs_add_le u h]
      have huj : |u| ^ j ≤ (R + 2) ^ j := pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
      calc |(u + h) * ((u + h) ^ j - u ^ j) + h * u ^ j|
          ≤ |(u + h) * ((u + h) ^ j - u ^ j)| + |h * u ^ j| := abs_add_le _ _
        _ = |u + h| * |(u + h) ^ j - u ^ j| + |h| * |u| ^ j := by rw [abs_mul, abs_mul, abs_pow]
        _ ≤ (R + 2) * ((j : K) * (R + 2) ^ j * |h|) + |h| * (R + 2) ^ j := by
            nlinarith [abs_nonneg ((u + h) ^ j - u ^ j), abs_nonneg h]
        _ ≤ ((j + 1 : ℕ) : K) * (R + 2) ^ (j + 1) * |h| := by
            have h1le : |h| * (R + 2) ^ j ≤ |h| * ((R + 2) ^ j * (R + 2)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hR2_nn j) hR2) (abs_nonneg h)
            push_cast; rw [pow_succ]; linarith

/-- Helper: power quadratic Taylor bound `|(u + h)^a - u^a - a * u^(a-1) * h| ≤ a^2 * (R + 2)^a * h^2`. -/
private lemma pow_taylor_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u h R : K) (hR : 0 ≤ R) (hu : |u| ≤ R) (hh : |h| ≤ 1) (a : ℕ) :
    |(u + h) ^ a - u ^ a - (a : K) * u ^ (a - 1) * h| ≤ (a : K) ^ 2 * (R + 2) ^ a * h ^ 2 := by
  have hR2 : (1 : K) ≤ R + 2 := by linarith
  have hR2_nn : (0 : K) ≤ R + 2 := by linarith
  induction a with
  | zero => simp
  | succ m ihm =>
      cases m with
      | zero => simp; positivity
      | succ m' =>
          have hsplit : (u + h) ^ (m' + 2) - u ^ (m' + 2) - ((m' + 2 : ℕ) : K) * u ^ (m' + 1) * h =
              u * ((u + h) ^ (m' + 1) - u ^ (m' + 1) - ((m' + 1 : ℕ) : K) * u ^ m' * h) +
              h * ((u + h) ^ (m' + 1) - u ^ (m' + 1)) := by
            push_cast; rw [pow_succ (u + h), pow_succ u]; ring
          rw [show m' + 1 + 1 - 1 = m' + 1 from rfl, hsplit]
          have hlip := pow_lip_bound u h R hR hu hh (m' + 1)
          have htri : |u * ((u + h) ^ (m' + 1) - u ^ (m' + 1) - ((m' + 1 : ℕ) : K) * u ^ m' * h) +
                h * ((u + h) ^ (m' + 1) - u ^ (m' + 1))| ≤
              |u| * |(u + h) ^ (m' + 1) - u ^ (m' + 1) - ((m' + 1 : ℕ) : K) * u ^ m' * h| +
              |h| * |(u + h) ^ (m' + 1) - u ^ (m' + 1)| := by
            calc _ ≤ |u * _| + |h * _| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
          have h1 : |u| * |(u + h) ^ (m' + 1) - u ^ (m' + 1) - ((m' + 1 : ℕ) : K) * u ^ m' * h| ≤
              (R + 2) * (((m' + 1 : ℕ) : K) ^ 2 * (R + 2) ^ (m' + 1) * h ^ 2) :=
            mul_le_mul (by linarith) ihm (abs_nonneg _) hR2_nn
          have h2 : |h| * |(u + h) ^ (m' + 1) - u ^ (m' + 1)| ≤
              ((m' + 1 : ℕ) : K) * (R + 2) ^ (m' + 1) * h ^ 2 := by
            have hle := mul_le_mul_of_nonneg_left hlip (abs_nonneg h)
            have hring : |h| * (((m' + 1 : ℕ) : K) * (R + 2) ^ (m' + 1) * |h|) =
                ((m' + 1 : ℕ) : K) * (R + 2) ^ (m' + 1) * h ^ 2 := by
              rw [← sq_abs h]; ring
            linarith
          have hpow_nn : 0 ≤ (R + 2) ^ (m' + 1) := pow_nonneg hR2_nn _
          have hhh : 0 ≤ h ^ 2 := sq_nonneg h
          have h1le : ((m' + 1 : ℕ) : K) * (R + 2) ^ (m' + 1) * h ^ 2 ≤
              ((m' + 1 : ℕ) : K) * ((R + 2) ^ (m' + 1) * (R + 2)) * h ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hpow_nn hR2) (Nat.cast_nonneg _)) hhh
          have hsq_le : ((m' + 1 : ℕ) : K) ^ 2 + ((m' + 1 : ℕ) : K) ≤ ((m' + 2 : ℕ) : K) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := K) m']
          have hmul := mul_le_mul_of_nonneg_right hsq_le
            (mul_nonneg (mul_nonneg hpow_nn hR2_nn) hhh)
          rw [pow_succ (R + 2)]
          linarith

/-- Uniform quadratic Taylor bound for a 1D exponential polynomial `P ∈ M[X, Y]` on `[-ι Rm, ι Rm]`
with explicit constant `CM ∈ M_{>0}` and step radius `δ₀ ∈ M_{>0}`! -/
theorem ev1_taylor_bound_in_M (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N)
    (P : letI := mwField hM; MvPolynomial (Fin (1 + 1)) M) (Rm : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    0 ≤ Rm →
    ∃ (CM δ₀ : M), 0 < CM ∧ 0 < δ₀ ∧
      ∀ (u h : N), |u| ≤ ι Rm → |h| ≤ ι δ₀ →
        |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) (u + h) -
          ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) u -
          ev1 hN (expPDerivRing 1 0 (MvPolynomial.map (embRingHom hM hN ι) P)) u * h| ≤
          ι CM * h ^ 2 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hRm_nn
  let D : ℕ := P.totalDegree
  let δ₀ : M := 1 / ((D + 1 : ℕ) : M)
  have hD1_pos_M : (0 : M) < ((D + 1 : ℕ) : M) := Nat.cast_pos.mpr (Nat.succ_pos D)
  have hδ₀_pos : 0 < δ₀ := div_pos one_pos hD1_pos_M
  have hδ₀_le1 : δ₀ ≤ 1 := by
    dsimp [δ₀]; rw [div_le_one hD1_pos_M]
    have : (1 : M) ≤ ((D + 1 : ℕ) : M) := by exact_mod_cast Nat.succ_pos D
    exact this
  let Em : M := mExp (M := M) Rm
  have hEm_pos : 0 < Em := mw_exp_pos hM Rm
  -- For each monomial `α = (a, b) ∈ P.support`, bound the Taylor remainder of `u^a * (e^u)^b`:
  let monC : (Fin (1 + 1) →₀ ℕ) → M := fun α =>
    let a := α 0; let b := α 1
    Em ^ b * ((a : M) ^ 2 * (Rm + 2) ^ a + 4 * (a : M) * (b : M) * (Rm + 2) ^ a +
      2 * (b : M) ^ 2 * (Rm + 2) ^ a)
  let CM : M := 1 + ∑ α ∈ P.support, |P.coeff α| * monC α
  have hmonC_nn : ∀ α, 0 ≤ monC α := fun α => by
    dsimp only [monC]
    have h1 : 0 ≤ Em ^ α 1 := pow_nonneg (le_of_lt hEm_pos) _
    have h2 : 0 ≤ (Rm + 2) ^ α 0 := pow_nonneg (by linarith) _
    have ha : (0 : M) ≤ (α 0 : M) := Nat.cast_nonneg _
    have hb : (0 : M) ≤ (α 1 : M) := Nat.cast_nonneg _
    positivity
  have hCM_pos : 0 < CM := by
    have hnn : 0 ≤ ∑ α ∈ P.support, |P.coeff α| * monC α :=
      Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (hmonC_nn α)
    dsimp [CM]; linarith
  refine ⟨CM, δ₀, hCM_pos, hδ₀_pos, fun u h hu hh => ?_⟩
  have hRm_nn_N : (0 : N) ≤ ι Rm := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hRm_nn
  have hδ₀_emb : ι δ₀ = 1 / ((D + 1 : ℕ) : N) := by
    dsimp only [δ₀]
    change embRingHom hM hN ι (1 / ((D + 1 : ℕ) : M)) = _
    rw [map_div₀, map_one, map_natCast]
  have hh_le1 : |h| ≤ 1 := by
    have h1 : ι δ₀ ≤ 1 := by rw [← emb_one hM hN ι]; exact emb_le hM hN ι hδ₀_le1
    linarith
  have hEm_emb : ι Em = mExp (M := N) (ι Rm) := emb_exp ι Rm
  have hEm_pos_N : (0 : N) < ι Em := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hEm_pos
  have hexp_u_le : mExp u ≤ ι Em := by
    rw [hEm_emb]; exact mExp_mono hN (abs_le.mp hu).2
  -- Monomial Taylor bound for each `α ∈ P.support` (`α 1 ≤ D`):
  have hmon_tay : ∀ α ∈ P.support,
      |(u + h) ^ α 0 * (mExp (u + h)) ^ α 1 - u ^ α 0 * (mExp u) ^ α 1 -
        (((α 0 : N) * u ^ (α 0 - 1) + (α 1 : N) * u ^ α 0) * (mExp u) ^ α 1) * h| ≤
        ι (monC α) * h ^ 2 := by
    intro α hα
    let a := α 0; let b := α 1
    have hb_le_D : b ≤ D := by
      have h1 := MvPolynomial.le_totalDegree hα
      have h2 : b ≤ Finsupp.sum α (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
      exact le_trans h2 h1
    have hbh_le1 : |(b : N) * h| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
      rw [hδ₀_emb] at hh
      have hD1_pos_N : (0 : N) < ((D + 1 : ℕ) : N) := Nat.cast_pos.mpr (Nat.succ_pos D)
      have hb_le : (b : N) ≤ ((D + 1 : ℕ) : N) := by exact_mod_cast Nat.le_succ_of_le hb_le_D
      calc (b : N) * |h| ≤ ((D + 1 : ℕ) : N) * (1 / ((D + 1 : ℕ) : N)) :=
            mul_le_mul hb_le hh (abs_nonneg h) (le_of_lt hD1_pos_N)
        _ = 1 := by field_simp
    -- `mExp (u + h) ^ b = mExp (b * u) * mExp (b * h)`!
    have hexp_add : ∀ x y : N, mExp (x + y) = mExp x * mExp y := fun x y => m_exp_add hN x y
    have hpow_exp : (mExp (u + h)) ^ b = (mExp u) ^ b * mExp ((b : N) * h) := by
      rw [hexp_add, mul_pow, ← mw_exp_nsmul hN b h]
    -- Taylor bounds for `mExp (b * h)`:
    have hexp_t0 : |mExp ((b : N) * h) - 1| ≤ 4 * (b : N) * |h| := by
      have ht := mw_exp_taylor_bound hN 0 ((b : N) * h) hbh_le1
      simp at ht
      linarith
    have hexp_t1 : |mExp ((b : N) * h) - 1 - (b : N) * h| ≤ 2 * (b : N) ^ 2 * h ^ 2 := by
      have ht := mw_exp_taylor_bound hN 1 ((b : N) * h) hbh_le1
      have hsum : ∑ k ∈ Finset.range 2, ((b : N) * h) ^ k / (Nat.factorial k : N) =
          1 + (b : N) * h := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      rw [hsum, show (4 : N) * |((b : N) * h)| ^ 2 / (Nat.factorial 2 : N) =
          2 * (b : N) ^ 2 * h ^ 2 by
        rw [sq_abs]; norm_num [Nat.factorial]; ring] at ht
      have hsub : mExp ((b : N) * h) - (1 + (b : N) * h) = mExp ((b : N) * h) - 1 - (b : N) * h := by ring
      rwa [hsub] at ht
    -- Split the monomial Taylor remainder into 3 terms:
    have hsplit : (u + h) ^ a * (mExp (u + h)) ^ b - u ^ a * (mExp u) ^ b -
        (((a : N) * u ^ (a - 1) + (b : N) * u ^ a) * (mExp u) ^ b) * h =
        (mExp u) ^ b * (
          ((u + h) ^ a - u ^ a - (a : N) * u ^ (a - 1) * h) +
          ((u + h) ^ a - u ^ a) * (mExp ((b : N) * h) - 1) +
          u ^ a * (mExp ((b : N) * h) - 1 - (b : N) * h)) := by
      rw [hpow_exp]; ring
    rw [hsplit, abs_mul, abs_of_pos (pow_pos (mw_exp_pos hN u) b)]
    have h1 := pow_taylor_bound u h (ι Rm) hRm_nn_N hu hh_le1 a
    have h2 : |((u + h) ^ a - u ^ a) * (mExp ((b : N) * h) - 1)| ≤
        4 * (a : N) * (b : N) * (ι Rm + 2) ^ a * h ^ 2 := by
      rw [abs_mul]
      have hlip := pow_lip_bound u h (ι Rm) hRm_nn_N hu hh_le1 a
      have hprod := mul_le_mul hlip hexp_t0 (abs_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg a) (pow_nonneg (by linarith) a)) (abs_nonneg h))
      have hring : (a : N) * (ι Rm + 2) ^ a * |h| * (4 * (b : N) * |h|) =
          4 * (a : N) * (b : N) * (ι Rm + 2) ^ a * h ^ 2 := by
        rw [← sq_abs h]; ring
      linarith
    have h3 : |u ^ a * (mExp ((b : N) * h) - 1 - (b : N) * h)| ≤
        2 * (b : N) ^ 2 * (ι Rm + 2) ^ a * h ^ 2 := by
      rw [abs_mul, abs_pow]
      have hua : |u| ^ a ≤ (ι Rm + 2) ^ a := pow_le_pow_left₀ (abs_nonneg _) (by linarith) a
      have hprod := mul_le_mul hua hexp_t1 (abs_nonneg _) (pow_nonneg (by linarith) a)
      linarith [show (ι Rm + 2) ^ a * (2 * (b : N) ^ 2 * h ^ 2) =
        2 * (b : N) ^ 2 * (ι Rm + 2) ^ a * h ^ 2 by ring]
    have htri : |((u + h) ^ a - u ^ a - (a : N) * u ^ (a - 1) * h) +
          ((u + h) ^ a - u ^ a) * (mExp ((b : N) * h) - 1) +
          u ^ a * (mExp ((b : N) * h) - 1 - (b : N) * h)| ≤
        ((a : N) ^ 2 * (ι Rm + 2) ^ a + 4 * (a : N) * (b : N) * (ι Rm + 2) ^ a +
          2 * (b : N) ^ 2 * (ι Rm + 2) ^ a) * h ^ 2 := by
      have ha1 := abs_add_le
        (((u + h) ^ a - u ^ a - (a : N) * u ^ (a - 1) * h) +
          ((u + h) ^ a - u ^ a) * (mExp ((b : N) * h) - 1))
        (u ^ a * (mExp ((b : N) * h) - 1 - (b : N) * h))
      have ha2 := abs_add_le
        ((u + h) ^ a - u ^ a - (a : N) * u ^ (a - 1) * h)
        (((u + h) ^ a - u ^ a) * (mExp ((b : N) * h) - 1))
      linarith
    have hexp_pow_le : (mExp u) ^ b ≤ (ι Em) ^ b :=
      pow_le_pow_left₀ (le_of_lt (mw_exp_pos hN u)) hexp_u_le b
    have hmonC_emb : ι (monC α) = (ι Em) ^ b *
        ((a : N) ^ 2 * (ι Rm + 2) ^ a + 4 * (a : N) * (b : N) * (ι Rm + 2) ^ a +
          2 * (b : N) ^ 2 * (ι Rm + 2) ^ a) := by
      dsimp only [monC, a, b]
      change embRingHom hM hN ι _ = _
      simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat]
      rfl
    rw [hmonC_emb, mul_assoc ((ι Em) ^ b)]
    exact mul_le_mul hexp_pow_le htri (abs_nonneg _) (pow_nonneg (le_of_lt hEm_pos_N) b)
  -- Sum over `α ∈ P.support`:
  have hsum_eq : ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) (u + h) -
      ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) u -
      ev1 hN (expPDerivRing 1 0 (MvPolynomial.map (embRingHom hM hN ι) P)) u * h =
      ∑ α ∈ P.support, embRingHom hM hN ι (P.coeff α) *
        ((u + h) ^ α 0 * (mExp (u + h)) ^ α 1 - u ^ α 0 * (mExp u) ^ α 1 -
          (((α 0 : N) * u ^ (α 0 - 1) + (α 1 : N) * u ^ α 0) * (mExp u) ^ α 1) * h) := by
    have hev_sum : ∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) x =
        ∑ α ∈ P.support, embRingHom hM hN ι (P.coeff α) * (x ^ α 0 * (mExp x) ^ α 1) := fun x => by
      dsimp only [ev1]
      conv_lhs => rw [MvPolynomial.as_sum P, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
        Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two]
      rfl
    have hdev_sum : ev1 hN (expPDerivRing 1 0 (MvPolynomial.map (embRingHom hM hN ι) P)) u =
        ∑ α ∈ P.support, embRingHom hM hN ι (P.coeff α) *
          (((α 0 : N) * u ^ (α 0 - 1) + (α 1 : N) * u ^ α 0) * (mExp u) ^ α 1) := by
      have hmap_sum : MvPolynomial.map (embRingHom hM hN ι) P =
          ∑ α ∈ P.support, MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α)) := by
        conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
        exact Finset.sum_congr rfl fun α _ => MvPolynomial.map_monomial _ _ _
      rw [hmap_sum]
      have hpd_sum : expPDerivRing 1 0 (∑ α ∈ P.support, MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α))) =
          ∑ α ∈ P.support, expPDerivRing 1 0 (MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α))) := by
        simp only [expPDerivRing, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hpd_sum]; dsimp only [ev1]; rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [expPDerivRing, map_add, map_mul, MvPolynomial.aeval_X]
      have hpd0 : MvPolynomial.pderiv (0 : Fin (1 + 1))
            (MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α))) =
          MvPolynomial.monomial (α - Finsupp.single 0 1) (embRingHom hM hN ι (P.coeff α) * (α 0 : N)) := by
        rw [MvPolynomial.pderiv_monomial]
      have hpd1 : MvPolynomial.pderiv (1 : Fin (1 + 1))
            (MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α))) =
          MvPolynomial.monomial (α - Finsupp.single 1 1) (embRingHom hM hN ι (P.coeff α) * (α 1 : N)) := by
        rw [MvPolynomial.pderiv_monomial]
      change (aeval (expLiftRing (mExp (M := N)) 1 (fun _ => u)))
          (MvPolynomial.pderiv (0 : Fin (1 + 1)) (MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α)))) +
        mExp u * (aeval (expLiftRing (mExp (M := N)) 1 (fun _ => u)))
          (MvPolynomial.pderiv (1 : Fin (1 + 1)) (MvPolynomial.monomial α (embRingHom hM hN ι (P.coeff α)))) = _
      rw [hpd0, hpd1, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, Fin.prod_univ_two]
      have hsub00 : (α - Finsupp.single (0 : Fin (1 + 1)) 1 : Fin (1 + 1) →₀ ℕ) 0 = α 0 - 1 := by simp
      have hsub01 : (α - Finsupp.single (0 : Fin (1 + 1)) 1 : Fin (1 + 1) →₀ ℕ) 1 = α 1 := by simp
      have hsub10 : (α - Finsupp.single (1 : Fin (1 + 1)) 1 : Fin (1 + 1) →₀ ℕ) 0 = α 0 := by simp
      have hsub11 : (α - Finsupp.single (1 : Fin (1 + 1)) 1 : Fin (1 + 1) →₀ ℕ) 1 = α 1 - 1 := by simp
      rw [hsub00, hsub01, hsub10, hsub11]
      change embRingHom hM hN ι (P.coeff α) * (α 0 : N) * (u ^ (α 0 - 1) * (mExp u) ^ α 1) +
        mExp u * (embRingHom hM hN ι (P.coeff α) * (α 1 : N) * (u ^ α 0 * (mExp u) ^ (α 1 - 1))) = _
      cases hb : α 1 with
      | zero => simp; ring
      | succ b' =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ]; ring
    rw [hev_sum, hev_sum, hdev_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hsum_eq]
  have habs_emb : ∀ a : M, |embRingHom hM hN ι a| = ι |a| := fun a => by
    rcases le_total 0 a with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0)]; rfl
    · rw [abs_of_nonpos h0, abs_of_nonpos (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0),
        emb_neg hM hN ι]; rfl
  have hCM_emb : ι CM = 1 + ∑ α ∈ P.support, |embRingHom hM hN ι (P.coeff α)| * ι (monC α) := by
    dsimp only [CM]
    change embRingHom hM hN ι (1 + ∑ α ∈ P.support, |P.coeff α| * monC α) = _
    rw [map_add, map_one, map_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, habs_emb]; rfl
  rw [hCM_emb]
  calc |∑ α ∈ P.support, embRingHom hM hN ι (P.coeff α) *
          ((u + h) ^ α 0 * (mExp (u + h)) ^ α 1 - u ^ α 0 * (mExp u) ^ α 1 -
            (((α 0 : N) * u ^ (α 0 - 1) + (α 1 : N) * u ^ α 0) * (mExp u) ^ α 1) * h)|
      ≤ ∑ α ∈ P.support, |embRingHom hM hN ι (P.coeff α) *
          ((u + h) ^ α 0 * (mExp (u + h)) ^ α 1 - u ^ α 0 * (mExp u) ^ α 1 -
            (((α 0 : N) * u ^ (α 0 - 1) + (α 1 : N) * u ^ α 0) * (mExp u) ^ α 1) * h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α ∈ P.support, |embRingHom hM hN ι (P.coeff α)| *
          |(u + h) ^ α 0 * (mExp (u + h)) ^ α 1 - u ^ α 0 * (mExp u) ^ α 1 -
            (((α 0 : N) * u ^ (α 0 - 1) + (α 1 : N) * u ^ α 0) * (mExp u) ^ α 1) * h| :=
        Finset.sum_congr rfl fun α _ => abs_mul _ _
    _ ≤ ∑ α ∈ P.support, |embRingHom hM hN ι (P.coeff α)| * (ι (monC α) * h ^ 2) :=
        Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hmon_tay α hα) (abs_nonneg _)
    _ = (∑ α ∈ P.support, |embRingHom hM hN ι (P.coeff α)| * ι (monC α)) * h ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
    _ ≤ (1 + ∑ α ∈ P.support, |embRingHom hM hN ι (P.coeff α)| * ι (monC α)) * h ^ 2 := by
        nlinarith [sq_nonneg h]

/-- **1D Exponential Polynomial Residue Transcendence**:
If `u ∈ convexHullSubring hM hN ι` and `u` is not infinitesimally close to any `ι c` (`c ∈ M`),
then for every nonzero `P : MvPolynomial (Fin (1 + 1)) M`, `P(u, e^u)` is NOT infinitesimal! -/
theorem expPoly1D_res_trans (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) (u : N) (huV : u ∈ convexHullSubring hM hN ι) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    (∀ c : M, ¬∀ m : M, 0 < m → |u - ι c| < ι m) →
    ∀ P : MvPolynomial (Fin (1 + 1)) M, P ≠ 0 →
      ¬∀ m : M, 0 < m → |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) u| < ι m := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hno_M
  obtain ⟨Rm, hRm⟩ := huV
  have hRm_nn : 0 ≤ Rm := by
    by_contra hlt; push Not at hlt
    have : ι Rm < 0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlt
    linarith [abs_nonneg u]
  -- Helper: if `ev1 P_N u ∈ m_V` and `ev1 (expPDeriv P_N) u ∉ m_V`, then `∃ c : M, u - ι c ∈ m_V`!
  have hnewton : ∀ P : MvPolynomial (Fin (1 + 1)) M, P ≠ 0 →
      (∀ m : M, 0 < m → |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) u| < ι m) →
      (∃ c0 : M, 0 < c0 ∧ ι c0 ≤ |ev1 hN (expPDerivRing 1 0 (MvPolynomial.map (embRingHom hM hN ι) P)) u|) →
      False := by
    intro P hP_ne hPinf ⟨c0, hc0_pos, hc0_le⟩
    let PN : MvPolynomial (Fin (1 + 1)) N := MvPolynomial.map (embRingHom hM hN ι) P
    have hc0_pos_N : (0 : N) < ι c0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc0_pos
    by_cases hPu0 : ev1 hN PN u = 0
    · obtain ⟨Z, hZ⟩ := expPoly1D_zeros_in_M hM hN ι P hP_ne
      obtain ⟨c, _, hc⟩ := hZ u hPu0
      exact hno_M c fun m hm => by
        rw [hc, sub_self, abs_zero, ← emb_zero hM hN ι]; exact emb_lt hM hN ι hm
    · obtain ⟨CM, δ₀, hCM_pos, hδ₀_pos, hTay⟩ := ev1_taylor_bound_in_M hM hN ι P Rm hRm_nn
      let δ : N := 2 * |ev1 hN PN u| / ι c0
      have hδ_pos : 0 < δ := div_pos (mul_pos (by norm_num) (abs_pos.mpr hPu0)) hc0_pos_N
      have hδ_inf : ∀ m : M, 0 < m → |δ| < ι m := fun m hm => by
        rw [abs_of_pos hδ_pos]
        have h1 := hPinf (m * c0 / 2) (by positivity)
        have hemb : ι (m * c0 / 2) = ι m * ι c0 / 2 := by
          change embRingHom hM hN ι (m * c0 / 2) = _
          rw [map_div₀, map_mul, map_ofNat]; rfl
        rw [hemb] at h1
        dsimp [δ]; rw [div_lt_iff₀ hc0_pos_N]; linarith
      have hδ_le_δ₀ : δ ≤ ι δ₀ := by
        have := hδ_inf δ₀ hδ₀_pos; rw [abs_of_pos hδ_pos] at this; exact le_of_lt this
      have hδ_small : ι CM * δ ≤ ι c0 / 4 := by
        have h1 := hδ_inf (c0 / (4 * CM)) (div_pos hc0_pos (by linarith))
        rw [abs_of_pos hδ_pos] at h1
        have hemb : ι (c0 / (4 * CM)) = ι c0 / (4 * ι CM) := by
          change embRingHom hM hN ι (c0 / (4 * CM)) = _
          rw [map_div₀, map_mul, map_ofNat]; rfl
        rw [hemb] at h1
        have hCM_pos_N : (0 : N) < ι CM := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hCM_pos
        have h2 := (lt_div_iff₀ (by linarith : (0 : N) < 4 * ι CM)).mp h1
        linarith
      have hplus := hTay u δ hRm (by rw [abs_of_pos hδ_pos]; exact hδ_le_δ₀)
      have hminus := hTay u (-δ) hRm (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le_δ₀)
      rw [← sub_eq_add_neg, neg_sq, mul_neg, sub_neg_eq_add] at hminus
      have hquad : ι CM * δ ^ 2 ≤ ι c0 * δ / 4 := by rw [sq]; nlinarith
      have hlin : 2 * |ev1 hN PN u| ≤ |ev1 hN (expPDerivRing 1 0 PN) u| * δ := by
        have h1 : ι c0 * δ = 2 * |ev1 hN PN u| := by
          dsimp [δ]; rw [mul_div_cancel₀ _ (ne_of_gt hc0_pos_N)]
        nlinarith
      have hquad2 : ι CM * δ ^ 2 ≤ |ev1 hN (expPDerivRing 1 0 PN) u| * δ / 4 := by nlinarith
      have hex_root : ∃ r : N, u - δ ≤ r ∧ r ≤ u + δ ∧ ev1 hN PN r = 0 := by
        have hdp_ne : ev1 hN (expPDerivRing 1 0 PN) u ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hc0_le; linarith
        rcases lt_or_gt_of_ne hdp_ne with hneg | hpos
        · rw [abs_of_neg hneg, neg_mul] at hlin hquad2
          have hp_pos : 0 ≤ ev1 hN PN (u - δ) := by
            have h1 := (abs_le.mp hminus).1
            have h2 := neg_abs_le (ev1 hN PN u)
            linarith [abs_nonneg (ev1 hN PN u)]
          have hp_neg : ev1 hN PN (u + δ) ≤ 0 := by
            have h1 := (abs_le.mp hplus).2
            have h2 := le_abs_self (ev1 hN PN u)
            linarith [abs_nonneg (ev1 hN PN u)]
          have hneg_ivt := mw_ivt_expPoly hN (-PN) (u - δ) (u + δ) (by linarith)
            (by rw [ev1_neg]; linarith) (by rw [ev1_neg]; linarith)
          obtain ⟨r, hr1, hr2, hr0⟩ := hneg_ivt
          rw [ev1_neg, neg_eq_zero] at hr0
          exact ⟨r, hr1, hr2, hr0⟩
        · rw [abs_of_pos hpos] at hlin hquad2
          have hp_neg : ev1 hN PN (u - δ) ≤ 0 := by
            have h1 := (abs_le.mp hminus).2
            have h2 := le_abs_self (ev1 hN PN u)
            linarith [abs_nonneg (ev1 hN PN u)]
          have hp_pos : 0 ≤ ev1 hN PN (u + δ) := by
            have h1 := (abs_le.mp hplus).1
            have h2 := neg_abs_le (ev1 hN PN u)
            linarith [abs_nonneg (ev1 hN PN u)]
          exact mw_ivt_expPoly hN PN (u - δ) (u + δ) (by linarith) hp_neg hp_pos
      obtain ⟨r, hr1, hr2, hr0⟩ := hex_root
      obtain ⟨Z, hZ⟩ := expPoly1D_zeros_in_M hM hN ι P hP_ne
      obtain ⟨c, _, hc⟩ := hZ r hr0
      apply hno_M c
      intro m hm_pos
      have hrz : |u - r| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hc]
      exact lt_of_le_of_lt hrz (by rw [← abs_of_pos hδ_pos]; exact hδ_inf m hm_pos)
  -- Helper: shifting `P` down by `k := (yDegrees P).min' _` multiplies `ev1 P_N u` by `(mExp u)^(-k) ∈ V^×`!
  have hshift_down : ∀ (P : MvPolynomial (Fin (1 + 1)) M) (k : ℕ),
      (∀ α ∈ P.support, k ≤ α 1) →
      ∃ Q : MvPolynomial (Fin (1 + 1)) M,
        (∀ j, yCoeff Q j = yCoeff P (j + k)) ∧
        (∀ x : N, ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) x =
          (mExp x) ^ k * ev1 hN (MvPolynomial.map (embRingHom hM hN ι) Q) x) := by
    intro P k hk
    let Q : MvPolynomial (Fin (1 + 1)) M :=
      ∑ α ∈ P.support, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![α 0, α 1 - k]) (P.coeff α)
    refine ⟨Q, fun j => ?_, fun x => ?_⟩
    · ext d
      rw [coeff_yCoeff, coeff_yCoeff]
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      let α₀ : Fin (1 + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d, j + k]
      by_cases hmem : α₀ ∈ P.support
      · rw [Finset.sum_eq_single α₀]
        · have h0 : α₀ 0 = d := rfl
          have h1 : α₀ 1 = j + k := rfl
          rw [h0, h1, Nat.add_sub_cancel, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro α hα hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq; apply hne
          have hα0 : α 0 = d := by
            have := congr_arg (fun f : Fin (1 + 1) →₀ ℕ => f 0) heq; simpa using this
          have hα1 : α 1 - k = j := by
            have := congr_arg (fun f : Fin (1 + 1) →₀ ℕ => f 1) heq; simpa using this
          have hα1' : α 1 = j + k := by have := hk α hα; omega
          ext idx; fin_cases idx
          · exact hα0
          · exact hα1'
        · intro h; exact absurd hmem h
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq; apply hmem
        have hα0 : α 0 = d := by
          have := congr_arg (fun f : Fin (1 + 1) →₀ ℕ => f 0) heq; simpa using this
        have hα1 : α 1 - k = j := by
          have := congr_arg (fun f : Fin (1 + 1) →₀ ℕ => f 1) heq; simpa using this
        have hα1' : α 1 = j + k := by have := hk α hα; omega
        have hαeq : α = α₀ := by
          ext idx; fin_cases idx
          · exact hα0
          · exact hα1'
        exact hαeq ▸ hα
    · dsimp only [ev1, Q]
      conv_lhs => rw [MvPolynomial.as_sum P, map_sum, map_sum]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
        MvPolynomial.aeval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, Fin.prod_univ_two]
      change embRingHom hM hN ι (P.coeff α) * (x ^ α 0 * (mExp x) ^ α 1) =
        (mExp x) ^ k * (embRingHom hM hN ι (P.coeff α) * (x ^ α 0 * (mExp x) ^ (α 1 - k)))
      have hle := hk α hα
      have hpow : (mExp x) ^ α 1 = (mExp x) ^ k * (mExp x) ^ (α 1 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]; ring
  -- Main induction on `c := (yDegrees P).card`:
  have hmain : ∀ (c : ℕ) (P : MvPolynomial (Fin (1 + 1)) M),
      (yDegrees P).card ≤ c → P ≠ 0 →
      ¬∀ m : M, 0 < m → |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) P) u| < ι m := by
    intro c
    induction c with
    | zero =>
        intro P hc hP_ne _
        have hne := yDegrees_nonempty_of_ne_zero hP_ne
        have := Finset.card_pos.mpr hne
        omega
    | succ c ihc =>
        -- Inner induction on `d := (yCoeff Q 0).natDegree` for `Q` with `0 ∈ yDegrees Q` and `(yDegrees Q).card ≤ c + 1`:
        have hinner : ∀ (d : ℕ) (Q : MvPolynomial (Fin (1 + 1)) M),
            (yDegrees Q).card ≤ c + 1 → 0 ∈ yDegrees Q → (yCoeff Q 0).natDegree ≤ d →
            ¬∀ m : M, 0 < m → |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) Q) u| < ι m := by
          intro d
          induction d with
          | zero =>
              intro Q hcard h0mem hdeg0 hQinf
              have hQ_ne : Q ≠ 0 := by
                intro h0; subst h0
                have := mem_yDegrees.mp h0mem
                exact this (by simp [yCoeff])
              -- `yCoeff Q 0` is a nonzero constant!
              have hQ'_card : (yDegrees (expPDerivRing 1 0 Q)).card ≤ c := by
                have hsub : yDegrees (expPDerivRing 1 0 Q) ⊆ (yDegrees Q).erase 0 := by
                  intro j hj
                  rw [mem_yDegrees, yCoeff_expPDeriv] at hj
                  refine Finset.mem_erase.mpr ⟨?_, ?_⟩
                  · intro hj0; subst hj0
                    rw [Nat.cast_zero, map_zero, zero_mul, add_zero] at hj
                    have hder0 : (yCoeff Q 0).derivative = 0 :=
                      Polynomial.derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hdeg0)
                    exact hj hder0
                  · rw [mem_yDegrees]; intro h0
                    rw [h0, Polynomial.derivative_zero, mul_zero, add_zero] at hj
                    exact hj rfl
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem h0mem] at h1
                omega
              by_cases hQ'_zero : expPDerivRing 1 0 Q = 0
              · -- `Q` is a nonzero constant `C a` (since `yDegrees Q = {0}` and `natDegree = 0`)!
                have hQ_const : ∀ α ∈ Q.support, α = 0 := by
                  intro α hα
                  by_cases h1 : α 1 = 0
                  · have h0 : α 0 = 0 := by
                      have hne : (yCoeff Q 0).coeff (α 0) ≠ 0 := by
                        rw [coeff_yCoeff]
                        have heq : Finsupp.equivFunOnFinite.symm ![α 0, 0] = α := by
                          ext i; fin_cases i
                          · rfl
                          · exact h1.symm
                        rw [heq]; exact MvPolynomial.mem_support_iff.mp hα
                      by_contra hα0
                      have hgt : (yCoeff Q 0).natDegree < α 0 := by omega
                      exact hne (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
                    ext i; fin_cases i <;> assumption
                  · -- `α 1 > 0`: then `expPDerivRing 1 0 Q` has nonzero `yCoeff` at `α 1`, contradicting `hQ'_zero`!
                    exfalso
                    have hne_y : yCoeff Q (α 1) ≠ 0 := by
                      intro h0
                      have hc := congr_arg (fun p : Polynomial M => p.coeff (α 0)) h0
                      rw [Polynomial.coeff_zero, coeff_yCoeff] at hc
                      have heq : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by ext i; fin_cases i <;> rfl
                      rw [heq] at hc; exact MvPolynomial.mem_support_iff.mp hα hc
                    have hder_ne : yCoeff (expPDerivRing 1 0 Q) (α 1) ≠ 0 := by
                      rw [yCoeff_expPDeriv]
                      intro h0
                      -- Top degree of `derivative p + C (α 1) * p` is `(α 1) * lc p ≠ 0`!
                      let p := yCoeff Q (α 1)
                      have hlc := congr_arg (fun q : Polynomial M => q.coeff p.natDegree) h0
                      rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hlc
                      have hder_top : p.derivative.coeff p.natDegree = 0 :=
                        Polynomial.coeff_eq_zero_of_natDegree_lt
                          (lt_of_le_of_lt (Polynomial.natDegree_derivative_le p) (by
                            cases hpd : p.natDegree with
                            | zero =>
                                exfalso
                                rw [Polynomial.derivative_eq_zero.mpr hpd, Polynomial.coeff_zero, zero_add] at hlc
                                rw [hpd] at hlc
                                have hne_c : ((α 1 : ℕ) : M) ≠ 0 := Nat.cast_ne_zero.mpr h1
                                exact mul_ne_zero hne_c (Polynomial.leadingCoeff_ne_zero.mpr hne_y)
                                  (by rw [Polynomial.leadingCoeff, hpd]; exact hlc)
                            | succ k => omega))
                      rw [hder_top, zero_add] at hlc
                      exact mul_ne_zero (Nat.cast_ne_zero.mpr h1) (Polynomial.leadingCoeff_ne_zero.mpr hne_y) hlc
                    rw [hQ'_zero] at hder_ne
                    exact hder_ne (by simp [yCoeff])
                have hQ_C : Q = MvPolynomial.C (Q.coeff 0) := by
                  rw [MvPolynomial.as_sum Q]
                  have h0_mem : (0 : Fin (1 + 1) →₀ ℕ) ∈ Q.support := by
                    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
                    rwa [← hQ_const α hα]
                  rw [Finset.sum_eq_single 0]
                  · rw [MvPolynomial.C_apply, MvPolynomial.coeff_monomial, if_pos rfl]
                  · intro α hα hne; exact absurd (hQ_const α hα) hne
                  · intro h; exact absurd h0_mem h
                have hc0_ne : Q.coeff 0 ≠ 0 := fun h0 => hQ_ne (by rw [hQ_C, h0, map_zero])
                have hlt := hQinf |Q.coeff 0| (abs_pos.mpr hc0_ne)
                conv_lhs at hlt => rw [hQ_C, MvPolynomial.map_C, ev1_C]
                have habs : |embRingHom hM hN ι (Q.coeff 0)| = ι |Q.coeff 0| := by
                  rcases le_total 0 (Q.coeff 0) with h | h
                  · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h)]; rfl
                  · rw [abs_of_nonpos h, abs_of_nonpos (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h),
                      emb_neg hM hN ι]; rfl
                linarith
              · -- `expPDerivRing 1 0 Q ≠ 0` and `(yDegrees _).card ≤ c`, so by `ihc`, `ev1 (expPDeriv Q_N) u ∉ m_V`!
                have hnot := ihc (expPDerivRing 1 0 Q) hQ'_card hQ'_zero
                push Not at hnot
                have hmap_pd : MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing 1 0 Q) =
                    expPDerivRing 1 0 (MvPolynomial.map (embRingHom hM hN ι) Q) := by
                  simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
                rw [hmap_pd] at hnot
                exact hnewton Q hQ_ne hQinf hnot
          | succ d ihd =>
              intro Q hcard h0mem hdeg hQinf
              by_cases hle : (yCoeff Q 0).natDegree ≤ d
              · exact ihd Q hcard h0mem hle hQinf
              · have hQ_ne : Q ≠ 0 := by
                  intro h0; subst h0
                  exact mem_yDegrees.mp h0mem (by simp [yCoeff])
                have hdeg_eq : (yCoeff Q 0).natDegree = d + 1 := by omega
                have hQ'_0 : yCoeff (expPDerivRing 1 0 Q) 0 = (yCoeff Q 0).derivative := by
                  rw [yCoeff_expPDeriv, Nat.cast_zero, map_zero, zero_mul, add_zero]
                have hQ'_0_ne : yCoeff (expPDerivRing 1 0 Q) 0 ≠ 0 := by
                  rw [hQ'_0]; intro h0; have := Polynomial.derivative_eq_zero.mp h0; omega
                have hQ'_0_mem : 0 ∈ yDegrees (expPDerivRing 1 0 Q) := mem_yDegrees.mpr hQ'_0_ne
                have hQ'_card : (yDegrees (expPDerivRing 1 0 Q)).card ≤ c + 1 := by
                  refine le_trans (Finset.card_le_card fun j hj => ?_) hcard
                  rw [mem_yDegrees, yCoeff_expPDeriv] at hj
                  rw [mem_yDegrees]; intro h0
                  rw [h0, Polynomial.derivative_zero, mul_zero, add_zero] at hj
                  exact hj rfl
                have hQ'_deg : (yCoeff (expPDerivRing 1 0 Q) 0).natDegree ≤ d := by
                  rw [hQ'_0]
                  have := Polynomial.natDegree_derivative_lt (by omega : (yCoeff Q 0).natDegree ≠ 0)
                  omega
                have hnot := ihd (expPDerivRing 1 0 Q) hQ'_card hQ'_0_mem hQ'_deg
                push Not at hnot
                have hmap_pd : MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing 1 0 Q) =
                    expPDerivRing 1 0 (MvPolynomial.map (embRingHom hM hN ι) Q) := by
                  simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
                rw [hmap_pd] at hnot
                exact hnewton Q hQ_ne hQinf hnot
        -- Shift `P` down by `k := (yDegrees P).min' _` so `0 ∈ yDegrees Q`, then apply `hinner`!
        intro P hcard hP_ne hPinf
        have hne := yDegrees_nonempty_of_ne_zero hP_ne
        let k : ℕ := (yDegrees P).min' hne
        have hk_mem : k ∈ yDegrees P := Finset.min'_mem _ hne
        have hk_le : ∀ α ∈ P.support, k ≤ α 1 := fun α hα => by
          apply Finset.min'_le
          rw [mem_yDegrees]; intro h0
          have hc := congr_arg (fun p : Polynomial M => p.coeff (α 0)) h0
          rw [Polynomial.coeff_zero, coeff_yCoeff] at hc
          have heq : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by ext i; fin_cases i <;> rfl
          rw [heq] at hc; exact MvPolynomial.mem_support_iff.mp hα hc
        obtain ⟨Q, hQy, hQev⟩ := hshift_down P k hk_le
        have hQ0_mem : 0 ∈ yDegrees Q := by
          rw [mem_yDegrees, hQy 0, zero_add]; exact mem_yDegrees.mp hk_mem
        have hQ_card : (yDegrees Q).card ≤ c + 1 := by
          have hinj : (yDegrees Q).image (· + k) ⊆ yDegrees P := by
            intro j hj
            obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
            rw [mem_yDegrees] at hj' ⊢
            rwa [← hQy j']
          have h1 : (yDegrees Q).card = ((yDegrees Q).image (· + k)).card :=
            (Finset.card_image_of_injective _ (fun a b h => by omega)).symm
          rw [h1]; exact le_trans (Finset.card_le_card hinj) hcard
        have hQinf : ∀ m : M, 0 < m → |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) Q) u| < ι m := by
          intro m hm
          have hlo : ι (mExp (M := M) (-Rm)) ^ k ≤ (mExp u) ^ k := by
            have h1 : mExp (M := N) (ι (-Rm)) ≤ mExp u := mExp_mono hN (by
              rw [emb_neg hM hN ι]; exact (abs_le.mp hRm).1)
            rw [← emb_exp ι (-Rm)] at h1
            exact pow_le_pow_left₀ (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt (mw_exp_pos hM _))) h1 k
          have h1 := hPinf (m * (mExp (M := M) (-Rm)) ^ k)
            (mul_pos hm (pow_pos (mw_exp_pos hM _) k))
          rw [hQev u, abs_mul, abs_of_pos (pow_pos (mw_exp_pos hN u) k)] at h1
          have hemb : ι (m * (mExp (M := M) (-Rm)) ^ k) = ι m * (ι (mExp (M := M) (-Rm))) ^ k := by
            change embRingHom hM hN ι _ = _
            rw [map_mul, map_pow]; rfl
          rw [hemb] at h1
          have hpos_m : (0 : N) < ι (mExp (M := M) (-Rm)) ^ k :=
            pow_pos (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι (mw_exp_pos hM _)) k
          have h2 : (ι (mExp (M := M) (-Rm))) ^ k * |ev1 hN (MvPolynomial.map (embRingHom hM hN ι) Q) u| <
              (ι (mExp (M := M) (-Rm))) ^ k * ι m := by
            have h3 := mul_le_mul_of_nonneg_right hlo (abs_nonneg (ev1 hN (MvPolynomial.map (embRingHom hM hN ι) Q) u))
            linarith
          exact lt_of_mul_lt_mul_left h2 (le_of_lt hpos_m)
        exact hinner (yCoeff Q 0).natDegree Q hQ_card hQ0_mem (le_refl _) hQinf
  intro P hP_ne
  exact hmain (yDegrees P).card P (le_refl _) hP_ne

end ResTrans

end FODecide.RealExp
