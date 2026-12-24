module

public import NotWrong.Tactics.Procedures.RealExpBounded
public import NotWrong.Tactics.Procedures.RealExpLinDep
public import NotWrong.Tactics.Procedures.RealExpInfinitesimal
public import NotWrong.Tactics.Procedures.RealExpRCF

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Unconditional Boundedness of 2D Khovanskii Points (`khovanskii_bounded_dim2`)

This module proves unconditionally that for any embedding `ι : M ↪[ringUnaryLang] N` of models
of `mwAxioms`, every 2-dimensional Khovanskii point `bstar : Fin 2 → N` over `M` lies in
`(convexHullSubring hM hN ι)^2`.

The proof combines:
- `khovanskii_reduce_linDep` (`RealExpLinDep`) and `khovanskii_bounded_dim1` (`RealExpTrdeg`)
  when `bstar 0, bstar 1` are `ℚ`-linearly dependent mod `M`;
- `khovanskii_not_all_unbounded` (`RealExpBounded`) to obtain a nontrivial `ℚ`-linear combination
  in `V = convexHullSubring hM hN ι`, followed by a `GL_2(ℚ)` change of coordinates so that
  `zstar 0 ∉ V` and `zstar 1 ∈ V`;
- Direct transcendence-degree-3 witnesses contradicting `khovanskii_trdeg_le` (`≤ 2`):
  - `{zstar 1, zstar 0, exp(zstar 0)}` when `res(zstar 1) ∉ M`;
  - `{zstar 0, ε, exp(ε)}` (via `exp_infinitesimal_transcendental` over `M(zstar 0)`) when
    `zstar 1 = ι c + ε` and `ε` is infinitesimal wrt `M(zstar 0)`;
  - `{ε, exp(ε), exp(zstar 0)}` (via `exp_infinitesimal_lower_bound` over `M`) when
    `zstar 1 = ι c + ε` and `ε` is not infinitesimal wrt `M(zstar 0)`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section KhovanskiiDim2

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Helper: in any `N ⊨ mwAxioms`, `mExp x > x ^ k / k!` for `x ≥ 0`, hence for `ω ∉ V`
and any `c ∈ M_{>0}` and `k : ℕ`, `c * |ω| ^ k < mExp |ω|`. -/
private lemma exp_abs_gt_const_mul_pow (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) (ω : N) (c : M) (k : ℕ) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    ω ∉ convexHullSubring hM hN ι → 0 < c →
    ι c * |ω| ^ k < mExp |ω| := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hω_notV hc_pos
  have hω_gt : ∀ m : M, ι m < |ω| := fun m => by
    by_contra hle; push Not at hle
    exact hω_notV ⟨m, hle⟩
  have hω_pos : 0 < |ω| := by
    have h0 := hω_gt 0
    rwa [emb_zero hM hN ι] at h0
  -- From `mw_exp_ge_pow_div_factorial`: `|ω|^{k+1} / (k+1)! ≤ mExp |ω|`!
  -- Wait: prove `x ^ d / d! ≤ mExp x` for `x ≥ 0` directly from `mExp (x / d) ≥ 1 + x / d`!
  have hexp_pow : ∀ (d : ℕ) (x : N), 0 ≤ x → (x / ((d + 1 : ℕ) : N)) ^ (d + 1) ≤ mExp x := by
    intro d x hx
    have hd_pos : (0 : N) < ((d + 1 : ℕ) : N) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have h1 : 1 + x / ((d + 1 : ℕ) : N) ≤ mExp (x / ((d + 1 : ℕ) : N)) :=
      mw_exp_ge hN _
    have h2 : x / ((d + 1 : ℕ) : N) ≤ mExp (x / ((d + 1 : ℕ) : N)) := by linarith
    have hnn : 0 ≤ x / ((d + 1 : ℕ) : N) := div_nonneg hx (le_of_lt hd_pos)
    have h3 : (x / ((d + 1 : ℕ) : N)) ^ (d + 1) ≤ (mExp (x / ((d + 1 : ℕ) : N))) ^ (d + 1) :=
      pow_le_pow_left₀ hnn h2 (d + 1)
    have h4 : (mExp (x / ((d + 1 : ℕ) : N))) ^ (d + 1) = mExp x := by
      have hmul : ∀ (m : ℕ) (t : N), (mExp t) ^ m = mExp ((m : N) * t) := fun m t =>
        (mw_exp_nsmul hN m t).symm
      rw [hmul, mul_div_cancel₀ _ (ne_of_gt hd_pos)]
    exact h4 ▸ h3
  have hbound := hexp_pow k |ω| (le_of_lt hω_pos)
  rw [div_pow] at hbound
  have hden_pos : (0 : N) < (((k + 1 : ℕ) : N) ^ (k + 1)) :=
    pow_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (k + 1)
  let B : M := c * (((k + 1 : ℕ) : M) ^ (k + 1))
  have hω_gtB : ι B < |ω| := hω_gt B
  have hιB : ι B = ι c * (((k + 1 : ℕ) : N) ^ (k + 1)) := by
    dsimp only [B]
    have h1 := emb_mul hM hN ι c (((k + 1 : ℕ) : M) ^ (k + 1))
    have h2 : ι (((k + 1 : ℕ) : M) ^ (k + 1)) = ((k + 1 : ℕ) : N) ^ (k + 1) := by
      change (embRingHom hM hN ι) (((k + 1 : ℕ) : M) ^ (k + 1)) = _
      rw [map_pow, map_natCast]
    rw [h1, h2]
  rw [hιB] at hω_gtB
  have hpow_pos : 0 < |ω| ^ k := pow_pos hω_pos k
  have hlt1 : ι c * (((k + 1 : ℕ) : N) ^ (k + 1)) * |ω| ^ k < |ω| ^ (k + 1) := by
    have h1 := mul_lt_mul_of_pos_right hω_gtB hpow_pos
    rwa [← pow_succ'] at h1
  have hlt2 : ι c * |ω| ^ k < |ω| ^ (k + 1) / (((k + 1 : ℕ) : N) ^ (k + 1)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  exact lt_of_lt_of_le hlt2 hbound

/-- Helper: if `K : Subfield N` and every nonzero element `a ∈ K` satisfies
`∃ (c : M) (d : ℕ), 0 < c ∧ ι c / |ω| ^ d ≤ |a| ∧ |a| ≤ ι c⁻¹ * |ω| ^ d` (in fact just
`∀ a : K, a ≠ 0 → ∃ c : M, ∃ d : ℕ, 0 < c ∧ |a.1| ≤ ι c * |ω| ^ d`),
and `ω ∉ V`, then `mExp ω` is transcendental over `K`! -/
private lemma mExp_transcendental_of_poly_bounded (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) (ω : N) (hω_notV : ω ∉ convexHullSubring hM hN ι)
    (K : letI := mwField hN; Subfield N) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    (∀ a : K, a ≠ 0 → ∃ (c : M) (d : ℕ), 0 < c ∧ |a.1| ≤ ι c * |ω| ^ d) →
    ∀ P : Polynomial K, P ≠ 0 → Polynomial.aeval (mExp (M := N) ω) P ≠ 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hK_bound P hP_ne hP0
  have hω_gt : ∀ m : M, ι m < |ω| := fun m => by
    by_contra hle; push Not at hle; exact hω_notV ⟨m, hle⟩
  have hω_ge1 : 1 ≤ |ω| := by
    have := hω_gt 1; rw [emb_one hM hN ι] at this; exact le_of_lt this
  -- Replace `ω` by `-ω` if `ω < 0`, using `mExp (-ω) = (mExp ω)⁻¹` and reversing `P`!
  -- Even simpler: work directly with `t := mExp |ω| > 1`!
  -- If `ω ≥ 0`, `mExp ω = t`; if `ω < 0`, `mExp ω = t⁻¹` and `t ^ deg * P(t⁻¹) = 0`!
  have hno_root_t : ∀ (Q : Polynomial K), Q ≠ 0 → Polynomial.aeval (mExp (M := N) |ω|) Q ≠ 0 := by
    intro Q hQ_ne hQ0
    let deg := Q.natDegree
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    -- Divide `Q` by `Q.leadingCoeff` so it is monic: `Q' := C (lc⁻¹) * Q`!
    let Q' : Polynomial K := Polynomial.C (Q.leadingCoeff)⁻¹ * Q
    have hQ'_0 : Polynomial.aeval (mExp |ω|) Q' = 0 := by
      simp [Q', hQ0]
    have hQ'_deg : Q'.natDegree = deg := by
      dsimp only [Q', deg]
      exact Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
    have hQ'_lc : Q'.coeff deg = 1 := by
      dsimp only [Q', deg]
      rw [Polynomial.coeff_C_mul]
      exact inv_mul_cancel₀ hlc_ne
    cases hdeg : deg with
    | zero =>
        have h1 : Q' = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (hQ'_deg.trans hdeg)]
          have h0 : Q'.coeff 0 = 1 := hdeg ▸ hQ'_lc
          rw [h0, map_one]
        rw [h1, map_one] at hQ'_0
        exact one_ne_zero hQ'_0
    | succ m =>
        -- `t^(m+1) = - ∑_{k < m+1} Q'.coeff k * t^k`, so `t ≤ ∑_{k < m+1} |Q'.coeff k|`!
        have hev : (mExp |ω|) ^ (m + 1) +
            ∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k = 0 := by
          rw [Polynomial.aeval_def,
            Polynomial.eval₂_eq_sum_range' (f := algebraMap (↥K) N) (x := mExp |ω|) (p := Q')
              (n := m + 2) (by rw [hQ'_deg, hdeg]; omega)] at hQ'_0
          rw [Finset.sum_range_succ, add_comm] at hQ'_0
          have htop : (algebraMap (↥K) N) (Q'.coeff (m + 1)) = 1 := by
            change (Q'.coeff (m + 1)).1 = 1
            rw [← hdeg, hQ'_lc]; rfl
          rw [htop, one_mul] at hQ'_0
          exact hQ'_0
        have ht_ge1 : (1 : N) ≤ mExp |ω| := by
          have := mw_exp_ge hN |ω|
          linarith [abs_nonneg ω]
        have ht_pos : 0 < mExp |ω| := mw_exp_pos hN |ω|
        -- Bound each `|(Q'.coeff k).1| ≤ ι (ck k) * |ω| ^ (dk k)`!
        have hcoeff_bd : ∀ k : ℕ, ∃ (c : M) (d : ℕ), 0 < c ∧ |(Q'.coeff k).1| ≤ ι c * |ω| ^ d := fun k => by
          by_cases hk : Q'.coeff k = 0
          · refine ⟨1, 0, zero_lt_one, ?_⟩
            rw [hk]; simp [emb_one hM hN ι]
          · exact hK_bound (Q'.coeff k) hk
        choose ck dk hck_pos hck_le using hcoeff_bd
        let dmax : ℕ := (Finset.range (m + 1)).sup dk
        let Csum : M := 1 + ∑ k ∈ Finset.range (m + 1), ck k
        have hCsum_pos : 0 < Csum := by
          have hnn : 0 ≤ ∑ k ∈ Finset.range (m + 1), ck k :=
            Finset.sum_nonneg fun k _ => le_of_lt (hck_pos k)
          dsimp only [Csum]; linarith
        have hsum_le : |∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k| ≤
            ι Csum * |ω| ^ dmax * (mExp |ω|) ^ m := by
          calc |∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k|
              ≤ ∑ k ∈ Finset.range (m + 1), |(Q'.coeff k).1 * (mExp |ω|) ^ k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ Finset.range (m + 1), |(Q'.coeff k).1| * (mExp |ω|) ^ k :=
                Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow, abs_of_pos ht_pos]
            _ ≤ ∑ k ∈ Finset.range (m + 1), (ι (ck k) * |ω| ^ dmax) * (mExp |ω|) ^ m := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hdk : dk k ≤ dmax := Finset.le_sup hk
                have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
                have hc1 : |(Q'.coeff k).1| ≤ ι (ck k) * |ω| ^ dmax :=
                  le_trans (hck_le k) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hω_ge1 hdk)
                    (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt (hck_pos k))))
                have hc2 : (mExp |ω|) ^ k ≤ (mExp |ω|) ^ m := pow_le_pow_right₀ ht_ge1 hkm
                exact mul_le_mul hc1 hc2 (pow_nonneg (le_of_lt ht_pos) k)
                  (mul_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt (hck_pos k)))
                    (pow_nonneg (le_trans zero_le_one hω_ge1) dmax))
            _ = (∑ k ∈ Finset.range (m + 1), ι (ck k)) * |ω| ^ dmax * (mExp |ω|) ^ m := by
                rw [Finset.sum_mul, Finset.sum_mul]
            _ ≤ ι Csum * |ω| ^ dmax * (mExp |ω|) ^ m := by
                have hsum_emb : ∑ k ∈ Finset.range (m + 1), ι (ck k) =
                    ι (∑ k ∈ Finset.range (m + 1), ck k) := by
                  change ∑ k ∈ Finset.range (m + 1), (embRingHom hM hN ι) (ck k) =
                    (embRingHom hM hN ι) (∑ k ∈ Finset.range (m + 1), ck k)
                  exact (map_sum (embRingHom hM hN ι) _ _).symm
                have hle_C : ∑ k ∈ Finset.range (m + 1), ι (ck k) ≤ ι Csum := by
                  rw [hsum_emb]
                  exact emb_le hM hN ι (by dsimp [Csum]; linarith)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle_C (pow_nonneg (le_trans zero_le_one hω_ge1) dmax))
                  (pow_nonneg (le_of_lt ht_pos) m)
        have htm_le : (mExp |ω|) ^ (m + 1) ≤ ι Csum * |ω| ^ dmax * (mExp |ω|) ^ m := by
          have heq : (mExp |ω|) ^ (m + 1) =
              -(∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k) := by linarith
          have habs : (mExp |ω|) ^ (m + 1) =
              |∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k| := by
            have hneg : |∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k| =
                |-(∑ k ∈ Finset.range (m + 1), (Q'.coeff k).1 * (mExp |ω|) ^ k)| := (abs_neg _).symm
            rw [hneg, ← heq, abs_of_pos (pow_pos ht_pos (m + 1))]
          rw [habs]; exact hsum_le
        rw [pow_succ] at htm_le
        have htm_pos : 0 < (mExp |ω|) ^ m := pow_pos ht_pos m
        have ht_le : mExp |ω| ≤ ι Csum * |ω| ^ dmax := by nlinarith
        have ht_gt := exp_abs_gt_const_mul_pow hM hN ι ω Csum dmax hω_notV hCsum_pos
        linarith
  rcases le_total 0 ω with hω_nn | hω_np
  · rw [abs_of_nonneg hω_nn] at hno_root_t
    exact hno_root_t P hP_ne hP0
  · -- `ω ≤ 0`, so `mExp |ω| = (mExp ω)⁻¹`, and `P.reverse` vanishes at `mExp |ω|`!
    have hexp_inv : mExp |ω| = (mExp ω)⁻¹ := by
      rw [abs_of_nonpos hω_np]
      exact mw_exp_neg hN ω
    let Q : Polynomial K := ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial (P.natDegree - k) (P.coeff k)
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : Polynomial K => f.coeff 0) h0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [Q] at hc
      rw [← Polynomial.lcoeff_apply (R := K), map_sum] at hc
      rw [Finset.sum_eq_single P.natDegree] at hc
      · rw [Polynomial.lcoeff_apply, Nat.sub_self, Polynomial.coeff_monomial_same] at hc
        exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hc
      · intro k hk hkne
        have hlt : k < P.natDegree := by have := Finset.mem_range.mp hk; omega
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    have hQ0 : Polynomial.aeval (mExp |ω|) Q = 0 := by
      dsimp only [Q]
      rw [map_sum]
      have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
          Polynomial.aeval (mExp |ω|) (Polynomial.monomial (P.natDegree - k) (P.coeff k)) =
          (P.coeff k).1 * (mExp ω) ^ k * (mExp |ω|) ^ P.natDegree := by
        intro k hk
        have hle : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.aeval_monomial]
        change (P.coeff k).1 * (mExp |ω|) ^ (P.natDegree - k) = _
        have hprod : (mExp ω) ^ k * (mExp |ω|) ^ P.natDegree = (mExp |ω|) ^ (P.natDegree - k) := by
          have hne : mExp ω ≠ 0 := ne_of_gt (mw_exp_pos hN ω)
          rw [hexp_inv, inv_pow, ← Nat.add_sub_of_le hle, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero k hne), one_mul, inv_pow, add_tsub_cancel_left]
        rw [mul_assoc, hprod]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hP0' : ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).1 * (mExp ω) ^ k = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hP0
        exact hP0
      rw [hP0', zero_mul]
    exact hno_root_t Q hQ_ne hQ0

/-- **2D Linear Change of Coordinates** for Khovanskii points:
if `(bstar 0, bstar 1)` is a 2D Khovanskii point over `M` and `q 0 * bstar 0 + q 1 * bstar 1 ∈ V`
with `q ≠ 0` (`q : Fin 2 → ℚ`), then there exists a 2D Khovanskii point `zstar : Fin 2 → N`
over `M` such that `zstar 1 ∈ V` and `bstar 0, bstar 1 ∈ span_ℚ(zstar 0, zstar 1)`! -/
private lemma khovanskii_dim2_align_bounded (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N)
    (bstar : Fin 2 → N)
    (Q : letI := mwField hM; Fin 2 → MvPolynomial (Fin (2 + 2)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) 2
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    (∃ q : Fin 2 → ℚ, q ≠ 0 ∧
      (q 0 : N) * bstar 0 + (q 1 : N) * bstar 1 ∈ convexHullSubring hM hN ι) →
    ∃ (zstar : Fin 2 → N) (Q' : Fin 2 → MvPolynomial (Fin (2 + 2)) M),
      (∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) 2
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) zstar).det ≠ 0 ∧
      zstar 1 ∈ convexHullSubring hM hN ι ∧
      (zstar 0 ∈ convexHullSubring hM hN ι → ∀ i : Fin 2, bstar i ∈ convexHullSubring hM hN ι) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet ⟨q, hq_ne, hqV⟩
  -- Helper: swapping coordinates `(bstar 0, bstar 1) ↦ (bstar 1, bstar 0)` preserves Khovanskii!
  have hswap : ∀ (x : Fin 2 → N) (P : Fin 2 → MvPolynomial (Fin (2 + 2)) M),
      (∀ i, aeval (expLiftRing (mExp (M := N)) 2 x) (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) →
      (expSysJacRing (mExp (M := N)) 2 (fun i => MvPolynomial.map (embRingHom hM hN ι) (P i)) x).det ≠ 0 →
      ∃ P' : Fin 2 → MvPolynomial (Fin (2 + 2)) M,
        (∀ i, aeval (expLiftRing (mExp (M := N)) 2 ![x 1, x 0])
          (MvPolynomial.map (embRingHom hM hN ι) (P' i)) = 0) ∧
        (expSysJacRing (mExp (M := N)) 2 (fun i => MvPolynomial.map (embRingHom hM hN ι) (P' i))
          ![x 1, x 0]).det ≠ 0 := by
    intro x P hP0 hPJ
    let σ : Equiv.Perm (Fin (2 + 2)) :=
      { toFun := fun k => match k.1 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
        invFun := fun k => match k.1 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun k => by fin_cases k <;> rfl }
    let P' : Fin 2 → MvPolynomial (Fin (2 + 2)) M := fun i => MvPolynomial.rename σ (P i)
    have hlift : expLiftRing (mExp (M := N)) 2 ![x 1, x 0] ∘ σ = expLiftRing (mExp (M := N)) 2 x := by
      funext k; fin_cases k <;> rfl
    refine ⟨P', fun i => ?_, ?_⟩
    · dsimp only [P']
      rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename, hlift]
      exact hP0 i
    · -- `expSysJacRing` at `![x 1, x 0]` has columns swapped, so `det = -det ≠ 0`!
      have hcol : ∀ i : Fin 2,
          expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (P' k)) ![x 1, x 0] i 0 =
          expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (P k)) x i 1 ∧
          expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (P' k)) ![x 1, x 0] i 1 =
          expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (P k)) x i 0 := by
        intro i
        have hpderiv_ren : ∀ (k : Fin (2 + 2)) (f : MvPolynomial (Fin (2 + 2)) N),
            MvPolynomial.pderiv (σ k) (MvPolynomial.rename σ f) =
              MvPolynomial.rename σ (MvPolynomial.pderiv k f) := fun k f => by
          induction f using MvPolynomial.induction_on with
          | C c => simp
          | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | mul_X f₁ j ih₁ =>
              simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul,
                MvPolynomial.pderiv_X, ih₁]
              by_cases hjk : j = k
              · subst hjk; simp
              · have hσne : σ j ≠ σ k := fun h => hjk (σ.injective h)
                simp [hjk, hσne]
        constructor
        · simp only [expSysJacRing, expPDerivRing, P', MvPolynomial.map_rename, map_add, map_mul,
            MvPolynomial.aeval_X, Matrix.of_apply]
          have h0 : (Fin.castAdd 2 (0 : Fin 2)) = σ (Fin.castAdd 2 (1 : Fin 2)) := rfl
          have h2 : (Fin.natAdd 2 (0 : Fin 2)) = σ (Fin.natAdd 2 (1 : Fin 2)) := rfl
          rw [h0, h2, hpderiv_ren, hpderiv_ren, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hlift]
          rfl
        · simp only [expSysJacRing, expPDerivRing, P', MvPolynomial.map_rename, map_add, map_mul,
            MvPolynomial.aeval_X, Matrix.of_apply]
          have h1 : (Fin.castAdd 2 (1 : Fin 2)) = σ (Fin.castAdd 2 (0 : Fin 2)) := rfl
          have h3 : (Fin.natAdd 2 (1 : Fin 2)) = σ (Fin.natAdd 2 (0 : Fin 2)) := rfl
          rw [h1, h3, hpderiv_ren, hpderiv_ren, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hlift]
          rfl
      rw [Matrix.det_fin_two] at hPJ ⊢
      have h0 := hcol 0; have h1 := hcol 1
      rw [h0.1, h0.2, h1.1, h1.2]
      intro h0'; exact hPJ (by linear_combination -h0')
  -- Now reduce WLOG to `q 1 ≠ 0` (by swapping if `q 1 = 0`, in which case `q 0 ≠ 0` so `bstar 0 ∈ V`!)
  by_cases hq1 : q 1 = 0
  · have hq0 : q 0 ≠ 0 := by
      intro h0; apply hq_ne; ext i; fin_cases i <;> assumption
    have hb0V : bstar 0 ∈ convexHullSubring hM hN ι := by
      rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hqV
      have hinv : ((q 0 : N)⁻¹) ∈ convexHullSubring hM hN ι := by
        have hq0_inv : ((q 0 : N)⁻¹) = embRingHom hM hN ι ((q 0 : M)⁻¹) := by
          rw [map_inv₀, map_ratCast]
        rw [hq0_inv]; exact emb_mem_convexHull hM hN ι _
      have hprod := (convexHullSubring hM hN ι).mul_mem hinv hqV
      have hcancel : ((q 0 : N)⁻¹) * ((q 0 : N) * bstar 0) = bstar 0 := by
        have hq0_N : (q 0 : N) ≠ 0 := Rat.cast_ne_zero.mpr hq0
        rw [← mul_assoc, inv_mul_cancel₀ hq0_N, one_mul]
      rwa [hcancel] at hprod
    obtain ⟨Q', hQ'0, hQ'J⟩ := hswap bstar Q hQ0 hJdet
    refine ⟨![bstar 1, bstar 0], Q', hQ'0, hQ'J, hb0V, fun hb1V i => ?_⟩
    fin_cases i
    · exact hb0V
    · exact hb1V
  · -- `q 1 ≠ 0`: set `r := q 0 / q 1 = num / den` (`den ≥ 1`), `zstar 0 := bstar 0 / den`,
    -- `zstar 1 := (num : N) * zstar 0 + bstar 1 ∈ V`!
    -- Then `bstar 0 = den * zstar 0` and `bstar 1 = zstar 1 - num * zstar 0`!
    let r : ℚ := q 0 / q 1
    let den : ℕ := r.den
    let num : ℤ := r.num
    have hden_pos : 0 < den := r.pos
    have hden_ne_N : (den : N) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
    have hr_eq : (r : N) = (num : N) / (den : N) := by
      exact_mod_cast (Rat.num_div_den r).symm
    let z0 : N := bstar 0 / (den : N)
    let z1 : N := (num : N) * z0 + bstar 1
    let zstar : Fin 2 → N := ![z0, z1]
    have hb0_eq : bstar 0 = (den : N) * z0 := by
      dsimp only [z0]; exact (mul_div_cancel₀ _ hden_ne_N).symm
    have hb1_eq : bstar 1 = z1 - (num : N) * z0 := by
      dsimp only [z1]; ring
    have hz1V : z1 ∈ convexHullSubring hM hN ι := by
      have h1 : (q 1 : N)⁻¹ * ((q 0 : N) * bstar 0 + (q 1 : N) * bstar 1) = z1 := by
        have hq1_ne_N : (q 1 : N) ≠ 0 := Rat.cast_ne_zero.mpr hq1
        have hr_val : (q 1 : N)⁻¹ * (q 0 : N) = (num : N) / (den : N) := by
          rw [← hr_eq, ← div_eq_inv_mul, ← Rat.cast_div]
        calc (q 1 : N)⁻¹ * ((q 0 : N) * bstar 0 + (q 1 : N) * bstar 1)
            = ((q 1 : N)⁻¹ * (q 0 : N)) * bstar 0 + ((q 1 : N)⁻¹ * (q 1 : N)) * bstar 1 := by ring
          _ = ((num : N) / (den : N)) * bstar 0 + 1 * bstar 1 := by rw [hr_val, inv_mul_cancel₀ hq1_ne_N]
          _ = (num : N) * (bstar 0 / (den : N)) + bstar 1 := by ring
          _ = z1 := rfl
      rw [← h1]
      have hinv : ((q 1 : N)⁻¹) ∈ convexHullSubring hM hN ι := by
        have hq1_inv : ((q 1 : N)⁻¹) = embRingHom hM hN ι ((q 1 : M)⁻¹) := by
          rw [map_inv₀, map_ratCast]
        rw [hq1_inv]; exact emb_mem_convexHull hM hN ι _
      exact (convexHullSubring hM hN ι).mul_mem hinv hqV
    -- Build the transformed system `Q'` at `zstar = ![z0, z1]`!
    -- `exp(b0) = (exp z0)^den`, `exp(b1) = exp(z1) * (exp z0)^(-num)`!
    -- Multiply `Q_i` by `(Y_0)^K` where `K := (Q i).totalDegree * num.natAbs` so all exponents are `≥ 0`!
    let Kdeg : Fin 2 → ℕ := fun i => (Q i).totalDegree * num.natAbs
    let subMon : ∀ (i : Fin 2) (α : Fin (2 + 2) →₀ ℕ), MvPolynomial (Fin (2 + 2)) M := fun i α =>
      MvPolynomial.C ((Q i).coeff α) *
        ((den : MvPolynomial (Fin (2 + 2)) M) * MvPolynomial.X 0) ^ (α 0) *
        (MvPolynomial.X 1 - (num : MvPolynomial (Fin (2 + 2)) M) * MvPolynomial.X 0) ^ (α 1) *
        (MvPolynomial.X 2) ^ (den * α 2 + (Kdeg i : ℤ).toNat) -- wait: compute exact exponent cleanly!
    -- Actually: let `e0 (i : Fin 2) (α : Fin (2 + 2) →₀ ℕ) : ℕ := (den * α 2 + Kdeg i - num * α 3)`!
    -- More cleanly: write `num = pos - neg` (`num ≥ 0` vs `num < 0`) so `e0 : ℕ` is a plain `ℕ`!
    let eY0 : Fin 2 → (Fin (2 + 2) →₀ ℕ) → ℕ := fun i α =>
      if 0 ≤ num then den * α 2 + Kdeg i - num.natAbs * α 3
      else den * α 2 + Kdeg i + num.natAbs * α 3
    let Q' : Fin 2 → MvPolynomial (Fin (2 + 2)) M := fun i =>
      ∑ α ∈ (Q i).support,
        MvPolynomial.C ((Q i).coeff α) *
        ((den : MvPolynomial (Fin (2 + 2)) M) * MvPolynomial.X 0) ^ (α 0) *
        (MvPolynomial.X 1 - (num : MvPolynomial (Fin (2 + 2)) M) * MvPolynomial.X 0) ^ (α 1) *
        (MvPolynomial.X 2) ^ (eY0 i α) *
        (MvPolynomial.X 3) ^ (α 3)
    -- Prove the universal evaluation identity for ANY `x : Fin 2 → N`!
    -- Let `T(x) := ![den * x 0, x 1 - num * x 0]`, then:
    -- `Q'_i(x, e^x) = (e^{x 0})^{Kdeg i} * Q_i(T(x), e^{T(x)})`!
    have hev_id : ∀ (i : Fin 2) (x : Fin 2 → N),
        aeval (expLiftRing (mExp (M := N)) 2 x) (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) =
        (mExp (x 0)) ^ (Kdeg i) *
          aeval (expLiftRing (mExp (M := N)) 2 ![(den : N) * x 0, x 1 - (num : N) * x 0])
            (MvPolynomial.map (embRingHom hM hN ι) (Q i)) := by
      intro i x
      have hexp_add : ∀ a b : N, mExp (a + b) = mExp a * mExp b := fun a b => m_exp_add hN a b
      have hexp_int : ∀ (k : ℤ) (t : N), mExp ((k : N) * t) = (mExp t) ^ k := fun k t =>
        mw_exp_zsmul hN k t
      have hexp_nat : ∀ (m : ℕ) (t : N), mExp ((m : N) * t) = (mExp t) ^ m := fun m t =>
        mw_exp_nsmul hN m t
      have hexp0 : mExp ((den : N) * x 0) = (mExp (x 0)) ^ den := hexp_nat den (x 0)
      have hexp1 : mExp (x 1 - (num : N) * x 0) = mExp (x 1) * (mExp (x 0)) ^ (-num) := by
        rw [sub_eq_add_neg, hexp_add, show -((num : N) * x 0) = ((-num : ℤ) : N) * x 0 by push_cast; ring,
          hexp_int (-num) (x 0)]
      dsimp only [Q']
      rw [map_sum, map_sum]
      conv_rhs =>
        rw [MvPolynomial.as_sum (Q i), map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hα3_le : α 3 ≤ (Q i).totalDegree := by
        have hle := MvPolynomial.le_totalDegree hα
        have h3 : α 3 ≤ Finsupp.sum α (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 3)
        exact le_trans h3 hle
      have hK_ge : num.natAbs * α 3 ≤ Kdeg i := by
        dsimp only [Kdeg]; rw [mul_comm]; exact Nat.mul_le_mul_right _ hα3_le
      simp only [map_mul, map_pow, map_sub, map_natCast, map_intCast, MvPolynomial.map_C,
        MvPolynomial.map_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.map_monomial,
        MvPolynomial.aeval_monomial]
      rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four]
      simp only [expLiftRing, show (0 : Fin (2 + 2)).1 < 2 by decide, show (1 : Fin (2 + 2)).1 < 2 by decide,
        show ¬((2 : Fin (2 + 2)).1 < 2) by decide, show ¬((3 : Fin (2 + 2)).1 < 2) by decide, ↓reduceDIte]
      change (embRingHom hM hN ι) ((Q i).coeff α) * ((den : N) * x 0) ^ α 0 *
          (x 1 - (num : N) * x 0) ^ α 1 * (mExp (x 0)) ^ (eY0 i α) * (mExp (x 1)) ^ α 3 =
        (mExp (x 0)) ^ (Kdeg i) * ((embRingHom hM hN ι) ((Q i).coeff α) *
          (((den : N) * x 0) ^ α 0 * (x 1 - (num : N) * x 0) ^ α 1 *
            (mExp ((den : N) * x 0)) ^ α 2 * (mExp (x 1 - (num : N) * x 0)) ^ α 3))
      rw [hexp0, hexp1, mul_pow (mExp (x 1)) ((mExp (x 0)) ^ (-num)) (α 3), ← pow_mul,
        ← zpow_natCast (mExp (x 0)) (eY0 i α), ← zpow_natCast (mExp (x 0)) (Kdeg i),
        ← zpow_natCast (mExp (x 0)) (den * α 2),
        ← zpow_natCast ((mExp (x 0)) ^ (-num)) (α 3), ← _root_.zpow_mul]
      have hne_exp : mExp (x 0) ≠ 0 := ne_of_gt (mw_exp_pos hN (x 0))
      have hzpow_eq : (mExp (x 0)) ^ (eY0 i α : ℤ) =
          (mExp (x 0)) ^ (Kdeg i : ℤ) * (mExp (x 0)) ^ ((den * α 2 : ℕ) : ℤ) *
            (mExp (x 0)) ^ (-num * (α 3 : ℤ)) := by
        rw [← zpow_add₀ hne_exp, ← zpow_add₀ hne_exp]
        congr 1
        dsimp only [eY0]
        split_ifs with hnum
        · have hsub : ((den * α 2 + Kdeg i - num.natAbs * α 3 : ℕ) : ℤ) =
              ((den * α 2 + Kdeg i : ℕ) : ℤ) - ((num.natAbs * α 3 : ℕ) : ℤ) :=
            Nat.cast_sub (by omega)
          rw [hsub]; push_cast; rw [abs_of_nonneg hnum]; ring
        · push_cast; rw [abs_of_neg (by omega)]; ring
      rw [hzpow_eq]; ring
    -- Verify `Q'(zstar, e^{zstar}) = 0`!
    have hQ'0 : ∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 zstar)
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0 := by
      intro i
      rw [hev_id i zstar]
      have hT : ![(den : N) * zstar 0, zstar 1 - (num : N) * zstar 0] = bstar := by
        ext k; fin_cases k
        · exact hb0_eq.symm
        · exact hb1_eq.symm
      rw [hT, hQ0 i, mul_zero]
    -- Verify `det J_{Q'}(zstar) ≠ 0` using the chain rule (product of `det J_Q(bstar)` and `det([[den, 0], [-num, 1]]) = den ≠ 0`)!
    have hQ'J : (expSysJacRing (mExp (M := N)) 2
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) zstar).det ≠ 0 := by
      -- Prove the exact polynomial identity for `expPDerivRing 2 j (Q' i)` at `zstar`!
      -- Differentiating `Q'_i(x) = (e^{x_0})^{Kdeg i} * Q_i(den * x_0, x_1 - num * x_0)` at `zstar`
      -- (where `Q_i(bstar) = 0`):
      -- `∂_{x_0} Q'_i(zstar) = (e^{z_0})^{Kdeg i} * (den * ∂_{x_0} Q_i(bstar) - num * ∂_{x_1} Q_i(bstar))`
      -- `∂_{x_1} Q'_i(zstar) = (e^{z_0})^{Kdeg i} * ∂_{x_1} Q_i(bstar)`!
      -- Use the 1D Taylor bound / derivative uniqueness: for any `F : Fin 2 → N`, `expPDerivRing` is the
      -- unique linear term in `t ↦ Q'_i(zstar + t * e_j)`!
      have hjac_entry : ∀ i : Fin 2,
          expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 =
            (mExp z0) ^ (Kdeg i) *
              ((den : N) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 0 -
               (num : N) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 1) ∧
          expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 1 =
            (mExp z0) ^ (Kdeg i) *
              expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 1 := by
        intro i
        -- Both follow immediately from `expPoly_taylor_bound` along `t ↦ zstar + t * e_j`!
        let Fi : MvPolynomial (Fin (2 + 2)) N := MvPolynomial.map (embRingHom hM hN ι) (Q' i)
        let Gi : MvPolynomial (Fin (2 + 2)) N := MvPolynomial.map (embRingHom hM hN ι) (Q i)
        let RF : N := max |z0| |z1| + 1
        have hRF_nn : 0 ≤ RF := by dsimp [RF]; positivity
        let RG : N := max |bstar 0| |bstar 1| + max (den : N) (|(num : N)| + 1)
        have hRG_nn : 0 ≤ RG := by dsimp [RG]; positivity
        obtain ⟨_, CF, _, hCF_nn, _, hTayF_raw⟩ := expPoly_taylor_bound hN Fi RF hRF_nn
        obtain ⟨_, CG, _, hCG_nn, _, hTayG_raw⟩ := expPoly_taylor_bound hN Gi RG hRG_nn
        have hz_in_RF : ∀ j : Fin 2, |zstar j| ≤ RF := fun j => by
          fin_cases j
          · dsimp [zstar, RF]; linarith [le_max_left |z0| |z1|]
          · dsimp [zstar, RF]; linarith [le_max_right |z0| |z1|]
        have hb_in_RG : ∀ j : Fin 2, |bstar j| ≤ RG := fun j => by
          fin_cases j
          · dsimp [RG]; have : (0 : N) ≤ max (den : N) (|(num : N)| + 1) := by positivity
            linarith [le_max_left |bstar 0| |bstar 1|]
          · dsimp [RG]; have : (0 : N) ≤ max (den : N) (|(num : N)| + 1) := by positivity
            linarith [le_max_right |bstar 0| |bstar 1|]
        let δ_step : N := min (2 : N)⁻¹ (1 / (2 * (max (den : N) (|(num : N)| + 1) + 1)))
        have hδ_pos : 0 < δ_step := by
          dsimp [δ_step]
          have : (0 : N) < max (den : N) (|(num : N)| + 1) + 1 := by positivity
          exact lt_min (by norm_num) (div_pos one_pos (by linarith))
        have hδ_le_half : δ_step ≤ (2 : N)⁻¹ := min_le_left _ _
        have hδ_le_one : δ_step ≤ 1 := le_trans hδ_le_half (by norm_num)
        have hTayF : ∀ x : Fin 2 → N, (∀ j, |x j - zstar j| ≤ (2 : N)⁻¹) →
            |aeval (expLiftRing (mExp (M := N)) 2 x) Fi - aeval (expLiftRing (mExp (M := N)) 2 zstar) Fi -
              ∑ j : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 zstar) (expPDerivRing 2 j Fi) * (x j - zstar j)| ≤
            CF * (∑ j : Fin 2, |x j - zstar j|) ^ 2 := fun x hx =>
          hTayF_raw zstar x hz_in_RF (fun j => by
            have h1 : |x j| ≤ |zstar j| + |x j - zstar j| := by
              have := abs_add_le (zstar j) (x j - zstar j); simpa [add_sub_cancel] using this
            have h3 := hx j
            fin_cases j
            · change |x 0| ≤ RF
              have h1' : |x 0| ≤ |z0| + |x 0 - z0| := h1
              have h3' : |x 0 - z0| ≤ (2 : N)⁻¹ := h3
              dsimp [RF]; linarith [le_max_left |z0| |z1|]
            · change |x 1| ≤ RF
              have h1' : |x 1| ≤ |z1| + |x 1 - z1| := h1
              have h3' : |x 1 - z1| ≤ (2 : N)⁻¹ := h3
              dsimp [RF]; linarith [le_max_right |z0| |z1|]) hx
        have hTayG : ∀ y : Fin 2 → N, (∀ j, |y j - bstar j| ≤ (2 : N)⁻¹) →
            |aeval (expLiftRing (mExp (M := N)) 2 y) Gi - aeval (expLiftRing (mExp (M := N)) 2 bstar) Gi -
              ∑ j : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 bstar) (expPDerivRing 2 j Gi) * (y j - bstar j)| ≤
            CG * (∑ j : Fin 2, |y j - bstar j|) ^ 2 := fun y hy =>
          hTayG_raw bstar y hb_in_RG (fun j => by
            have h1 : |y j| ≤ |bstar j| + |y j - bstar j| := by
              have := abs_add_le (bstar j) (y j - bstar j); simpa [add_sub_cancel] using this
            have h3 := hy j
            have h4 : (2 : N)⁻¹ ≤ max (den : N) (|(num : N)| + 1) := by
              have : (1 : N) ≤ |(num : N)| + 1 := by linarith [abs_nonneg (num : N)]
              linarith [le_max_right (den : N) (|(num : N)| + 1)]
            fin_cases j
            · change |y 0| ≤ RG
              have h1' : |y 0| ≤ |bstar 0| + |y 0 - bstar 0| := h1
              have h3' : |y 0 - bstar 0| ≤ (2 : N)⁻¹ := h3
              dsimp [RG]; linarith [le_max_left |bstar 0| |bstar 1|]
            · change |y 1| ≤ RG
              have h1' : |y 1| ≤ |bstar 1| + |y 1 - bstar 1| := h1
              have h3' : |y 1 - bstar 1| ≤ (2 : N)⁻¹ := h3
              dsimp [RG]; linarith [le_max_right |bstar 0| |bstar 1|]) hy
        have hexp_add : ∀ a b : N, mExp (a + b) = mExp a * mExp b := fun a b => m_exp_add hN a b
        have hT_z : ![(den : N) * zstar 0, zstar 1 - (num : N) * zstar 0] = bstar := by
          ext k; fin_cases k
          · exact hb0_eq.symm
          · exact hb1_eq.symm
        -- Helper: if `|A * t| ≤ C * t^2` for all small `t > 0`, then `A = 0`!
        have hzero_of_quad : ∀ (A C δ : N), 0 < δ → 0 ≤ C →
            (∀ t : N, 0 < t → t ≤ δ → |A * t| ≤ C * t ^ 2) → A = 0 := by
          intro A C δ hδ hC hbd
          by_contra hA
          have hApos : 0 < |A| := abs_pos.mpr hA
          let t := min δ (|A| / (2 * (C + 1)))
          have ht_pos : 0 < t := lt_min hδ (div_pos hApos (by linarith))
          have ht_le : t ≤ δ := min_le_left _ _
          have h1 := hbd t ht_pos ht_le
          rw [abs_mul, abs_of_pos ht_pos, sq] at h1
          have h2 : |A| ≤ C * t := by nlinarith
          have ht_lt : t ≤ |A| / (2 * (C + 1)) := min_le_right _ _
          have h3 : C * t < |A| := by
            calc C * t ≤ C * (|A| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ht_lt hC
              _ < (C + 1) * (|A| / (2 * (C + 1))) := mul_lt_mul_of_pos_right (by linarith) (div_pos hApos (by linarith))
              _ = |A| / 2 := by field_simp
              _ < |A| := by linarith
          linarith
        constructor
        · -- `j = 0`: evaluate at `x(t) = ![z0 + t, z1]`!
          let JQ0 := expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 0
          let JQ1 := expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 1
          let A : N := expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 -
            (mExp z0) ^ (Kdeg i) * ((den : N) * JQ0 - (num : N) * JQ1)
          suffices hA0 : A = 0 by linarith
          -- Bound `|(mExp (z0 + t))^(Kdeg i) - (mExp z0)^(Kdeg i)| ≤ L_exp * t` for `0 < t ≤ 1`!
          let r : N := max 1 (mExp z0 * mExp 1)
          have hr1 : 1 ≤ r := le_max_left _ _
          have hr_nn : 0 ≤ r := le_trans zero_le_one hr1
          let L_exp : N := ((Kdeg i : N) * r ^ (Kdeg i)) * (4 * mExp z0)
          have hLexp_nn : 0 ≤ L_exp := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn _))
            (mul_nonneg (by norm_num) (le_of_lt (mw_exp_pos hN z0)))
          have hexp_lip : ∀ t : N, 0 < t → t ≤ 1 →
              |(mExp (z0 + t)) ^ (Kdeg i) - (mExp z0) ^ (Kdeg i)| ≤ L_exp * t := by
            intro t ht0 ht1
            have hpow_d : ∀ (a b : N) (k : ℕ), 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
                |a ^ k - b ^ k| ≤ (k : N) * r ^ k * |a - b| := by
              intro a b k ha har hb hbr
              induction k with
              | zero => simp
              | succ k ihk =>
                  have h1 : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
                  rw [h1]
                  have hbk : b ^ k ≤ r ^ k := pow_le_pow_left₀ hb hbr k
                  have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr_nn k
                  calc |a * (a ^ k - b ^ k) + (a - b) * b ^ k|
                      ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
                    _ = a * |a ^ k - b ^ k| + |a - b| * b ^ k := by
                        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (pow_nonneg hb k)]
                    _ ≤ r * ((k : N) * r ^ k * |a - b|) + |a - b| * r ^ k := by
                        nlinarith [abs_nonneg (a ^ k - b ^ k), abs_nonneg (a - b)]
                    _ ≤ ((k + 1 : ℕ) : N) * r ^ (k + 1) * |a - b| := by
                        have h1le : |a - b| * r ^ k ≤ |a - b| * (r ^ k * r) :=
                          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hrk_nn hr1) (abs_nonneg _)
                        push_cast; rw [pow_succ]; linarith
            have h1_le_e1 : (1 : N) ≤ mExp 1 := by linarith [mw_exp_ge hN 1]
            have ha_le : mExp (z0 + t) ≤ r := by
              rw [hexp_add]
              exact le_trans (mul_le_mul_of_nonneg_left (mExp_mono hN ht1) (le_of_lt (mw_exp_pos hN z0)))
                (le_max_right _ _)
            have hb_le : mExp z0 ≤ r := by
              calc mExp z0 = mExp z0 * 1 := (mul_one _).symm
                _ ≤ mExp z0 * mExp 1 := mul_le_mul_of_nonneg_left h1_le_e1 (le_of_lt (mw_exp_pos hN z0))
                _ ≤ r := le_max_right _ _
            have hdiff_exp : |mExp (z0 + t) - mExp z0| ≤ 4 * mExp z0 * t := by
              rw [hexp_add, show mExp z0 * mExp t - mExp z0 = mExp z0 * (mExp t - 1) by ring,
                abs_mul, abs_of_pos (mw_exp_pos hN z0)]
              have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
              have htb := mw_exp_taylor_bound hN 0 t ht_abs
              simp at htb
              rw [abs_of_pos ht0] at htb
              nlinarith [mw_exp_pos hN z0]
            have hpd := hpow_d (mExp (z0 + t)) (mExp z0) (Kdeg i)
              (le_of_lt (mw_exp_pos hN _)) ha_le (le_of_lt (mw_exp_pos hN _)) hb_le
            calc |(mExp (z0 + t)) ^ (Kdeg i) - (mExp z0) ^ (Kdeg i)|
                ≤ (Kdeg i : N) * r ^ (Kdeg i) * |mExp (z0 + t) - mExp z0| := hpd
              _ ≤ (Kdeg i : N) * r ^ (Kdeg i) * (4 * mExp z0 * t) :=
                  mul_le_mul_of_nonneg_left hdiff_exp (by positivity)
              _ = L_exp * t := by dsimp [L_exp]; ring
          let Mv : N := (den : N) + |(num : N)|
          have hMv_nn : 0 ≤ Mv := by dsimp [Mv]; positivity
          let Ctot : N := CF + (mExp z0) ^ (Kdeg i) * (CG * Mv ^ 2) +
            L_exp * (|(den : N) * JQ0 - (num : N) * JQ1| + CG * Mv ^ 2)
          have hCtot_nn : 0 ≤ Ctot := by
            dsimp [Ctot]
            have : 0 ≤ (mExp z0) ^ (Kdeg i) := pow_nonneg (le_of_lt (mw_exp_pos hN z0)) _
            have : 0 ≤ CG * Mv ^ 2 := mul_nonneg hCG_nn (sq_nonneg _)
            have : 0 ≤ |(den : N) * JQ0 - (num : N) * JQ1| + CG * Mv ^ 2 := by positivity
            nlinarith
          refine hzero_of_quad A Ctot δ_step hδ_pos hCtot_nn fun t ht0 htδ => ?_
          have ht1 : t ≤ 1 := le_trans htδ hδ_le_one
          let xt : Fin 2 → N := ![z0 + t, z1]
          let yt : Fin 2 → N := ![(den : N) * (z0 + t), z1 - (num : N) * (z0 + t)]
          have hxt_b : ∀ j : Fin 2, |xt j - zstar j| ≤ (2 : N)⁻¹ := fun j => by
            fin_cases j
            · simp [xt, zstar, abs_of_pos ht0, le_trans htδ hδ_le_half]
            · simp [xt, zstar]
          have hyt_b : ∀ j : Fin 2, |yt j - bstar j| ≤ (2 : N)⁻¹ := fun j => by
            have ht_M : max (den : N) (|(num : N)| + 1) * t ≤ (2 : N)⁻¹ := by
              have hM_pos : (0 : N) < max (den : N) (|(num : N)| + 1) + 1 := by positivity
              have hle : t ≤ 1 / (2 * (max (den : N) (|(num : N)| + 1) + 1)) :=
                le_trans htδ (min_le_right _ _)
              calc max (den : N) (|(num : N)| + 1) * t
                  ≤ (max (den : N) (|(num : N)| + 1) + 1) * (1 / (2 * (max (den : N) (|(num : N)| + 1) + 1))) :=
                    mul_le_mul (by linarith) hle (le_of_lt ht0) (le_of_lt hM_pos)
                _ = (2 : N)⁻¹ := by field_simp
            fin_cases j
            · change |(den : N) * (z0 + t) - bstar 0| ≤ (2 : N)⁻¹
              rw [hb0_eq]
              have : (den : N) * (z0 + t) - (den : N) * z0 = (den : N) * t := by ring
              rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg den), abs_of_pos ht0]
              exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt ht0)) ht_M
            · change |z1 - (num : N) * (z0 + t) - bstar 1| ≤ (2 : N)⁻¹
              rw [hb1_eq]
              have : z1 - (num : N) * (z0 + t) - (z1 - (num : N) * z0) = -((num : N) * t) := by ring
              rw [this, abs_neg, abs_mul, abs_of_pos ht0]
              have : |(num : N)| ≤ max (den : N) (|(num : N)| + 1) := by
                linarith [le_max_right (den : N) (|(num : N)| + 1)]
              exact le_trans (mul_le_mul_of_nonneg_right this (le_of_lt ht0)) ht_M
          have hTF := hTayF xt hxt_b
          have hTG := hTayG yt hyt_b
          rw [show aeval (expLiftRing (mExp (M := N)) 2 zstar) Fi = 0 from hQ'0 i, sub_zero] at hTF
          rw [show aeval (expLiftRing (mExp (M := N)) 2 bstar) Gi = 0 from hQ0 i, sub_zero] at hTG
          have hsumF : ∑ j : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 zstar) (expPDerivRing 2 j Fi) * (xt j - zstar j) =
              expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 * t := by
            rw [Fin.sum_univ_two]
            simp [xt, zstar, expSysJacRing, Fi]
          have hsumF_abs : ∑ j : Fin 2, |xt j - zstar j| = t := by
            rw [Fin.sum_univ_two]; simp [xt, zstar, abs_of_pos ht0]
          have hsumG : ∑ j : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 bstar) (expPDerivRing 2 j Gi) * (yt j - bstar j) =
              ((den : N) * JQ0 - (num : N) * JQ1) * t := by
            rw [Fin.sum_univ_two]
            simp only [yt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hb0_eq, hb1_eq]
            change JQ0 * ((den : N) * (z0 + t) - (den : N) * z0) +
              JQ1 * (z1 - (num : N) * (z0 + t) - (z1 - (num : N) * z0)) = _
            ring
          have hsumG_abs : ∑ j : Fin 2, |yt j - bstar j| = Mv * t := by
            rw [Fin.sum_univ_two]
            simp only [yt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hb0_eq, hb1_eq]
            have h1 : (den : N) * (z0 + t) - (den : N) * z0 = (den : N) * t := by ring
            have h2 : z1 - (num : N) * (z0 + t) - (z1 - (num : N) * z0) = -((num : N) * t) := by ring
            rw [h1, h2, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg den), abs_of_pos ht0]
            dsimp [Mv]; ring
          rw [hsumF, hsumF_abs] at hTF
          rw [hsumG, hsumG_abs] at hTG
          have hFG : aeval (expLiftRing (mExp (M := N)) 2 xt) Fi =
              (mExp (z0 + t)) ^ (Kdeg i) * aeval (expLiftRing (mExp (M := N)) 2 yt) Gi := hev_id i xt
          have hGi_le : |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi| ≤
              (|(den : N) * JQ0 - (num : N) * JQ1| + CG * Mv ^ 2) * t := by
            have htri : |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi| ≤
                |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi - ((den : N) * JQ0 - (num : N) * JQ1) * t| +
                |((den : N) * JQ0 - (num : N) * JQ1) * t| := by
              have : aeval (expLiftRing (mExp (M := N)) 2 yt) Gi =
                  (aeval (expLiftRing (mExp (M := N)) 2 yt) Gi - ((den : N) * JQ0 - (num : N) * JQ1) * t) +
                  ((den : N) * JQ0 - (num : N) * JQ1) * t := by ring
              conv_lhs => rw [this]
              exact abs_add_le _ _
            rw [abs_mul, abs_of_pos ht0] at htri
            have ht2 : t ^ 2 ≤ t := by nlinarith
            have hmv2 : CG * (Mv * t) ^ 2 ≤ CG * Mv ^ 2 * t := by
              rw [mul_pow, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left ht2 (mul_nonneg hCG_nn (sq_nonneg Mv))
            linarith
          have hA_split : A * t =
              -(aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 * t) +
              (mExp z0) ^ (Kdeg i) * (aeval (expLiftRing (mExp (M := N)) 2 yt) Gi -
                ((den : N) * JQ0 - (num : N) * JQ1) * t) +
              ((mExp (z0 + t)) ^ (Kdeg i) - (mExp z0) ^ (Kdeg i)) *
                aeval (expLiftRing (mExp (M := N)) 2 yt) Gi := by
            rw [hFG]; dsimp [A]; ring
          have h1 : |A * t| ≤
              |aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 * t| +
              (mExp z0) ^ (Kdeg i) * |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi -
                ((den : N) * JQ0 - (num : N) * JQ1) * t| +
              |(mExp (z0 + t)) ^ (Kdeg i) - (mExp z0) ^ (Kdeg i)| *
                |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi| := by
            rw [hA_split]
            have hb1 := abs_add_le
              (-(aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 * t) +
              (mExp z0) ^ (Kdeg i) * (aeval (expLiftRing (mExp (M := N)) 2 yt) Gi -
                ((den : N) * JQ0 - (num : N) * JQ1) * t))
              (((mExp (z0 + t)) ^ (Kdeg i) - (mExp z0) ^ (Kdeg i)) *
                aeval (expLiftRing (mExp (M := N)) 2 yt) Gi)
            have hb2 := abs_add_le
              (-(aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 0 * t))
              ((mExp z0) ^ (Kdeg i) * (aeval (expLiftRing (mExp (M := N)) 2 yt) Gi -
                ((den : N) * JQ0 - (num : N) * JQ1) * t))
            rw [abs_neg, abs_mul, abs_of_pos (pow_pos (mw_exp_pos hN z0) (Kdeg i))] at hb2
            rw [abs_mul] at hb1
            linarith
          have h2 : |(mExp (z0 + t)) ^ (Kdeg i) - (mExp z0) ^ (Kdeg i)| *
              |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi| ≤
              L_exp * (|(den : N) * JQ0 - (num : N) * JQ1| + CG * Mv ^ 2) * t ^ 2 := by
            have := mul_le_mul (hexp_lip t ht0 ht1) hGi_le (abs_nonneg _) (mul_nonneg hLexp_nn (le_of_lt ht0))
            linarith [show L_exp * t * ((|(den : N) * JQ0 - (num : N) * JQ1| + CG * Mv ^ 2) * t) =
              L_exp * (|(den : N) * JQ0 - (num : N) * JQ1| + CG * Mv ^ 2) * t ^ 2 by ring]
          have h3 : (mExp z0) ^ (Kdeg i) * |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi -
              ((den : N) * JQ0 - (num : N) * JQ1) * t| ≤
              (mExp z0) ^ (Kdeg i) * (CG * Mv ^ 2) * t ^ 2 := by
            have := mul_le_mul_of_nonneg_left hTG (pow_nonneg (le_of_lt (mw_exp_pos hN z0)) (Kdeg i))
            linarith [show (mExp z0) ^ (Kdeg i) * (CG * (Mv * t) ^ 2) =
              (mExp z0) ^ (Kdeg i) * (CG * Mv ^ 2) * t ^ 2 by ring]
          dsimp [Ctot]; linarith
        · -- `j = 1`: evaluate at `x(t) = ![z0, z1 + t]` (here `mExp (x(t) 0) = mExp z0` is constant!)
          let JQ1 := expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 1
          let A : N := expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 1 -
            (mExp z0) ^ (Kdeg i) * JQ1
          suffices hA0 : A = 0 by linarith
          let Ctot : N := CF + (mExp z0) ^ (Kdeg i) * CG
          have hCtot_nn : 0 ≤ Ctot := by
            dsimp [Ctot]
            exact add_nonneg hCF_nn (mul_nonneg (pow_nonneg (le_of_lt (mw_exp_pos hN z0)) _) hCG_nn)
          refine hzero_of_quad A Ctot (2 : N)⁻¹ (by norm_num) hCtot_nn fun t ht0 ht1 => ?_
          let xt : Fin 2 → N := ![z0, z1 + t]
          let yt : Fin 2 → N := ![(den : N) * z0, z1 + t - (num : N) * z0]
          have hxt_b : ∀ j : Fin 2, |xt j - zstar j| ≤ (2 : N)⁻¹ := fun j => by
            fin_cases j
            · simp [xt, zstar]
            · simp [xt, zstar, abs_of_pos ht0, ht1]
          have hyt_b : ∀ j : Fin 2, |yt j - bstar j| ≤ (2 : N)⁻¹ := fun j => by
            fin_cases j
            · simp [yt, hb0_eq]
            · change |z1 + t - (num : N) * z0 - bstar 1| ≤ (2 : N)⁻¹
              rw [hb1_eq]
              have : z1 + t - (num : N) * z0 - (z1 - (num : N) * z0) = t := by ring
              rw [this, abs_of_pos ht0]; exact ht1
          have hTF := hTayF xt hxt_b
          have hTG := hTayG yt hyt_b
          rw [show aeval (expLiftRing (mExp (M := N)) 2 zstar) Fi = 0 from hQ'0 i, sub_zero] at hTF
          rw [show aeval (expLiftRing (mExp (M := N)) 2 bstar) Gi = 0 from hQ0 i, sub_zero] at hTG
          have hsumF : ∑ j : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 zstar) (expPDerivRing 2 j Fi) * (xt j - zstar j) =
              expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 1 * t := by
            rw [Fin.sum_univ_two]; simp [xt, zstar, expSysJacRing, Fi]
          have hsumF_abs : ∑ j : Fin 2, |xt j - zstar j| = t := by
            rw [Fin.sum_univ_two]; simp [xt, zstar, abs_of_pos ht0]
          have hsumG : ∑ j : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 bstar) (expPDerivRing 2 j Gi) * (yt j - bstar j) =
              JQ1 * t := by
            rw [Fin.sum_univ_two]
            simp only [yt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hb0_eq, hb1_eq]
            change expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar i 0 *
                ((den : N) * z0 - (den : N) * z0) +
              JQ1 * (z1 + t - (num : N) * z0 - (z1 - (num : N) * z0)) = _
            ring
          have hsumG_abs : ∑ j : Fin 2, |yt j - bstar j| = t := by
            rw [Fin.sum_univ_two]
            simp only [yt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hb0_eq, hb1_eq]
            have : z1 + t - (num : N) * z0 - (z1 - (num : N) * z0) = t := by ring
            rw [sub_self, abs_zero, zero_add, this, abs_of_pos ht0]
          rw [hsumF, hsumF_abs] at hTF
          rw [hsumG, hsumG_abs] at hTG
          have hFG : aeval (expLiftRing (mExp (M := N)) 2 xt) Fi =
              (mExp z0) ^ (Kdeg i) * aeval (expLiftRing (mExp (M := N)) 2 yt) Gi := hev_id i xt
          have hA_split : A * t =
              -(aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 1 * t) +
              (mExp z0) ^ (Kdeg i) * (aeval (expLiftRing (mExp (M := N)) 2 yt) Gi - JQ1 * t) := by
            rw [hFG]; dsimp [A]; ring
          calc |A * t|
              ≤ |-(aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                  expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 1 * t)| +
                |(mExp z0) ^ (Kdeg i) * (aeval (expLiftRing (mExp (M := N)) 2 yt) Gi - JQ1 * t)| := by
                  rw [hA_split]; exact abs_add_le _ _
            _ = |aeval (expLiftRing (mExp (M := N)) 2 xt) Fi -
                  expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) zstar i 1 * t| +
                (mExp z0) ^ (Kdeg i) * |aeval (expLiftRing (mExp (M := N)) 2 yt) Gi - JQ1 * t| := by
                  rw [abs_neg, abs_mul, abs_of_pos (pow_pos (mw_exp_pos hN z0) (Kdeg i))]
            _ ≤ CF * t ^ 2 + (mExp z0) ^ (Kdeg i) * (CG * t ^ 2) :=
                  add_le_add hTF (mul_le_mul_of_nonneg_left hTG (pow_nonneg (le_of_lt (mw_exp_pos hN z0)) _))
            _ = Ctot * t ^ 2 := by dsimp [Ctot]; ring
      rw [Matrix.det_fin_two] at hJdet ⊢
      have h0 := hjac_entry 0; have h1 := hjac_entry 1
      rw [h0.1, h0.2, h1.1, h1.2]
      have hfact : (mExp z0) ^ (Kdeg 0) * ((den : N) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 0 0 -
            (num : N) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 0 1) *
          ((mExp z0) ^ (Kdeg 1) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 1 1) -
          (mExp z0) ^ (Kdeg 0) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 0 1 *
          ((mExp z0) ^ (Kdeg 1) * ((den : N) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 1 0 -
            (num : N) * expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 1 1)) =
          (mExp z0) ^ (Kdeg 0) * (mExp z0) ^ (Kdeg 1) * (den : N) *
          (expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 0 0 *
            expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 1 1 -
           expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 0 1 *
            expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) bstar 1 0) := by ring
      rw [hfact]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ne_of_gt (mw_exp_pos hN z0)))
        (pow_ne_zero _ (ne_of_gt (mw_exp_pos hN z0)))) hden_ne_N) hJdet
    refine ⟨zstar, Q', hQ'0, hQ'J, hz1V, fun hz0V i => ?_⟩
    fin_cases i
    · change bstar 0 ∈ convexHullSubring hM hN ι; rw [hb0_eq]
      exact (convexHullSubring hM hN ι).mul_mem (natCast_mem _ den) hz0V
    · change bstar 1 ∈ convexHullSubring hM hN ι; rw [hb1_eq]
      exact (convexHullSubring hM hN ι).sub_mem hz1V
        ((convexHullSubring hM hN ι).mul_mem (intCast_mem _ num) hz0V)

/-- **Shifting the 2nd coordinate** of a 2D Khovanskii point by `c ∈ M`:
replacing `(z0, z1)` by `(z0, z1 - ι c)` preserves Khovanskii point over `M`! -/
private lemma khovanskii_dim2_shift_y (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) (zstar : Fin 2 → N) (c : M)
    (Q : letI := mwField hM; Fin 2 → MvPolynomial (Fin (2 + 2)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 zstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) 2
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) zstar).det ≠ 0 →
    ∃ Q' : Fin 2 → MvPolynomial (Fin (2 + 2)) M,
      (∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 ![zstar 0, zstar 1 - ι c])
        (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0) ∧
      (expSysJacRing (mExp (M := N)) 2
        (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q' i)) ![zstar 0, zstar 1 - ι c]).det ≠ 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet
  let sub : Fin (2 + 2) → MvPolynomial (Fin (2 + 2)) M :=
    ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C c,
      MvPolynomial.X 2, MvPolynomial.C (mExp (M := M) c) * MvPolynomial.X 3]
  let Q' : Fin 2 → MvPolynomial (Fin (2 + 2)) M := fun i => MvPolynomial.bind₁ sub (Q i)
  let z' : Fin 2 → N := ![zstar 0, zstar 1 - ι c]
  -- Universal identity: `Q'_i(x, e^x) = Q_i(![x 0, x 1 + ι c], e^{![x 0, x 1 + ι c]})`!
  have hev_id : ∀ (i : Fin 2) (x : Fin 2 → N),
      aeval (expLiftRing (mExp (M := N)) 2 x) (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) =
      aeval (expLiftRing (mExp (M := N)) 2 ![x 0, x 1 + ι c])
        (MvPolynomial.map (embRingHom hM hN ι) (Q i)) := by
    intro i x
    dsimp only [Q']
    have hmap_bind : MvPolynomial.map (embRingHom hM hN ι) (MvPolynomial.bind₁ sub (Q i)) =
        MvPolynomial.bind₁ (fun k => MvPolynomial.map (embRingHom hM hN ι) (sub k))
          (MvPolynomial.map (embRingHom hM hN ι) (Q i)) := by
      induction Q i using MvPolynomial.induction_on with
      | C a => simp
      | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X f₁ k ih₁ => simp [map_mul, ih₁]
    rw [hmap_bind, MvPolynomial.aeval_bind₁]
    congr 1; congr 1
    funext k; fin_cases k
    · simp [sub, expLiftRing]
    · simp [sub, expLiftRing]; rfl
    · simp [sub, expLiftRing]
    · simp [sub, expLiftRing]
      change (embRingHom hM hN ι) (mExp c) * mExp (x 1) = mExp (x 1 + ι c)
      rw [show mExp (x 1 + ι c) = mExp (x 1) * mExp (ι c) from m_exp_add hN _ _, ← emb_exp ι c]
      change ι (mExp c) * mExp (x 1) = mExp (x 1) * ι (mExp c); ring
  have hQ'0 : ∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 z')
      (MvPolynomial.map (embRingHom hM hN ι) (Q' i)) = 0 := fun i => by
    rw [hev_id i z']
    have hz : ![z' 0, z' 1 + ι c] = zstar := by
      ext k; fin_cases k
      · rfl
      · simp [z']
    rw [hz, hQ0 i]
  -- By exact partial derivative chain rule on `bind₁ sub`: `J_{Q'}(z') = J_Q(zstar)`!
  have hjac_eq : ∀ (i j : Fin 2),
      expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) z' i j =
      expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) zstar i j := by
    intro i j
    -- Prove `expPDerivRing 2 j (bind₁ sub P) = bind₁ sub (expPDerivRing 2 j P)` for ANY `P`!
    have hpd : ∀ P : MvPolynomial (Fin (2 + 2)) M,
        expPDerivRing 2 j (MvPolynomial.bind₁ sub P) = MvPolynomial.bind₁ sub (expPDerivRing 2 j P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [expPDerivRing]
      | add f₁ f₂ ih₁ ih₂ =>
          simp only [expPDerivRing, map_add, mul_add] at ih₁ ih₂ ⊢
          linear_combination ih₁ + ih₂
      | mul_X f₁ k ih₁ =>
          have hleib : ∀ (A B : MvPolynomial (Fin (2 + 2)) M),
              expPDerivRing 2 j (A * B) = A * expPDerivRing 2 j B + B * expPDerivRing 2 j A := fun A B => by
            simp only [expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
          rw [map_mul, hleib, hleib, map_add, map_mul, map_mul, ih₁]
          congr 1; congr 1
          rw [MvPolynomial.bind₁_X_right]
          fin_cases j <;> fin_cases k <;>
            simp [sub, expPDerivRing, MvPolynomial.pderiv_X, MvPolynomial.bind₁_X_right] <;> ring
    have hmap_pd : ∀ P : MvPolynomial (Fin (2 + 2)) M,
        expPDerivRing 2 j (MvPolynomial.map (embRingHom hM hN ι) P) =
          MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing 2 j P) := fun P => by
      simp only [expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
    simp only [expSysJacRing, Q', Matrix.of_apply]
    rw [hmap_pd, hmap_pd, hpd (Q i)]
    -- Apply `hev_id` to `expPDerivRing 2 j (Q i)`!
    have hmap_bind : MvPolynomial.map (embRingHom hM hN ι) (MvPolynomial.bind₁ sub (expPDerivRing 2 j (Q i))) =
        MvPolynomial.bind₁ (fun k => MvPolynomial.map (embRingHom hM hN ι) (sub k))
          (MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing 2 j (Q i))) := by
      induction expPDerivRing 2 j (Q i) using MvPolynomial.induction_on with
      | C a => simp
      | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X f₁ k ih₁ => simp [map_mul, ih₁]
    rw [hmap_bind, MvPolynomial.aeval_bind₁]
    have hz : ![z' 0, z' 1 + ι c] = zstar := by ext k; fin_cases k <;> simp [z']
    rw [← hz]
    congr 1; congr 1; funext k; fin_cases k
    · simp [sub, expLiftRing]
    · simp [sub, expLiftRing]; rfl
    · simp [sub, expLiftRing]
    · simp [sub, expLiftRing]
      change (embRingHom hM hN ι) (mExp c) * mExp (z' 1) = mExp (z' 1 + ι c)
      rw [show mExp (z' 1 + ι c) = mExp (z' 1) * mExp (ι c) from m_exp_add hN _ _, ← emb_exp ι c]
      change ι (mExp c) * mExp (z' 1) = mExp (z' 1) * ι (mExp c); ring
  refine ⟨Q', hQ'0, ?_⟩
  have hmat : expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q' k)) z' =
      expSysJacRing (mExp (M := N)) 2 (fun k => MvPolynomial.map (embRingHom hM hN ι) (Q k)) zstar := by
    ext i j; exact hjac_eq i j
  rw [hmat]; exact hJdet

/-- Helper: extend `AlgebraicIndependent C ![x, y]` to `AlgebraicIndependent C ![x, y, z]`
whenever `x, y ∈ L` (`C ≤ L`) and `z` is transcendental over `L`. -/
private lemma algIndep_triple_of_pair_trans {K : Type*} [Field K] (C L : Subfield K)
    (hCL : C ≤ L) (x y z : K) (hxL : x ∈ L) (hyL : y ∈ L)
    (hxy : AlgebraicIndependent C ![x, y])
    (hz : ∀ Q : Polynomial L, Q ≠ 0 → Polynomial.aeval z Q ≠ 0) :
    AlgebraicIndependent C ![x, y, z] := by
  rw [algebraicIndependent_iff]
  intro P hP0
  by_contra hP_ne
  -- Collect coefficients of `(X 2)^k` in `P` as `MvPolynomial (Fin 2) C`:
  let coeffP : ℕ → MvPolynomial (Fin 2) C := fun k =>
    ∑ α ∈ P.support.filter (fun α => α 2 = k),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![α 0, α 1]) (P.coeff α)
  have hcoeffP_coeff : ∀ (k i j : ℕ),
      (coeffP k).coeff (Finsupp.equivFunOnFinite.symm ![i, j]) =
        P.coeff (Finsupp.equivFunOnFinite.symm ![i, j, k]) := by
    intro k i j
    dsimp only [coeffP]
    rw [MvPolynomial.coeff_sum]
    by_cases hmem : Finsupp.equivFunOnFinite.symm ![i, j, k] ∈ P.support.filter (fun α => α 2 = k)
    · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm ![i, j, k])]
      · have h0 : (Finsupp.equivFunOnFinite.symm ![i, j, k] : Fin 3 →₀ ℕ) 0 = i := rfl
        have h1 : (Finsupp.equivFunOnFinite.symm ![i, j, k] : Fin 3 →₀ ℕ) 1 = j := rfl
        rw [h0, h1, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro α hα hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq; apply hne
        have hα2 : α 2 = k := (Finset.mem_filter.mp hα).2
        have hα0 : α 0 = i := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
        have hα1 : α 1 = j := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
        ext idx; fin_cases idx
        · exact hα0
        · exact hα1
        · exact hα2
      · intro h; exact absurd hmem h
    · have hnot : Finsupp.equivFunOnFinite.symm ![i, j, k] ∉ P.support := fun hs =>
        hmem (Finset.mem_filter.mpr ⟨hs, rfl⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq; apply hmem
      have hα2 : α 2 = k := (Finset.mem_filter.mp hα).2
      have hα0 : α 0 = i := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
      have hα1 : α 1 = j := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
      have hαeq : α = Finsupp.equivFunOnFinite.symm ![i, j, k] := by
        ext idx; fin_cases idx
        · exact hα0
        · exact hα1
        · exact hα2
      exact hαeq ▸ hα
  have haeval_mem : ∀ f : MvPolynomial (Fin 2) C, MvPolynomial.aeval ![x, y] f ∈ L := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact hCL c.2
    | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact L.add_mem ih₁ ih₂
    | mul_X f₁ idx ih₁ =>
        rw [map_mul, MvPolynomial.aeval_X]
        fin_cases idx
        · exact L.mul_mem ih₁ hxL
        · exact L.mul_mem ih₁ hyL
  let degZ : ℕ := P.support.sup (fun α => α 2)
  let Q : Polynomial L :=
    ∑ k ∈ Finset.range (degZ + 1),
      Polynomial.monomial k ⟨MvPolynomial.aeval ![x, y] (coeffP k), haeval_mem (coeffP k)⟩
  have hQ_coeff : ∀ k ≤ degZ, (Q.coeff k).1 = MvPolynomial.aeval ![x, y] (coeffP k) := fun k hk => by
    dsimp only [Q]
    rw [← Polynomial.lcoeff_apply (R := L), map_sum]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hjk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
    have hα₀_le : α₀ 2 ≤ degZ := Finset.le_sup (f := fun α : Fin 3 →₀ ℕ => α 2) hα₀
    have hcoeffP_ne : coeffP (α₀ 2) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : MvPolynomial (Fin 2) C =>
        f.coeff (Finsupp.equivFunOnFinite.symm ![α₀ 0, α₀ 1])) h0
      rw [MvPolynomial.coeff_zero, hcoeffP_coeff] at hc
      have hαeq : Finsupp.equivFunOnFinite.symm ![α₀ 0, α₀ 1, α₀ 2] = α₀ := by
        ext idx; fin_cases idx <;> rfl
      rw [hαeq] at hc
      exact MvPolynomial.mem_support_iff.mp hα₀ hc
    intro hQ0
    have hc := congr_arg (fun f : Polynomial L => (f.coeff (α₀ 2)).1) hQ0
    rw [Polynomial.coeff_zero, ZeroMemClass.coe_zero, hQ_coeff (α₀ 2) hα₀_le] at hc
    exact hcoeffP_ne (algebraicIndependent_iff.mp hxy (coeffP (α₀ 2)) hc)
  have hQ0 : Polynomial.aeval z Q = 0 := by
    dsimp only [Q]
    rw [map_sum]
    have h1 : ∑ k ∈ Finset.range (degZ + 1),
        Polynomial.aeval z (Polynomial.monomial k (⟨MvPolynomial.aeval ![x, y] (coeffP k), haeval_mem (coeffP k)⟩ : L)) =
        MvPolynomial.aeval ![x, y, z] P := by
      have hterm : ∀ k ∈ Finset.range (degZ + 1),
          Polynomial.aeval z (Polynomial.monomial k (⟨MvPolynomial.aeval ![x, y] (coeffP k), haeval_mem (coeffP k)⟩ : L)) =
          ∑ α ∈ P.support.filter (fun α => α 2 = k), (P.coeff α).1 * x ^ α 0 * y ^ α 1 * z ^ α 2 := by
        intro k _
        rw [Polynomial.aeval_monomial]
        change MvPolynomial.aeval ![x, y] (coeffP k) * z ^ k = _
        dsimp only [coeffP]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hα2 : α 2 = k := (Finset.mem_filter.mp hα).2
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_two]
        change (P.coeff α).1 * (x ^ α 0 * y ^ α 1) * z ^ k = _
        rw [hα2]; ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_biUnion]
      · have hbi : (Finset.range (degZ + 1)).biUnion (fun k => P.support.filter (fun α => α 2 = k)) = P.support := by
          ext α; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hα, _⟩; exact hα
          · intro hα
            exact ⟨α 2, Nat.lt_succ_of_le (Finset.le_sup (f := fun β : Fin 3 →₀ ℕ => β 2) hα), hα, rfl⟩
        rw [hbi]
        conv_rhs => rw [MvPolynomial.as_sum P, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset α (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_three]
        change _ = (P.coeff α).1 * (x ^ α 0 * y ^ α 1 * z ^ α 2)
        ring
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro α h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, hP0]
  exact hz Q hQ_ne hQ0

/-- Helper: if `x ∈ L` (`C ≤ L`) is transcendental over `C`, and `{y, z}` is algebraically
independent over `L`, then `![x, y, z]` is algebraically independent over `C`. -/
private lemma algIndep_triple_of_base_pair {K : Type*} [Field K] (C L : Subfield K)
    (hCL : C ≤ L) (x y z : K) (hxL : x ∈ L)
    (hx : ∀ p : Polynomial C, p ≠ 0 → Polynomial.aeval x p ≠ 0)
    (hyz : ∀ Q : MvPolynomial (Fin (1 + 1)) L, Q ≠ 0 →
      MvPolynomial.aeval (fun i : Fin (1 + 1) => if i = 0 then y else z) Q ≠ 0) :
    AlgebraicIndependent C ![x, y, z] := by
  rw [algebraicIndependent_iff]
  intro P hP0
  by_contra hP_ne
  let coeffP : (Fin (1 + 1) →₀ ℕ) → Polynomial C := fun β =>
    ∑ α ∈ P.support.filter (fun α => α 1 = β 0 ∧ α 2 = β 1),
      Polynomial.monomial (α 0) (P.coeff α)
  have hcoeffP_coeff : ∀ (β : Fin (1 + 1) →₀ ℕ) (i : ℕ),
      (coeffP β).coeff i = P.coeff (Finsupp.equivFunOnFinite.symm ![i, β 0, β 1]) := by
    intro β i
    dsimp only [coeffP]
    rw [← Polynomial.lcoeff_apply (R := C), map_sum]
    by_cases hmem : Finsupp.equivFunOnFinite.symm ![i, β 0, β 1] ∈
        P.support.filter (fun α => α 1 = β 0 ∧ α 2 = β 1)
    · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm ![i, β 0, β 1])]
      · simp
      · intro α hα hne
        have hα12 := (Finset.mem_filter.mp hα).2
        have hi : α 0 ≠ i := fun hi0 => hne (by
          ext idx; fin_cases idx
          · exact hi0
          · exact hα12.1
          · exact hα12.2)
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hi.symm]
      · intro h; exact absurd hmem h
    · have hnot : Finsupp.equivFunOnFinite.symm ![i, β 0, β 1] ∉ P.support := fun hs =>
        hmem (Finset.mem_filter.mpr ⟨hs, rfl, rfl⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hα12 := (Finset.mem_filter.mp hα).2
      have hi : α 0 ≠ i := fun hi0 => hmem (by
        have hαeq : α = Finsupp.equivFunOnFinite.symm ![i, β 0, β 1] := by
          ext idx; fin_cases idx
          · exact hi0
          · exact hα12.1
          · exact hα12.2
        exact hαeq ▸ hα)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hi.symm]
  have hpoly_mem : ∀ f : Polynomial C, Polynomial.aeval x f ∈ L := by
    intro f
    induction f using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact hCL c.2
    | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact L.add_mem ih₁ ih₂
    | monomial n c _ =>
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        exact L.mul_mem (hCL c.2) (L.pow_mem hxL _)
  let supp2 : Finset (Fin (1 + 1) →₀ ℕ) :=
    P.support.image (fun α => Finsupp.equivFunOnFinite.symm ![α 1, α 2])
  let Q : MvPolynomial (Fin (1 + 1)) L :=
    ∑ β ∈ supp2, MvPolynomial.monomial β ⟨Polynomial.aeval x (coeffP β), hpoly_mem (coeffP β)⟩
  have hQ_coeff : ∀ β ∈ supp2, (Q.coeff β).1 = Polynomial.aeval x (coeffP β) := fun β hβ => by
    dsimp only [Q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
    · simp
    · intro γ _ hγ; simp [MvPolynomial.coeff_monomial, if_neg hγ]
    · intro h; exact absurd hβ h
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
    let β₀ : Fin (1 + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm ![α₀ 1, α₀ 2]
    have hβ₀_mem : β₀ ∈ supp2 := Finset.mem_image.mpr ⟨α₀, hα₀, rfl⟩
    have hcoeffP_ne : coeffP β₀ ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : Polynomial C => f.coeff (α₀ 0)) h0
      rw [Polynomial.coeff_zero, hcoeffP_coeff] at hc
      have hαeq : Finsupp.equivFunOnFinite.symm ![α₀ 0, β₀ 0, β₀ 1] = α₀ := by
        ext idx; fin_cases idx <;> rfl
      rw [hαeq] at hc
      exact MvPolynomial.mem_support_iff.mp hα₀ hc
    intro hQ0
    have hc := congr_arg (fun f : MvPolynomial (Fin (1 + 1)) L => (f.coeff β₀).1) hQ0
    change (Q.coeff β₀).1 = (0 : L).1 at hc
    rw [ZeroMemClass.coe_zero, hQ_coeff β₀ hβ₀_mem] at hc
    exact hx (coeffP β₀) hcoeffP_ne hc
  have hQ0 : MvPolynomial.aeval (fun i : Fin (1 + 1) => if i = 0 then y else z) Q = 0 := by
    dsimp only [Q]
    rw [map_sum]
    have h1 : ∑ β ∈ supp2, MvPolynomial.aeval (fun i : Fin (1 + 1) => if i = 0 then y else z)
        (MvPolynomial.monomial β (⟨Polynomial.aeval x (coeffP β), hpoly_mem (coeffP β)⟩ : L)) =
        MvPolynomial.aeval ![x, y, z] P := by
      have hterm : ∀ β ∈ supp2,
          MvPolynomial.aeval (fun i : Fin (1 + 1) => if i = 0 then y else z)
            (MvPolynomial.monomial β (⟨Polynomial.aeval x (coeffP β), hpoly_mem (coeffP β)⟩ : L)) =
          ∑ α ∈ P.support.filter (fun α => α 1 = β 0 ∧ α 2 = β 1),
            (P.coeff α).1 * x ^ α 0 * y ^ α 1 * z ^ α 2 := by
        intro β _
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset β (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_two]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat]
        change Polynomial.aeval x (coeffP β) * (y ^ β 0 * z ^ β 1) = _
        dsimp only [coeffP]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hα12 := (Finset.mem_filter.mp hα).2
        rw [Polynomial.aeval_monomial]
        change (P.coeff α).1 * x ^ α 0 * (y ^ β 0 * z ^ β 1) = _
        rw [hα12.1, hα12.2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
      · have hbi : supp2.biUnion (fun β => P.support.filter (fun α => α 1 = β 0 ∧ α 2 = β 1)) = P.support := by
          ext α; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hα, _⟩; exact hα
          · intro hα
            exact ⟨Finsupp.equivFunOnFinite.symm ![α 1, α 2],
              Finset.mem_image.mpr ⟨α, hα, rfl⟩, hα, rfl, rfl⟩
        rw [hbi]
        conv_rhs => rw [MvPolynomial.as_sum P, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset α (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_three]
        change _ = (P.coeff α).1 * (x ^ α 0 * y ^ α 1 * z ^ α 2)
        ring
      · intro β₁ _ β₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro α h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        apply hne; ext idx; fin_cases idx
        · exact h1'.1.symm.trans h2'.1
        · exact h1'.2.symm.trans h2'.2
    rw [h1, hP0]
  exact hyz Q hQ_ne hQ0

/-- **Unconditional Boundedness of 2D Khovanskii Points (`khovanskii_bounded_dim2`)**:
For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms`, every 2D Khovanskii point
`bstar : Fin 2 → N` over `M` lies in `(convexHullSubring hM hN ι)^2`! -/
theorem khovanskii_bounded_dim2 (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N)
    (bstar : Fin 2 → N)
    (Q : letI := mwField hM; Fin 2 → MvPolynomial (Fin (2 + 2)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin 2, aeval (expLiftRing (mExp (M := N)) 2 bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) 2
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    ∀ i : Fin 2, bstar i ∈ convexHullSubring hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro hQ0 hJdet
  -- Step 1: By `khovanskii_not_all_unbounded`, some nontrivial `ℚ`-linear combination lies in `V`!
  have hex_q : ∃ q : Fin 2 → ℚ, q ≠ 0 ∧
      (q 0 : N) * bstar 0 + (q 1 : N) * bstar 1 ∈ convexHullSubring hM hN ι := by
    by_contra hall
    push Not at hall
    apply khovanskii_not_all_unbounded hM hN ι (by norm_num : 0 < 2) bstar Q hQ0 hJdet
    intro q hqV
    rw [Fin.sum_univ_two] at hqV
    by_contra hq_ne
    exact hall q hq_ne hqV
  -- Step 2: Align coordinates via `khovanskii_dim2_align_bounded` so `zstar 1 ∈ V`!
  obtain ⟨zstar, Q', hQ'0, hQ'J, hz1V, hback⟩ :=
    khovanskii_dim2_align_bounded hM hN ι bstar Q hQ0 hJdet hex_q
  apply hback
  by_contra hω_notV
  -- Step 3: If `zstar 0, zstar 1` are `ℚ`-linearly dependent mod `M`, reduce to dim 1!
  by_cases hdep : ∃ (q : Fin 2 → ℚ) (m₀ : M), q ≠ 0 ∧
      ∑ i : Fin 2, (q i : N) * zstar i = embRingHom hM hN ι m₀
  · obtain ⟨wstar, Q1, hQ1_0, hQ1_J, hspan⟩ := khovanskii_reduce_linDep hM hN ι zstar Q' hQ'0 hQ'J hdep
    have hw0V : wstar 0 ∈ convexHullSubring hM hN ι :=
      khovanskii_bounded_dim1 hM hN ι wstar Q1 hQ1_0 hQ1_J
    obtain ⟨q0, c0, h0eq⟩ := hspan 0
    rw [Fin.sum_univ_one] at h0eq
    apply hω_notV
    rw [h0eq]
    have hq0V : (q0 0 : N) ∈ convexHullSubring hM hN ι := by
      have : (q0 0 : N) = embRingHom hM hN ι (q0 0 : M) := by rw [map_ratCast]
      rw [this]; exact emb_mem_convexHull hM hN ι _
    exact (convexHullSubring hM hN ι).add_mem (emb_mem_convexHull hM hN ι c0)
      ((convexHullSubring hM hN ι).mul_mem hq0V hw0V)
  -- Now `zstar 0` (`ω ∉ V`) and `zstar 1` (`u ∈ V`) are `ℚ`-linearly independent mod `M`!
  push Not at hdep
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  -- Helper: any `3`-element `AlgebraicIndependent C` subset of `{z0, z1, e^{z0}, e^{z1}}`
  -- contradicts `khovanskii_trdeg_le` (`≤ 2`)!
  have hcontra3 : ∀ (s : Finset (Fin 2 ⊕ Fin 2)), s.card = 3 →
      AlgebraicIndependent C (fun p : s => Sum.elim zstar (mExp (M := N) ∘ zstar) p.1) → False := by
    intro s hcard hind
    have hle := khovanskii_trdeg_le hM hN ι zstar Q' hQ'0 hQ'J s hind
    omega
  -- Helper: `ω ∉ V` is transcendental over `C`!
  have hω_trans : ∀ f : Polynomial C, f ≠ 0 → Polynomial.aeval (zstar 0) f ≠ 0 := by
    intro f hf_ne hf0
    obtain ⟨B, hB⟩ := poly_sign_atTop (f.map (Subfield.subtype C)) (by
      intro h0; apply hf_ne; apply Polynomial.ext; intro k
      have := congr_arg (fun p : Polynomial N => p.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact Subtype.ext this)
    -- Even simpler: every root of a nonzero polynomial over `C` lies in `V` (Cauchy root bound)!
    have hlc_ne : (f.leadingCoeff).1 ≠ 0 := fun h =>
      Polynomial.leadingCoeff_ne_zero.mpr hf_ne (Subtype.ext h)
    let Rval : N := 1 + (∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1|) / |(f.leadingCoeff).1|
    have hRmem : Rval ∈ C := by
      refine C.add_mem C.one_mem (C.div_mem (C.sum_mem fun k _ => ?_) ?_)
      · rcases le_total 0 (f.coeff k).1 with h | h
        · rw [abs_of_nonneg h]; exact (f.coeff k).2
        · rw [abs_of_nonpos h]; exact C.neg_mem (f.coeff k).2
      · rcases le_total 0 (f.leadingCoeff).1 with h | h
        · rw [abs_of_nonneg h]; exact (f.leadingCoeff).2
        · rw [abs_of_nonpos h]; exact C.neg_mem (f.leadingCoeff).2
    obtain ⟨Rm, hRm⟩ := hRmem
    have hω_gtR : Rval < |zstar 0| := by
      rw [← hRm]
      by_contra hle; push Not at hle; exact hω_notV ⟨Rm, hle⟩
    have hω_gt1 : 1 < |zstar 0| := by
      have hnn : 0 ≤ (∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1|) / |(f.leadingCoeff).1| :=
        div_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) (abs_nonneg _)
      dsimp [Rval] at hω_gtR; linarith
    cases hdeg : f.natDegree with
    | zero =>
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.aeval_C] at hf0
        exact hlc_ne (by rw [Polynomial.leadingCoeff, hdeg]; exact hf0)
    | succ d =>
        have hev : (f.leadingCoeff).1 * (zstar 0) ^ (d + 1) +
            ∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm] at hf0
          rw [Polynomial.leadingCoeff, hdeg]; exact hf0
        have htail : |∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k| ≤
            (∑ k ∈ Finset.range (d + 1), |(f.coeff k).1|) * |zstar 0| ^ d := by
          calc |∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k|
              ≤ ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1 * (zstar 0) ^ k| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1| * |zstar 0| ^ k :=
                Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
            _ ≤ ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1| * |zstar 0| ^ d :=
                Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ (le_of_lt hω_gt1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
            _ = (∑ k ∈ Finset.range (d + 1), |(f.coeff k).1|) * |zstar 0| ^ d := (Finset.sum_mul _ _ _).symm
        have htop : |(f.leadingCoeff).1| * |zstar 0| ^ (d + 1) =
            |∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k| := by
          have : (f.leadingCoeff).1 * (zstar 0) ^ (d + 1) =
              -(∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k) := by linarith
          rw [← abs_pow, ← abs_mul, this, abs_neg]
        have hlt_top : (∑ k ∈ Finset.range (d + 1), |(f.coeff k).1|) < |(f.leadingCoeff).1| * |zstar 0| := by
          have h1 : (∑ k ∈ Finset.range (d + 1), |(f.coeff k).1|) / |(f.leadingCoeff).1| < |zstar 0| := by
            dsimp [Rval] at hω_gtR; rw [hdeg] at hω_gtR; linarith
          have h2 := (div_lt_iff₀ (abs_pos.mpr hlc_ne)).mp h1
          linarith
        have hpow_pos : 0 < |zstar 0| ^ d := pow_pos (lt_trans zero_lt_one hω_gt1) d
        rw [pow_succ] at htop
        nlinarith
  -- Step 4: Case split on whether `res(zstar 1) ∈ resEmb(M)`!
  by_cases hres : ∃ c : M, ∀ m : M, 0 < m → |zstar 1 - ι c| < ι m
  · -- **Case B**: `zstar 1 = ι c + ε` with `ε ∈ m_V \ {0}`!
    obtain ⟨c, hε_infM⟩ := hres
    let ε : N := zstar 1 - ι c
    have hε_ne : ε ≠ 0 := by
      intro h0
      apply hdep ![0, 1] c (by intro h; have := congr_fun h 1; simp at this)
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Rat.cast_zero, zero_mul, Rat.cast_one, one_mul, zero_add]
      exact sub_eq_zero.mp h0
    -- Shift `zstar` to `z' = ![zstar 0, ε]`!
    obtain ⟨Q'', hQ''0, hQ''J⟩ := khovanskii_dim2_shift_y hM hN ι zstar c Q' hQ'0 hQ'J
    let z' : Fin 2 → N := ![zstar 0, ε]
    have hcontra3' : ∀ (s : Finset (Fin 2 ⊕ Fin 2)), s.card = 3 →
        AlgebraicIndependent C (fun p : s => Sum.elim z' (mExp (M := N) ∘ z') p.1) → False := by
      intro s hcard hind
      have hle := khovanskii_trdeg_le hM hN ι z' Q'' hQ''0 hQ''J s hind
      omega
    have hε_inf_C : ∀ a : C, 0 < a.1 → |ε| < a.1 := by
      intro ⟨a, ma, hma⟩ ha_pos
      have hma_pos : 0 < ma := by
        by_contra hle; push Not at hle
        have h1 : ι ma ≤ 0 := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hle
        have : a ≤ 0 := hma ▸ h1
        linarith
      exact hma ▸ hε_infM ma hma_pos
    -- Subcase split: is `ε` infinitesimal wrt `M(ω)` (`∀ c ∈ M_{>0}, ∀ d : ℕ, |ε| < ι c / |ω|^d`)?
    by_cases hinf_ω : ∀ (m : M) (d : ℕ), 0 < m → |ε| < ι m / |zstar 0| ^ d
    · -- **Subcase B1**: `ε` is infinitesimal wrt `K_ω := Subfield.closure (C.carrier ∪ {zstar 0})`!
      let Kω : Subfield N := Subfield.closure (C.carrier ∪ {zstar 0})
      have hC_le_Kω : C ≤ Kω := fun a ha => Subfield.subset_closure (Or.inl ha)
      have hω_mem_Kω : zstar 0 ∈ Kω := Subfield.subset_closure (Or.inr rfl)
      have hε_inf_Kω : ∀ a : Kω, 0 < a.1 → |ε| < a.1 := by
        -- Every nonzero element of `Kω` is a quotient `p(ω) / q(ω)` with `p, q ∈ Polynomial C` nonzero!
        -- Any nonzero `p(ω)` has `c_1 |ω|^d ≤ |p(ω)| ≤ c_2 |ω|^d`, so `|a| ≥ c / |ω|^d > |ε|`!
        have hpoly_lu : ∀ f : Polynomial C, f ≠ 0 →
            ∃ (c1 c2 : M), 0 < c1 ∧ 0 < c2 ∧
              ι c1 * |zstar 0| ^ f.natDegree ≤ |Polynomial.aeval (zstar 0) f| ∧
              |Polynomial.aeval (zstar 0) f| ≤ ι c2 * |zstar 0| ^ f.natDegree := by
          intro f hf_ne
          have hlc_ne : (f.leadingCoeff).1 ≠ 0 := fun h =>
            Polynomial.leadingCoeff_ne_zero.mpr hf_ne (Subtype.ext h)
          have hω_gt : ∀ m : M, ι m < |zstar 0| := fun m => by
            by_contra hle; push Not at hle; exact hω_notV ⟨m, hle⟩
          have hω_ge1 : 1 ≤ |zstar 0| := by
            have := hω_gt 1; rw [emb_one hM hN ι] at this; exact le_of_lt this
          have hlc_pos : 0 < |(f.leadingCoeff).1| := abs_pos.mpr hlc_ne
          -- Write `|f.leadingCoeff|` and `∑ |f.coeff k|` as elements of `M`!
          have habs_C : ∀ a : C, |a.1| ∈ C := fun a => by
            rcases le_total 0 a.1 with h | h
            · rw [abs_of_nonneg h]; exact a.2
            · rw [abs_of_nonpos h]; exact C.neg_mem a.2
          obtain ⟨mlc, hmlc⟩ := habs_C f.leadingCoeff
          have hmlc_pos : 0 < mlc := by
            by_contra hle; push Not at hle
            have : ι mlc ≤ 0 := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hle
            have : |(f.leadingCoeff).1| ≤ 0 := hmlc ▸ this
            linarith
          have hS_mem : ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1| ∈ C :=
            C.sum_mem fun k _ => habs_C (f.coeff k)
          obtain ⟨mS, hmS⟩ := hS_mem
          have hmS_nn : 0 ≤ mS := by
            by_contra hlt; push Not at hlt
            have h1 : ι mS < 0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlt
            have h2 : 0 ≤ ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1| :=
              Finset.sum_nonneg fun k _ => abs_nonneg _
            have : ι mS = ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1| := hmS
            linarith
          refine ⟨mlc / 2, mlc + mS + 1, by linarith, by linarith, ?_, ?_⟩
          · -- Lower bound: `|f(ω)| ≥ |lc| |ω|^d - S |ω|^{d-1} ≥ (|lc|/2) |ω|^d`!
            cases hd : f.natDegree with
            | zero =>
                have hev : Polynomial.aeval (zstar 0) f = (f.leadingCoeff).1 := by
                  conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
                  rw [Polynomial.aeval_C, Polynomial.leadingCoeff, hd]; rfl
                rw [hev, pow_zero, mul_one]
                have hhalf : ι (mlc / 2) = |(f.leadingCoeff).1| / 2 := by
                  change embRingHom hM hN ι (mlc / 2) = _
                  rw [map_div₀, map_ofNat]; exact congr_arg (· / 2) hmlc
                linarith
            | succ d =>
                have hev : Polynomial.aeval (zstar 0) f =
                    (f.leadingCoeff).1 * (zstar 0) ^ (d + 1) +
                      ∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k := by
                  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hd, Finset.sum_range_succ, add_comm]
                  rw [Polynomial.leadingCoeff, hd]; rfl
                have htail : |∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k| ≤
                    ι mS * |zstar 0| ^ d := by
                  rw [show ι mS = ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1| from by rw [← hd]; exact hmS]
                  calc |∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k|
                      ≤ ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1 * (zstar 0) ^ k| := Finset.abs_sum_le_sum_abs _ _
                    _ = ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1| * |zstar 0| ^ k :=
                        Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
                    _ ≤ ∑ k ∈ Finset.range (d + 1), |(f.coeff k).1| * |zstar 0| ^ d :=
                        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                          (pow_le_pow_right₀ hω_ge1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
                    _ = (∑ k ∈ Finset.range (d + 1), |(f.coeff k).1|) * |zstar 0| ^ d := (Finset.sum_mul _ _ _).symm
                have hgt_B : ι (2 * mS / mlc) < |zstar 0| := hω_gt _
                have hB_eq : ι (2 * mS / mlc) = 2 * ι mS / |(f.leadingCoeff).1| := by
                  change embRingHom hM hN ι (2 * mS / mlc) = _
                  rw [map_div₀, map_mul, map_ofNat]
                  exact congr_arg₂ (fun x y => 2 * x / y) rfl hmlc
                rw [hB_eq, div_lt_iff₀ hlc_pos] at hgt_B
                have hpow_nn : 0 ≤ |zstar 0| ^ d := pow_nonneg (abs_nonneg _) d
                have htri : |(f.leadingCoeff).1| * |zstar 0| ^ (d + 1) ≤
                    |Polynomial.aeval (zstar 0) f| + |∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k| := by
                  have hsub : (f.leadingCoeff).1 * (zstar 0) ^ (d + 1) =
                      Polynomial.aeval (zstar 0) f - ∑ k ∈ Finset.range (d + 1), (f.coeff k).1 * (zstar 0) ^ k := by linarith
                  rw [← abs_pow, ← abs_mul, hsub]; exact abs_sub _ _
                have hhalf : ι (mlc / 2) = |(f.leadingCoeff).1| / 2 := by
                  change embRingHom hM hN ι (mlc / 2) = _
                  rw [map_div₀, map_ofNat]; exact congr_arg (· / 2) hmlc
                rw [hhalf]
                rw [pow_succ] at htri ⊢
                nlinarith
          · -- Upper bound: `|f(ω)| ≤ (|lc| + S) |ω|^d ≤ ι(mlc + mS + 1) |ω|^d`!
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
            change |∑ k ∈ Finset.range f.natDegree, (f.coeff k).1 * (zstar 0) ^ k +
                (f.coeff f.natDegree).1 * (zstar 0) ^ f.natDegree| ≤ _
            have h1 : |∑ k ∈ Finset.range f.natDegree, (f.coeff k).1 * (zstar 0) ^ k| ≤
                ι mS * |zstar 0| ^ f.natDegree := by
              rw [show ι mS = ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1| from hmS]
              calc |∑ k ∈ Finset.range f.natDegree, (f.coeff k).1 * (zstar 0) ^ k|
                  ≤ ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1 * (zstar 0) ^ k| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1| * |zstar 0| ^ k :=
                    Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
                _ ≤ ∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1| * |zstar 0| ^ f.natDegree :=
                    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                      (pow_le_pow_right₀ hω_ge1 (le_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _)
                _ = (∑ k ∈ Finset.range f.natDegree, |(f.coeff k).1|) * |zstar 0| ^ f.natDegree := (Finset.sum_mul _ _ _).symm
            have h2 : |(f.coeff f.natDegree).1 * (zstar 0) ^ f.natDegree| = ι mlc * |zstar 0| ^ f.natDegree := by
              rw [abs_mul, abs_pow]; exact congr_arg (· * |zstar 0| ^ f.natDegree) hmlc.symm
            have hsum_emb : ι (mlc + mS + 1) = ι mlc + ι mS + 1 := by
              change embRingHom hM hN ι (mlc + mS + 1) = _
              rw [map_add, map_add, map_one]; rfl
            rw [hsum_emb]
            have hpow_nn : 0 ≤ |zstar 0| ^ f.natDegree := pow_nonneg (abs_nonneg _) _
            have htri := abs_add_le (∑ k ∈ Finset.range f.natDegree, (f.coeff k).1 * (zstar 0) ^ k)
              ((f.coeff f.natDegree).1 * (zstar 0) ^ f.natDegree)
            nlinarith
        -- Show every `a ∈ Kω` is `p(ω) / q(ω)` (`q ≠ 0`), hence if `0 < a` then `|ε| < a`!
        let fracSet : Subfield N :=
          { carrier := {x : N | ∃ p q : Polynomial C, q ≠ 0 ∧
              x * Polynomial.aeval (zstar 0) q = Polynomial.aeval (zstar 0) p}
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := fun ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
              ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, by
                simp only [map_add, map_mul]; linear_combination
                  Polynomial.aeval (zstar 0) q2 * h1 + Polynomial.aeval (zstar 0) q1 * h2⟩
            neg_mem' := fun ⟨p, q, hq, h⟩ => ⟨-p, q, hq, by simp only [map_neg]; linear_combination -h⟩
            mul_mem' := fun {x y} ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
              ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by
                simp only [map_mul]; linear_combination
                  (y * Polynomial.aeval (zstar 0) q2) * h1 + (Polynomial.aeval (zstar 0) p1) * h2⟩
            inv_mem' := fun {x} ⟨p, q, hq, h⟩ => by
              by_cases hx0 : x = 0
              · subst hx0; exact ⟨0, 1, one_ne_zero, by simp⟩
              · have hp_ne : p ≠ 0 := by
                  intro hp0; rw [hp0, map_zero] at h
                  exact mul_ne_zero hx0 (hω_trans q hq) h
                refine ⟨q, p, hp_ne, ?_⟩
                rw [inv_mul_eq_iff_eq_mul₀ hx0]; exact h.symm }
        have hKω_le : Kω ≤ fracSet := Subfield.closure_le.mpr fun x hx => by
          rcases hx with hxC | hx0
          · exact ⟨Polynomial.C ⟨x, hxC⟩, 1, one_ne_zero, by simp; rfl⟩
          · rw [Set.mem_singleton_iff] at hx0; subst hx0
            exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
        intro ⟨a, ha⟩ ha_pos
        obtain ⟨p, q, hq_ne, hpq⟩ := hKω_le ha
        have hp_ne : p ≠ 0 := by
          intro hp0; rw [hp0, map_zero] at hpq
          exact mul_ne_zero (ne_of_gt ha_pos) (hω_trans q hq_ne) hpq
        obtain ⟨c1, _, hc1_pos, _, hp_lo, _⟩ := hpoly_lu p hp_ne
        obtain ⟨_, c2, _, hc2_pos, _, hq_hi⟩ := hpoly_lu q hq_ne
        have hq_pos : 0 < |Polynomial.aeval (zstar 0) q| := abs_pos.mpr (hω_trans q hq_ne)
        have ha_ge : ι (c1 / c2) / |zstar 0| ^ q.natDegree ≤ a := by
          have h1 : |a| * |Polynomial.aeval (zstar 0) q| = |Polynomial.aeval (zstar 0) p| := by
            rw [← abs_mul, hpq]
          rw [abs_of_pos ha_pos] at h1
          have hω_ge1 : 1 ≤ |zstar 0| := by
            have : ι (1 : M) < |zstar 0| := by
              by_contra hle; push Not at hle; exact hω_notV ⟨1, hle⟩
            rw [emb_one hM hN ι] at this; exact le_of_lt this
          have hp1 : ι c1 ≤ |Polynomial.aeval (zstar 0) p| :=
            le_trans (le_mul_of_one_le_right (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt hc1_pos))
              (one_le_pow₀ hω_ge1)) hp_lo
          have hc2_pos_N : (0 : N) < ι c2 := by
            rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc2_pos
          have hden_pos : 0 < ι c2 * |zstar 0| ^ q.natDegree :=
            mul_pos hc2_pos_N (pow_pos (lt_of_lt_of_le zero_lt_one hω_ge1) _)
          have hdiv_eq : ι (c1 / c2) / |zstar 0| ^ q.natDegree = ι c1 / (ι c2 * |zstar 0| ^ q.natDegree) := by
            have : ι (c1 / c2) = ι c1 / ι c2 := by
              change embRingHom hM hN ι (c1 / c2) = _; rw [map_div₀]; rfl
            rw [this, div_div]
          rw [hdiv_eq, div_le_iff₀ hden_pos]
          calc ι c1 ≤ a * |Polynomial.aeval (zstar 0) q| := h1 ▸ hp1
            _ ≤ a * (ι c2 * |zstar 0| ^ q.natDegree) := mul_le_mul_of_nonneg_left hq_hi (le_of_lt ha_pos)
        exact lt_of_lt_of_le (hinf_ω (c1 / c2) q.natDegree (div_pos hc1_pos hc2_pos)) ha_ge
      -- By `exp_infinitesimal_transcendental` over `Kω`, `{ε, mExp ε}` is alg. indep. over `Kω`!
      have hind3 : AlgebraicIndependent C ![zstar 0, ε, mExp ε] :=
        algIndep_triple_of_base_pair C Kω hC_le_Kω (zstar 0) ε (mExp ε) hω_mem_Kω hω_trans
          (fun P hP_ne hP0 => by
            apply exp_infinitesimal_transcendental hN Kω ε hε_ne hε_inf_Kω P hP_ne
            have hfn : expLiftRing (mExp (M := N)) 1 (fun _ => ε) =
                (fun i : Fin (1 + 1) => if i = 0 then ε else mExp ε) := by
              funext i; fin_cases i <;> rfl
            rw [hfn]; exact hP0)
      -- Embed `![zstar 0, ε, mExp ε]` into `s = {inl 0, inl 1, inr 1}` (card = 3)!
      let s : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inr 1}
      have hs_card : s.card = 3 := by decide
      apply hcontra3' s hs_card
      let e : s ↪ Fin 3 :=
        ⟨fun p => match p.1 with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | _ => 2,
         fun p₁ p₂ h => by
           rcases p₁ with ⟨x₁, hx₁⟩; rcases p₂ with ⟨x₂, hx₂⟩
           ext
           simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
           rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> simp_all⟩
      have hcomp : (fun p : s => Sum.elim z' (mExp (M := N) ∘ z') p.1) =
          ![zstar 0, ε, mExp ε] ∘ e := by
        funext ⟨x, hx⟩
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      rw [hcomp]
      exact hind3.comp e e.injective
    · -- **Subcase B2**: `∃ c0 : M, ∃ d0 : ℕ, 0 < c0 ∧ ι c0 / |zstar 0| ^ d0 ≤ |ε|`!
      push Not at hinf_ω
      obtain ⟨c0, d0, hc0_pos, hε_ge⟩ := hinf_ω
      -- `{ε, mExp ε}` is algebraically independent over `C` (by `exp_infinitesimal_transcendental`),
      -- AND every nonzero element of `Kε := Subfield.closure (C.carrier ∪ {ε, mExp ε})` is bounded by
      -- `ι c * |zstar 0| ^ d` (by `exp_infinitesimal_lower_bound`!), so `mExp (zstar 0)` is transcendental
      -- over `Kε` by `mExp_transcendental_of_poly_bounded`!
      have hind_ε : AlgebraicIndependent C ![ε, mExp ε] := by
        rw [algebraicIndependent_iff]
        intro P hP0
        by_contra hP_ne
        apply exp_infinitesimal_transcendental hN C ε hε_ne hε_inf_C P hP_ne
        have hfn : expLiftRing (mExp (M := N)) 1 (fun _ => ε) = ![ε, mExp ε] := by
          funext i; fin_cases i <;> rfl
        rw [hfn]; exact hP0
      let Kε : Subfield N := Subfield.closure (C.carrier ∪ {ε, mExp ε})
      have hC_le_Kε : C ≤ Kε := fun a ha => Subfield.subset_closure (Or.inl ha)
      have hε_mem_Kε : ε ∈ Kε := Subfield.subset_closure (Or.inr (Or.inl rfl))
      have heε_mem_Kε : mExp ε ∈ Kε := Subfield.subset_closure (Or.inr (Or.inr rfl))
      have hKε_bound : ∀ a : Kε, a ≠ 0 → ∃ (c : M) (d : ℕ), 0 < c ∧ |a.1| ≤ ι c * |zstar 0| ^ d := by
        have hω_gt : ∀ m : M, ι m < |zstar 0| := fun m => by
          by_contra hle; push Not at hle; exact hω_notV ⟨m, hle⟩
        have hω_ge1 : 1 ≤ |zstar 0| := by
          have := hω_gt 1; rw [emb_one hM hN ι] at this; exact le_of_lt this
        have hω_pos : 0 < |zstar 0| := lt_of_lt_of_le zero_lt_one hω_ge1
        -- Every `a ∈ Kε` is `P(ε, e^ε) / Q(ε, e^ε)` with `Q ≠ 0`!
        let fracSet : Subfield N :=
          { carrier := {x : N | ∃ P Q : MvPolynomial (Fin (1 + 1)) C, Q ≠ 0 ∧
              x * MvPolynomial.aeval ![ε, mExp ε] Q = MvPolynomial.aeval ![ε, mExp ε] P}
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := fun ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
              ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, by
                simp only [map_add, map_mul]; linear_combination
                  MvPolynomial.aeval ![ε, mExp ε] q2 * h1 + MvPolynomial.aeval ![ε, mExp ε] q1 * h2⟩
            neg_mem' := fun ⟨p, q, hq, h⟩ => ⟨-p, q, hq, by simp only [map_neg]; linear_combination -h⟩
            mul_mem' := fun {x y} ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
              ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by
                simp only [map_mul]; linear_combination
                  (y * MvPolynomial.aeval ![ε, mExp ε] q2) * h1 + (MvPolynomial.aeval ![ε, mExp ε] p1) * h2⟩
            inv_mem' := fun {x} ⟨p, q, hq, h⟩ => by
              by_cases hx0 : x = 0
              · subst hx0; exact ⟨0, 1, one_ne_zero, by simp⟩
              · have hq_ev_ne : MvPolynomial.aeval ![ε, mExp ε] q ≠ 0 :=
                  fun h0 => hq (algebraicIndependent_iff.mp hind_ε q h0)
                have hp_ne : p ≠ 0 := by
                  intro hp0; rw [hp0, map_zero] at h
                  exact mul_ne_zero hx0 hq_ev_ne h
                refine ⟨q, p, hp_ne, ?_⟩
                rw [inv_mul_eq_iff_eq_mul₀ hx0]; exact h.symm }
        have hKε_le : Kε ≤ fracSet := Subfield.closure_le.mpr fun x hx => by
          rcases hx with hxC | hx1 | hx2
          · exact ⟨MvPolynomial.C ⟨x, hxC⟩, 1, one_ne_zero, by simp; rfl⟩
          · subst hx1
            exact ⟨MvPolynomial.X 0, 1, one_ne_zero, by simp⟩
          · rw [Set.mem_singleton_iff] at hx2; subst hx2
            exact ⟨MvPolynomial.X 1, 1, one_ne_zero, by simp⟩
        -- Upper bound `|aeval ![ε, mExp ε] P| ≤ ι B` for any `P` (since `|ε| ≤ 1`, `|mExp ε| ≤ 4`)!
        have hε_le1 : |ε| ≤ 1 := le_of_lt (hε_inf_C 1 zero_lt_one)
        have heε_le4 : |mExp ε| ≤ 4 := by
          rw [abs_of_pos (mw_exp_pos hN ε)]
          exact le_trans (mExp_mono hN (abs_le.mp hε_le1).2) (mExp_one_le_four hN)
        have hpoly_hi : ∀ P : MvPolynomial (Fin (1 + 1)) C, ∃ B : M, 0 < B ∧
            |MvPolynomial.aeval ![ε, mExp ε] P| ≤ ι B := by
          intro P
          have hB_mem : 1 + ∑ α ∈ P.support, |(P.coeff α).1| * (4 : N) ^ (α 1) ∈ C := by
            refine C.add_mem C.one_mem (C.sum_mem fun α _ => C.mul_mem ?_ (C.pow_mem (natCast_mem C 4) _))
            rcases le_total 0 (P.coeff α).1 with h | h
            · rw [abs_of_nonneg h]; exact (P.coeff α).2
            · rw [abs_of_nonpos h]; exact C.neg_mem (P.coeff α).2
          obtain ⟨B, hB⟩ := hB_mem
          have hB_pos : 0 < B := by
            by_contra hle; push Not at hle
            have h1 : ι B ≤ 0 := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hle
            have h2 : 0 ≤ ∑ α ∈ P.support, |(P.coeff α).1| * (4 : N) ^ (α 1) :=
              Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) _)
            have : ι B = 1 + ∑ α ∈ P.support, |(P.coeff α).1| * (4 : N) ^ (α 1) := hB
            linarith
          refine ⟨B, hB_pos, ?_⟩
          rw [show ι B = 1 + ∑ α ∈ P.support, |(P.coeff α).1| * (4 : N) ^ (α 1) from hB]
          conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
          calc |∑ α ∈ P.support, MvPolynomial.aeval ![ε, mExp ε] (MvPolynomial.monomial α (P.coeff α))|
              ≤ ∑ α ∈ P.support, |MvPolynomial.aeval ![ε, mExp ε] (MvPolynomial.monomial α (P.coeff α))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ α ∈ P.support, |(P.coeff α).1| * (4 : N) ^ (α 1) := by
                refine Finset.sum_le_sum fun α _ => ?_
                rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset α (Finset.subset_univ _) _
                  (fun _ _ => pow_zero _), Fin.prod_univ_two]
                change |(P.coeff α).1 * (ε ^ α 0 * (mExp ε) ^ α 1)| ≤ _
                rw [abs_mul, abs_mul, abs_pow, abs_pow]
                have h1 : |ε| ^ α 0 ≤ 1 := pow_le_one₀ (abs_nonneg _) hε_le1
                have h2 : |mExp ε| ^ α 1 ≤ (4 : N) ^ α 1 := pow_le_pow_left₀ (abs_nonneg _) heε_le4 _
                have h3 : |ε| ^ α 0 * |mExp ε| ^ α 1 ≤ (4 : N) ^ α 1 := by
                  calc |ε| ^ α 0 * |mExp ε| ^ α 1 ≤ 1 * (4 : N) ^ α 1 :=
                        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) zero_le_one
                    _ = (4 : N) ^ α 1 := one_mul _
                exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
            _ ≤ 1 + ∑ α ∈ P.support, |(P.coeff α).1| * (4 : N) ^ (α 1) := by linarith
        intro ⟨a, ha⟩ ha_ne
        obtain ⟨P, Qp, hQp_ne, hPQ⟩ := hKε_le ha
        obtain ⟨BP, hBP_pos, hBP_le⟩ := hpoly_hi P
        have hfn : expLiftRing (mExp (M := N)) 1 (fun _ => ε) = ![ε, mExp ε] := by
          funext i; fin_cases i <;> rfl
        obtain ⟨⟨cQ, mQ, hmQ⟩, r, hcQ_pos, hQp_lo⟩ := exp_infinitesimal_lower_bound hN C ε hε_ne hε_inf_C Qp hQp_ne
        rw [hfn] at hQp_lo
        have hmQ_pos : 0 < mQ := by
          by_contra hle; push Not at hle
          have h1 : ι mQ ≤ 0 := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hle
          have : cQ ≤ 0 := hmQ ▸ h1
          linarith
        have hQp_lo2 : ι (mQ * c0 ^ r) / |zstar 0| ^ (d0 * r) ≤ |MvPolynomial.aeval ![ε, mExp ε] Qp| := by
          have hc0_pos_N : (0 : N) < ι c0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc0_pos
          have hmQ_pos_N : (0 : N) < ι mQ := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hmQ_pos
          have hpow_ge : (ι c0 / |zstar 0| ^ d0) ^ r ≤ |ε| ^ r :=
            pow_le_pow_left₀ (div_nonneg (le_of_lt hc0_pos_N) (pow_nonneg (le_of_lt hω_pos) _)) hε_ge r
          rw [div_pow, ← pow_mul] at hpow_ge
          have hemb : ι (mQ * c0 ^ r) = cQ * (ι c0) ^ r := by
            change embRingHom hM hN ι (mQ * c0 ^ r) = _
            rw [map_mul, map_pow, hmQ]; rfl
          rw [hemb, mul_div_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hcQ_pos)) hQp_lo
        have hQp_pos : 0 < |MvPolynomial.aeval ![ε, mExp ε] Qp| :=
          lt_of_lt_of_le (div_pos (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι (mul_pos hmQ_pos (pow_pos hc0_pos r)))
            (pow_pos hω_pos _)) hQp_lo2
        refine ⟨BP / (mQ * c0 ^ r), d0 * r, div_pos hBP_pos (mul_pos hmQ_pos (pow_pos hc0_pos r)), ?_⟩
        have hmul_eq : |a| * |MvPolynomial.aeval ![ε, mExp ε] Qp| = |MvPolynomial.aeval ![ε, mExp ε] P| := by
          rw [← abs_mul, hPQ]
        have hemb_div : ι (BP / (mQ * c0 ^ r)) = ι BP / ι (mQ * c0 ^ r) := by
          change embRingHom hM hN ι (BP / (mQ * c0 ^ r)) = _; rw [map_div₀]; rfl
        have hmQc_pos : (0 : N) < ι (mQ * c0 ^ r) := by
          rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι (mul_pos hmQ_pos (pow_pos hc0_pos r))
        have hle1 : |a| * (ι (mQ * c0 ^ r) / |zstar 0| ^ (d0 * r)) ≤ ι BP := by
          calc |a| * (ι (mQ * c0 ^ r) / |zstar 0| ^ (d0 * r))
              ≤ |a| * |MvPolynomial.aeval ![ε, mExp ε] Qp| := mul_le_mul_of_nonneg_left hQp_lo2 (abs_nonneg _)
            _ = |MvPolynomial.aeval ![ε, mExp ε] P| := hmul_eq
            _ ≤ ι BP := hBP_le
        rw [hemb_div, div_mul_eq_mul_div, le_div_iff₀ hmQc_pos]
        have hpow_pos : 0 < |zstar 0| ^ (d0 * r) := pow_pos hω_pos _
        have hle2 := mul_le_mul_of_nonneg_right hle1 (le_of_lt hpow_pos)
        rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpow_pos)] at hle2
        exact hle2
      have htrans_eω := mExp_transcendental_of_poly_bounded hM hN ι (zstar 0) hω_notV Kε hKε_bound
      have hind3 : AlgebraicIndependent C ![ε, mExp ε, mExp (zstar 0)] :=
        algIndep_triple_of_pair_trans C Kε hC_le_Kε ε (mExp ε) (mExp (zstar 0)) hε_mem_Kε heε_mem_Kε
          hind_ε htrans_eω
      let s : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr 1, Sum.inr 0}
      have hs_card : s.card = 3 := by decide
      apply hcontra3' s hs_card
      let e : s ↪ Fin 3 :=
        ⟨fun p => match p.1 with | Sum.inl 1 => 0 | Sum.inr 1 => 1 | _ => 2,
         fun p₁ p₂ h => by
           rcases p₁ with ⟨x₁, hx₁⟩; rcases p₂ with ⟨x₂, hx₂⟩
           ext
           simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
           rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> simp_all⟩
      have hcomp : (fun p : s => Sum.elim z' (mExp (M := N) ∘ z') p.1) =
          ![ε, mExp ε, mExp (zstar 0)] ∘ e := by
        funext ⟨x, hx⟩
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      rw [hcomp]
      exact hind3.comp e e.injective
  · -- **Case A**: `res(zstar 1) ∉ resEmb(M)`!
    -- Then EVERY nonzero `g ∈ Polynomial C` satisfies `g(zstar 1) ∈ V^×` (bounded BOTH above and below by `M_{>0}`!),
    -- so `{zstar 1, zstar 0, mExp (zstar 0)}` is algebraically independent over `C`!
    push Not at hres
    -- Step A1: Every nonzero `g : Polynomial C` has `g(zstar 1) ∉ m_V` (because `M` is RCF, so `res(zstar 1)`
    -- cannot be algebraic over `M`, otherwise `res(zstar 1) ∈ resEmb(M)`!)
    have hres_trans : ∀ g : Polynomial C, g ≠ 0 →
        ¬(∀ m : M, 0 < m → |Polynomial.aeval (zstar 1) g| < ι m) := by
      intro g hg_ne hg_inf
      -- Lift `g` to `gM : Polynomial M` via `embRingHom`!
      have hex_gM : ∃ gM : Polynomial M, gM ≠ 0 ∧
          ∀ k, (g.coeff k).1 = embRingHom hM hN ι (gM.coeff k) := by
        choose coeffM hcoeffM using fun k => (g.coeff k).2
        let gM : Polynomial M := ∑ k ∈ g.support, Polynomial.monomial k (coeffM k)
        have hgM_coeff : ∀ k, embRingHom hM hN ι (gM.coeff k) = (g.coeff k).1 := fun k => by
          dsimp only [gM]
          rw [← Polynomial.lcoeff_apply (R := M), map_sum, map_sum]
          by_cases hk : k ∈ g.support
          · rw [Finset.sum_eq_single k]
            · simp [hcoeffM k]
            · intro j _ hjk; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hjk.symm, map_zero]
            · intro h; exact absurd hk h
          · rw [Polynomial.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjk : j ≠ k := fun h => hk (h ▸ hj)
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ hjk.symm, map_zero]
        have hgM_ne : gM ≠ 0 := by
          obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hg_ne
          intro h0
          have hc := hgM_coeff k
          rw [h0, Polynomial.coeff_zero, map_zero] at hc
          exact Polynomial.mem_support_iff.mp hk (Subtype.ext hc.symm)
        exact ⟨gM, hgM_ne, fun k => (hgM_coeff k).symm⟩
      obtain ⟨gM, hgM_ne, hgM_eq⟩ := hex_gM
      -- `gM` has a root in `N`? Wait: `gM(zstar 1) ∈ m_V`!
      -- Even better: `gM` is a nonzero polynomial in `M[X]`, and `|gM(zstar 1)| < c` for ALL `c ∈ M_{>0}`!
      -- By `mw_min_sum_sq_on_box` in `M` on `[-R, R]` (where `|zstar 1| ≤ ι R`),
      -- `min_{x ∈ [-R, R] ∩ M} gM(x)^2 = 0`?!
      -- NO! Wait: `gM(zstar 1) ∈ m_V` means `|gM(zstar 1)| < ε` for ALL `ε ∈ M_{>0}`!
      -- Apply `mw_rcf_sign_ec` (`RealExpRCF`!) or `expPoly1D_zeros_in_M` (`RealExpDim1`!):
      -- Wait: `gM` has FINITELY MANY roots in `M` (say `r_1, ..., r_k ∈ M`), and ALL roots of `gM` in `N` are in `M`
      -- (by `expPoly1D_zeros_in_M`!), AND `gM(x) - (gM(zstar 1))`? No:
      -- Look at `min_{x ∈ [-R, R] ∩ M} gM(x)^2`: if `zstar 1 - ι r_j ∉ m_V` for all roots `r_j ∈ M` of `gM`,
      -- then `∃ δ ∈ M_{>0}` such that `|zstar 1 - ι r_j| ≥ ι δ` for ALL roots `r_j ∈ M` of `gM`!
      -- On the compact set `S = {x ∈ [-R, R] | ∀ j, |x - r_j| ≥ δ}` in `M`, `gM(x)^2 > 0` EVERYWHERE,
      -- so `μ := min_{x ∈ S} gM(x)^2 > 0` (`μ ∈ M`), AND by `mw_rcf_sign_ec`, `∀ x ∈ S(N), gM(x)^2 ≥ μ`!!
      -- Contradicting `gM(zstar 1)^2 ∈ m_V < μ`!!
      -- WAIT A SECOND: we don't even need `mw_rcf_sign_ec` — in 1D, `gM'` has finitely many roots in `M`,
      -- so on each closed interval `[a, b] ⊆ [-R, R]` avoiding roots of `gM`, `gM` is bounded away from `0` by
      -- `min |gM(c)|` over the finitely many endpoints and roots of `gM'` (ALL in `M` by `expPoly1D_zeros_in_M`)!!
      obtain ⟨Rm, hRm⟩ := hz1V
      -- Use `expPoly1D_zeros_in_M` to show all roots of `gM` and `gM.derivative` in `N` are in `ι(M)`!
      -- Actually, even simpler: prove by induction on `gM.natDegree` that if `gM(z) ∈ m_V` with `z ∈ V`,
      -- then `∃ c : M, z - ι c ∈ m_V`!
      -- Wait: if `gM(z) ∈ m_V` and `gM'(z) ∈ m_V`, apply IH to `gM'`!
      -- If `gM(z) ∈ m_V` and `gM'(z) ∉ m_V` (`|gM'(z)| ≥ ι c0 > 0`), then `gM` has a root in `N`
      -- within `m_V` of `z` (by 1D IVT on `[z - δ, z + δ]` where `δ = 2 |gM(z)| / ι c0 ∈ m_V`!!),
      -- AND every root of `gM` in `N` is in `ι(M)` (by `expPoly1D_zeros_in_M`!)!!
      have hroot_inf : ∀ (d : ℕ) (p : Polynomial M), p.natDegree ≤ d → p ≠ 0 →
          (∀ m : M, 0 < m → |(p.map (embRingHom hM hN ι)).eval (zstar 1)| < ι m) →
          ∃ c : M, ∀ m : M, 0 < m → |zstar 1 - ι c| < ι m := by
        intro d
        induction d with
        | zero =>
            intro p hdeg hp_ne hpinf
            have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
            have hc_ne : p.coeff 0 ≠ 0 := by
              rw [← h0]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.map_C, Polynomial.eval_C] at hpinf
            have hlt := hpinf |p.coeff 0| (abs_pos.mpr hc_ne)
            have habs : |embRingHom hM hN ι (p.coeff 0)| = ι |p.coeff 0| := by
              rcases le_total 0 (p.coeff 0) with h | h
              · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h)]; rfl
              · rw [abs_of_nonpos h, abs_of_nonpos (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h),
                  emb_neg hM hN ι]; rfl
            linarith
        | succ d ih =>
            intro p hdeg hp_ne hpinf
            by_cases hle : p.natDegree ≤ d
            · exact ih p hle hp_ne hpinf
            · have hdeg_eq : p.natDegree = d + 1 := by omega
              have hp'_ne : p.derivative ≠ 0 := by
                intro h0; have := Polynomial.derivative_eq_zero.mp h0; omega
              have hp'_deg : p.derivative.natDegree ≤ d := by
                have := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
                omega
              by_cases hp'inf : ∀ m : M, 0 < m → |(p.derivative.map (embRingHom hM hN ι)).eval (zstar 1)| < ι m
              · exact ih p.derivative hp'_deg hp'_ne hp'inf
              · -- `|(p.map ι)'(zstar 1)| ≥ ι c0 > 0` while `|(p.map ι)(zstar 1)| ∈ m_V`:
                -- By 1D Taylor bound + IVT on `[zstar 1 - δ, zstar 1 + δ]` (`δ ∈ m_V`), `p.map ι` has a root `r ∈ N`
                -- with `|r - zstar 1| ≤ δ ∈ m_V`, and by `expPoly1D_zeros_in_M`, `r = ι c` for some `c : M`!
                push Not at hp'inf
                obtain ⟨c0, hc0_pos, hc0_le⟩ := hp'inf
                let pN : Polynomial N := p.map (embRingHom hM hN ι)
                have hpN_deriv : pN.derivative = p.derivative.map (embRingHom hM hN ι) :=
                  Polynomial.derivative_map p (embRingHom hM hN ι)
                -- Get quadratic Taylor bound for `pN` on `[zstar 1 - 1, zstar 1 + 1]`!
                let pMv : MvPolynomial (Fin (1 + 1)) M := Polynomial.aeval (MvPolynomial.X 0) p
                let pMvN : MvPolynomial (Fin (1 + 1)) N := MvPolynomial.map (embRingHom hM hN ι) pMv
                have hmap_poly : ∀ q : Polynomial M,
                    MvPolynomial.map (embRingHom hM hN ι) (Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1))) q) =
                      Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1))) (q.map (embRingHom hM hN ι)) := by
                  intro q
                  induction q using Polynomial.induction_on with
                  | C a => simp [MvPolynomial.algebraMap_eq]
                  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.map_add, map_add, ih₁, ih₂]
                  | monomial k a _ => simp [MvPolynomial.algebraMap_eq]
                have hev_pMvN : ∀ x : N, ev1 hN pMvN x = pN.eval x := by
                  intro x
                  have hmap_eq : pMvN = Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1))) pN := hmap_poly p
                  rw [hmap_eq]
                  -- Evaluate `Polynomial.aeval (X 0) pN` at `x`:
                  induction pN using Polynomial.induction_on with
                  | C a => rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.eval_C, ev1_C]
                  | add f₁ f₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ev1_add, ih₁, ih₂]
                  | monomial k a _ =>
                      rw [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.aeval_X,
                        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                        ev1_mul, ev1_C]
                      congr 1
                      have hpow : ∀ m : ℕ, ev1 hN (MvPolynomial.X (0 : Fin (1 + 1)) ^ m) x = x ^ m := by
                        intro m; induction m with
                        | zero => simp [ev1]
                        | succ m ihm => rw [pow_succ, pow_succ, ev1_mul, ev1_X0, ihm]
                      exact hpow (k + 1)
                have hderiv_pMvN : ∀ x : N, ev1 hN (expPDerivRing 1 0 pMvN) x = pN.derivative.eval x := by
                  intro x
                  have hmap_eq : pMvN = Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1))) pN := hmap_poly p
                  rw [hmap_eq]
                  have hpd : expPDerivRing 1 0
                        (Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1)) : MvPolynomial (Fin (1 + 1)) N) pN) =
                      Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1)) : MvPolynomial (Fin (1 + 1)) N) pN.derivative := by
                    induction pN using Polynomial.induction_on with
                    | C a => simp [expPDerivRing, MvPolynomial.algebraMap_eq]
                    | add f₁ f₂ ih₁ ih₂ =>
                        simp only [expPDerivRing, map_add, mul_add] at ih₁ ih₂ ⊢; linear_combination ih₁ + ih₂
                    | monomial k a _ =>
                        have hleib : ∀ A B : MvPolynomial (Fin (1 + 1)) N,
                            expPDerivRing 1 0 (A * B) = A * expPDerivRing 1 0 B + B * expPDerivRing 1 0 A := fun A B => by
                          simp only [expPDerivRing, Derivation.leibniz, smul_eq_mul]; ring
                        have h0 : expPDerivRing 1 0 (MvPolynomial.C a : MvPolynomial (Fin (1 + 1)) N) = 0 := by
                          simp [expPDerivRing]
                        have hX0 : expPDerivRing 1 0 (MvPolynomial.X (0 : Fin (1 + 1)) : MvPolynomial (Fin (1 + 1)) N) = 1 := by
                          simp [expPDerivRing, MvPolynomial.pderiv_X]
                        have hpow : ∀ m : ℕ, expPDerivRing 1 0 ((MvPolynomial.X (0 : Fin (1 + 1)) : MvPolynomial (Fin (1 + 1)) N) ^ m) =
                            (m : MvPolynomial (Fin (1 + 1)) N) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ (m - 1) := by
                          intro m; induction m with
                          | zero => simp [expPDerivRing]
                          | succ r ihr =>
                              rw [pow_succ, hleib, ihr, hX0, mul_one, Nat.add_sub_cancel]
                              cases r with
                              | zero => simp
                              | succ r' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
                        simp only [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
                          Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
                          zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
                        rw [hleib, h0, mul_zero, add_zero, hpow (k + 1)]
                        simp only [Nat.add_sub_cancel, map_natCast]
                  rw [hpd]
                  induction pN.derivative using Polynomial.induction_on with
                  | C a => rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.eval_C, ev1_C]
                  | add f₁ f₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ev1_add, ih₁, ih₂]
                  | monomial k a _ =>
                      rw [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.aeval_X,
                        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                        ev1_mul, ev1_C]
                      congr 1
                      have hpow : ∀ m : ℕ, ev1 hN (MvPolynomial.X (0 : Fin (1 + 1)) ^ m) x = x ^ m := by
                        intro m; induction m with
                        | zero => simp [ev1, expLiftRing]
                        | succ m ihm => rw [pow_succ, pow_succ, ev1_mul, ev1_X0, ihm]
                      exact hpow (k + 1)
                -- Compute explicit `CM ∈ M` for `p`: for `|h| ≤ 1`:
                -- `|p(z + h) - p(z) - p'(z) h| ≤ CM * h^2`!
                have hCM_tay : ∃ CM : M, 0 < CM ∧ ∀ h : N, |h| ≤ 1 →
                    |pN.eval (zstar 1 + h) - pN.eval (zstar 1) - pN.derivative.eval (zstar 1) * h| ≤
                      ι CM * h ^ 2 := by
                  have hRm_nn : (0 : N) ≤ ι Rm := le_trans (abs_nonneg _) hRm
                  have hR2 : (1 : N) ≤ ι Rm + 2 := by linarith
                  have hpow_lip : ∀ (r : ℕ) (h : N), |h| ≤ 1 →
                      |(zstar 1 + h) ^ r - (zstar 1) ^ r| ≤ (r : N) * (ι Rm + 2) ^ r * |h| := by
                    intro r h hh
                    induction r with
                    | zero => simp
                    | succ j ihj =>
                        have h1' : (zstar 1 + h) ^ (j + 1) - (zstar 1) ^ (j + 1) =
                            (zstar 1 + h) * ((zstar 1 + h) ^ j - (zstar 1) ^ j) + h * (zstar 1) ^ j := by ring
                        rw [h1']
                        have hzh : |zstar 1 + h| ≤ ι Rm + 2 := by linarith [abs_add_le (zstar 1) h]
                        have hzj : |zstar 1| ^ j ≤ (ι Rm + 2) ^ j :=
                          pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
                        calc |(zstar 1 + h) * ((zstar 1 + h) ^ j - (zstar 1) ^ j) + h * (zstar 1) ^ j|
                            ≤ |(zstar 1 + h) * ((zstar 1 + h) ^ j - (zstar 1) ^ j)| + |h * (zstar 1) ^ j| :=
                              abs_add_le _ _
                          _ = |zstar 1 + h| * |(zstar 1 + h) ^ j - (zstar 1) ^ j| + |h| * |zstar 1| ^ j := by
                              rw [abs_mul, abs_mul, abs_pow]
                          _ ≤ (ι Rm + 2) * ((j : N) * (ι Rm + 2) ^ j * |h|) + |h| * (ι Rm + 2) ^ j := by
                              nlinarith [abs_nonneg ((zstar 1 + h) ^ j - (zstar 1) ^ j), abs_nonneg h]
                          _ ≤ ((j + 1 : ℕ) : N) * (ι Rm + 2) ^ (j + 1) * |h| := by
                              have h1le : |h| * (ι Rm + 2) ^ j ≤ |h| * ((ι Rm + 2) ^ j * (ι Rm + 2)) :=
                                mul_le_mul_of_nonneg_left
                                  (le_mul_of_one_le_right (pow_nonneg (by linarith) j) hR2) (abs_nonneg h)
                              push_cast; rw [pow_succ]; linarith
                  have hmono : ∀ (k : ℕ) (h : N), |h| ≤ 1 →
                      |(zstar 1 + h) ^ k - (zstar 1) ^ k - (k : N) * (zstar 1) ^ (k - 1) * h| ≤
                        ((k : N) ^ 2 * (ι Rm + 2) ^ k) * h ^ 2 := by
                    intro k h hh
                    induction k with
                    | zero => simp
                    | succ m ihm =>
                        cases m with
                        | zero => simp; positivity
                        | succ m' =>
                            have hsplit : (zstar 1 + h) ^ (m' + 2) - (zstar 1) ^ (m' + 2) -
                                ((m' + 2 : ℕ) : N) * (zstar 1) ^ (m' + 1) * h =
                                zstar 1 * ((zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1) -
                                  ((m' + 1 : ℕ) : N) * (zstar 1) ^ m' * h) +
                                h * ((zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1)) := by
                              push_cast; rw [pow_succ (zstar 1 + h), pow_succ (zstar 1)]; ring
                            rw [show m' + 1 + 1 - 1 = m' + 1 from rfl, hsplit]
                            have hlip := hpow_lip (m' + 1) h hh
                            have htri : |zstar 1 * ((zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1) -
                                  ((m' + 1 : ℕ) : N) * (zstar 1) ^ m' * h) +
                                h * ((zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1))| ≤
                                |zstar 1| * |(zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1) -
                                  ((m' + 1 : ℕ) : N) * (zstar 1) ^ m' * h| +
                                |h| * |(zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1)| := by
                              calc _ ≤ |zstar 1 * _| + |h * _| := abs_add_le _ _
                                _ = _ := by rw [abs_mul, abs_mul]
                            have h1 : |zstar 1| * |(zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1) -
                                  ((m' + 1 : ℕ) : N) * (zstar 1) ^ m' * h| ≤
                                (ι Rm + 2) * ((((m' + 1 : ℕ) : N) ^ 2 * (ι Rm + 2) ^ (m' + 1)) * h ^ 2) :=
                              mul_le_mul (by linarith) ihm (abs_nonneg _) (by linarith)
                            have h2 : |h| * |(zstar 1 + h) ^ (m' + 1) - (zstar 1) ^ (m' + 1)| ≤
                                (((m' + 1 : ℕ) : N) * (ι Rm + 2) ^ (m' + 1)) * h ^ 2 := by
                              have hle := mul_le_mul_of_nonneg_left hlip (abs_nonneg h)
                              have hring : |h| * (((m' + 1 : ℕ) : N) * (ι Rm + 2) ^ (m' + 1) * |h|) =
                                  (((m' + 1 : ℕ) : N) * (ι Rm + 2) ^ (m' + 1)) * h ^ 2 := by
                                rw [← sq_abs h]; ring
                              linarith
                            have hpow_nn : 0 ≤ (ι Rm + 2) ^ (m' + 1) := pow_nonneg (by linarith) _
                            have hhh : 0 ≤ h ^ 2 := sq_nonneg h
                            have hpow_s : (ι Rm + 2) ^ (m' + 2) = (ι Rm + 2) ^ (m' + 1) * (ι Rm + 2) := pow_succ _ _
                            have hstep : (ι Rm + 2) * ((((m' + 1 : ℕ) : N) ^ 2 * (ι Rm + 2) ^ (m' + 1)) * h ^ 2) +
                                (((m' + 1 : ℕ) : N) * (ι Rm + 2) ^ (m' + 1)) * h ^ 2 ≤
                                (((m' + 2 : ℕ) : N) ^ 2 * (ι Rm + 2) ^ (m' + 2)) * h ^ 2 := by
                              have hph : 0 ≤ (ι Rm + 2) ^ (m' + 1) * h ^ 2 := mul_nonneg hpow_nn hhh
                              have hm'_nn : (0 : N) ≤ (m' : N) := Nat.cast_nonneg m'
                              have h1le : (((m' + 1 : ℕ) : N) * (ι Rm + 2) ^ (m' + 1)) * h ^ 2 ≤
                                  (((m' + 1 : ℕ) : N) * ((ι Rm + 2) ^ (m' + 1) * (ι Rm + 2))) * h ^ 2 := by
                                have hle_p := le_mul_of_one_le_right hpow_nn hR2
                                exact mul_le_mul_of_nonneg_right
                                  (mul_le_mul_of_nonneg_left hle_p (Nat.cast_nonneg (m' + 1))) hhh
                              have hsq_le : ((m' + 1 : ℕ) : N) ^ 2 + ((m' + 1 : ℕ) : N) ≤ ((m' + 2 : ℕ) : N) ^ 2 := by
                                push_cast; nlinarith [hm'_nn]
                              have hmul := mul_le_mul_of_nonneg_right hsq_le
                                (mul_nonneg (mul_nonneg hpow_nn (by linarith : (0 : N) ≤ ι Rm + 2)) hhh)
                              rw [hpow_s]; linarith
                            linarith
                  let CM : M := 1 + ∑ k ∈ p.support, |p.coeff k| * ((k : M) ^ 2 * (Rm + 2) ^ k)
                  have hRm_nn_M : (0 : M) ≤ Rm := by
                    by_contra hlt; push Not at hlt
                    have : ι Rm < 0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlt
                    linarith
                  have hCM_pos : 0 < CM := by
                    have hnn : 0 ≤ ∑ k ∈ p.support, |p.coeff k| * ((k : M) ^ 2 * (Rm + 2) ^ k) :=
                      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
                        (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) k))
                    dsimp [CM]; linarith
                  refine ⟨CM, hCM_pos, fun h hh => ?_⟩
                  have hdiff_eq : pN.eval (zstar 1 + h) - pN.eval (zstar 1) - pN.derivative.eval (zstar 1) * h =
                      ∑ k ∈ p.support, embRingHom hM hN ι (p.coeff k) *
                        ((zstar 1 + h) ^ k - (zstar 1) ^ k - (k : N) * (zstar 1) ^ (k - 1) * h) := by
                    have hev_sum : ∀ x : N, pN.eval x = ∑ k ∈ p.support, embRingHom hM hN ι (p.coeff k) * x ^ k := fun x => by
                      dsimp only [pN]
                      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
                    have hdev_sum : pN.derivative.eval (zstar 1) =
                        ∑ k ∈ p.support, embRingHom hM hN ι (p.coeff k) * ((k : N) * (zstar 1) ^ (k - 1)) := by
                      have h1 : pN = ∑ k ∈ p.support, Polynomial.C (embRingHom hM hN ι (p.coeff k)) * Polynomial.X ^ k := by
                        dsimp only [pN]
                        conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
                        rw [Polynomial.map_sum]
                        refine Finset.sum_congr rfl fun k _ => by simp
                      rw [h1, map_sum]
                      change (Polynomial.evalRingHom (zstar 1)) (∑ k ∈ p.support,
                        (Polynomial.C (embRingHom hM hN ι (p.coeff k)) * Polynomial.X ^ k).derivative) = _
                      rw [map_sum]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      change ((Polynomial.C (embRingHom hM hN ι (p.coeff k)) * Polynomial.X ^ k).derivative).eval (zstar 1) = _
                      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
                        Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
                        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
                    rw [hev_sum, hev_sum, hdev_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun k _ => by ring
                  rw [hdiff_eq]
                  have habs_emb : ∀ a : M, |embRingHom hM hN ι a| = ι |a| := fun a => by
                    rcases le_total 0 a with h0 | h0
                    · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0)]; rfl
                    · rw [abs_of_nonpos h0, abs_of_nonpos (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h0),
                        emb_neg hM hN ι]; rfl
                  have hCM_emb : ι CM = 1 + ∑ k ∈ p.support, |embRingHom hM hN ι (p.coeff k)| *
                      ((k : N) ^ 2 * (ι Rm + 2) ^ k) := by
                    dsimp only [CM]
                    change embRingHom hM hN ι (1 + ∑ k ∈ p.support, |p.coeff k| * ((k : M) ^ 2 * (Rm + 2) ^ k)) = _
                    rw [map_add, map_one, map_sum]
                    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
                    rw [map_mul, map_mul, map_pow, map_pow, map_add, map_natCast, map_ofNat]
                    rw [habs_emb]; rfl
                  rw [hCM_emb]
                  calc |∑ k ∈ p.support, embRingHom hM hN ι (p.coeff k) *
                          ((zstar 1 + h) ^ k - (zstar 1) ^ k - (k : N) * (zstar 1) ^ (k - 1) * h)|
                      ≤ ∑ k ∈ p.support, |embRingHom hM hN ι (p.coeff k) *
                          ((zstar 1 + h) ^ k - (zstar 1) ^ k - (k : N) * (zstar 1) ^ (k - 1) * h)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ = ∑ k ∈ p.support, |embRingHom hM hN ι (p.coeff k)| *
                          |(zstar 1 + h) ^ k - (zstar 1) ^ k - (k : N) * (zstar 1) ^ (k - 1) * h| :=
                        Finset.sum_congr rfl fun k _ => abs_mul _ _
                    _ ≤ ∑ k ∈ p.support, |embRingHom hM hN ι (p.coeff k)| *
                          (((k : N) ^ 2 * (ι Rm + 2) ^ k) * h ^ 2) :=
                        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmono k h hh) (abs_nonneg _)
                    _ = (∑ k ∈ p.support, |embRingHom hM hN ι (p.coeff k)| * ((k : N) ^ 2 * (ι Rm + 2) ^ k)) * h ^ 2 := by
                        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
                    _ ≤ (1 + ∑ k ∈ p.support, |embRingHom hM hN ι (p.coeff k)| * ((k : N) ^ 2 * (ι Rm + 2) ^ k)) * h ^ 2 := by
                        nlinarith [sq_nonneg h]
                obtain ⟨CM, hCM_pos, hCM⟩ := hCM_tay
                -- Now `|pN(zstar 1)| ∈ m_V`, so `δ := 2 * |pN(zstar 1)| / ι c0 ∈ m_V`!
                -- If `pN(zstar 1) = 0`: `zstar 1` IS a root of `pN`, so by `expPoly1D_zeros_in_M`, `zstar 1 ∈ ι(M)`!
                -- Else `δ > 0` and `δ ∈ m_V`, so `pN` changes sign on `[zstar 1 - δ, zstar 1 + δ]`!
                by_cases hpz0 : pN.eval (zstar 1) = 0
                · have hmv0 : ev1 hN pMvN (zstar 1) = 0 := (hev_pMvN (zstar 1)).trans hpz0
                  have hpMv_ne : pMv ≠ 0 := by
                    intro h0
                    have h1 : pMvN = 0 := by simp [pMvN, h0]
                    have h2 : pN.derivative.eval (zstar 1) = 0 := by
                      rw [← hderiv_pMvN (zstar 1), h1]; simp [expPDerivRing, ev1]
                    rw [hpN_deriv] at h2
                    have hc0_pos_N : (0 : N) < ι c0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc0_pos
                    rw [h2, abs_zero] at hc0_le; linarith
                  obtain ⟨Z, hZ⟩ := expPoly1D_zeros_in_M hM hN ι pMv hpMv_ne
                  obtain ⟨c, _, hc⟩ := hZ (zstar 1) hmv0
                  refine ⟨c, fun m hm_pos => ?_⟩
                  rw [← hc, sub_self, abs_zero, ← emb_zero hM hN ι]
                  exact emb_lt hM hN ι hm_pos
                · let δ : N := 2 * |pN.eval (zstar 1)| / ι c0
                  have hc0_pos_N : (0 : N) < ι c0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc0_pos
                  have hδ_pos : 0 < δ := div_pos (mul_pos (by norm_num) (abs_pos.mpr hpz0)) hc0_pos_N
                  have hδ_inf : ∀ m : M, 0 < m → |δ| < ι m := by
                    intro m hm_pos
                    rw [abs_of_pos hδ_pos]
                    have h1 := hpinf (m * c0 / 2) (by positivity)
                    have hemb : ι (m * c0 / 2) = ι m * ι c0 / 2 := by
                      change embRingHom hM hN ι (m * c0 / 2) = _
                      rw [map_div₀, map_mul, map_ofNat]; rfl
                    rw [hemb] at h1
                    dsimp [δ]; rw [div_lt_iff₀ hc0_pos_N]; linarith
                  have hδ_le1 : δ ≤ 1 := by
                    have := hδ_inf 1 zero_lt_one; rw [abs_of_pos hδ_pos, emb_one hM hN ι] at this; exact le_of_lt this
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
                  -- `pN(zstar 1 + δ)` and `pN(zstar 1 - δ)` have opposite signs!
                  have hplus := hCM δ (by rw [abs_of_pos hδ_pos]; exact hδ_le1)
                  have hminus := hCM (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le1)
                  rw [← sub_eq_add_neg, neg_sq, mul_neg, sub_neg_eq_add] at hminus
                  have hquad : ι CM * δ ^ 2 ≤ ι c0 * δ / 4 := by
                    rw [sq]; nlinarith
                  have hlin : 2 * |pN.eval (zstar 1)| ≤ |pN.derivative.eval (zstar 1)| * δ := by
                    have h1 : ι c0 * δ = 2 * |pN.eval (zstar 1)| := by
                      dsimp [δ]; rw [mul_div_cancel₀ _ (ne_of_gt hc0_pos_N)]
                    rw [hpN_deriv]; nlinarith
                  have hquad2 : ι CM * δ ^ 2 ≤ |pN.derivative.eval (zstar 1)| * δ / 4 := by
                    rw [hpN_deriv]; nlinarith
                  have hex_root : ∃ r : N, zstar 1 - δ ≤ r ∧ r ≤ zstar 1 + δ ∧ pN.eval r = 0 := by
                    have hdp_ne : pN.derivative.eval (zstar 1) ≠ 0 := by
                      rw [hpN_deriv]; intro h0; rw [h0, abs_zero] at hc0_le; linarith
                    rcases lt_or_gt_of_ne hdp_ne with hneg | hpos
                    · rw [abs_of_neg hneg, neg_mul] at hlin hquad2
                      have hp_pos : 0 ≤ pN.eval (zstar 1 - δ) := by
                        have h1 := (abs_le.mp hminus).1
                        have h2 := neg_abs_le (pN.eval (zstar 1))
                        linarith [abs_nonneg (pN.eval (zstar 1))]
                      have hp_neg : pN.eval (zstar 1 + δ) ≤ 0 := by
                        have h1 := (abs_le.mp hplus).2
                        have h2 := le_abs_self (pN.eval (zstar 1))
                        linarith [abs_nonneg (pN.eval (zstar 1))]
                      exact mw_ivt_poly_neg hN pN (zstar 1 - δ) (zstar 1 + δ) (by linarith) hp_pos hp_neg
                    · rw [abs_of_pos hpos] at hlin hquad2
                      have hp_neg : pN.eval (zstar 1 - δ) ≤ 0 := by
                        have h1 := (abs_le.mp hminus).2
                        have h2 := le_abs_self (pN.eval (zstar 1))
                        linarith [abs_nonneg (pN.eval (zstar 1))]
                      have hp_pos : 0 ≤ pN.eval (zstar 1 + δ) := by
                        have h1 := (abs_le.mp hplus).1
                        have h2 := neg_abs_le (pN.eval (zstar 1))
                        linarith [abs_nonneg (pN.eval (zstar 1))]
                      exact mw_ivt_poly hN pN (zstar 1 - δ) (zstar 1 + δ) (by linarith) hp_neg hp_pos
                  obtain ⟨r, hr1, hr2, hr0⟩ := hex_root
                  have hpMv_ne : pMv ≠ 0 := by
                    intro h0
                    have h1 : pMvN = 0 := by simp [pMvN, h0]
                    have h2 : pN.derivative.eval (zstar 1) = 0 := by
                      rw [← hderiv_pMvN (zstar 1), h1]; simp [expPDerivRing, ev1]
                    rw [hpN_deriv] at h2; rw [h2, abs_zero] at hc0_le; linarith
                  obtain ⟨Z, hZ⟩ := expPoly1D_zeros_in_M hM hN ι pMv hpMv_ne
                  obtain ⟨c, _, hc⟩ := hZ r ((hev_pMvN r).trans hr0)
                  refine ⟨c, ?_⟩
                  intro m hm_pos
                  have hrz : |zstar 1 - r| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
                  rw [hc]
                  exact lt_of_le_of_lt hrz (by rw [← abs_of_pos hδ_pos]; exact hδ_inf m hm_pos)
      have hpinf : ∀ m : M, 0 < m → |(gM.map (embRingHom hM hN ι)).eval (zstar 1)| < ι m := by
        have heq : (gM.map (embRingHom hM hN ι)).eval (zstar 1) = Polynomial.aeval (zstar 1) g := by
          rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
            Polynomial.eval₂_eq_sum_range]
          have hdeg_eq : gM.natDegree = g.natDegree := by
            apply le_antisymm
            · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro k hk
              apply (embRingHom hM hN ι).injective
              rw [map_zero, ← hgM_eq k, Polynomial.coeff_eq_zero_of_natDegree_lt hk, ZeroMemClass.coe_zero]
            · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro k hk
              apply Subtype.ext
              rw [ZeroMemClass.coe_zero, hgM_eq k, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
          rw [hdeg_eq]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (embRingHom hM hN ι) (gM.coeff k) * zstar 1 ^ k = (g.coeff k).1 * zstar 1 ^ k
          rw [hgM_eq k]
        rw [heq]; exact hg_inf
      obtain ⟨c, hc⟩ := hroot_inf gM.natDegree gM (le_refl _) hgM_ne hpinf
      obtain ⟨m, hm_pos, hm_le⟩ := hres c
      exact absurd (hc m hm_pos) (not_lt.mpr hm_le)
    -- Step A2: `{zstar 1, zstar 0}` is algebraically independent over `C`, and every nonzero element
    -- of `L := Subfield.closure (C.carrier ∪ {zstar 1, zstar 0})` is bounded by `ι c * |zstar 0|^d`,
    -- so `mExp (zstar 0)` is transcendental over `L`!
    -- First: `zstar 1` is transcendental over `C`, and `g(zstar 1) ∈ V^×` for every nonzero `g ∈ Polynomial C`!
    have hu_trans : ∀ g : Polynomial C, g ≠ 0 → Polynomial.aeval (zstar 1) g ≠ 0 := fun g hg h0 =>
      hres_trans g hg (fun m hm => by rw [h0, abs_zero, ← emb_zero hM hN ι]; exact emb_lt hM hN ι hm)
    have hu_lu : ∀ g : Polynomial C, g ≠ 0 →
        ∃ (c1 c2 : M), 0 < c1 ∧ 0 < c2 ∧
          ι c1 ≤ |Polynomial.aeval (zstar 1) g| ∧ |Polynomial.aeval (zstar 1) g| ≤ ι c2 := by
      intro g hg
      have hnot := hres_trans g hg
      push Not at hnot
      obtain ⟨c1, hc1_pos, hc1_le⟩ := hnot
      -- Upper bound: `Polynomial.aeval (zstar 1) g ∈ V`!
      have hmemV_all : ∀ q : Polynomial C, Polynomial.aeval (zstar 1) q ∈ convexHullSubring hM hN ι := by
        intro q
        induction q using Polynomial.induction_on with
        | C a =>
            rw [Polynomial.aeval_C]
            obtain ⟨ma, hma⟩ := a.2
            change a.1 ∈ convexHullSubring hM hN ι
            rw [← hma]; exact emb_mem_convexHull hM hN ι ma
        | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact (convexHullSubring hM hN ι).add_mem ih₁ ih₂
        | monomial k a _ =>
            rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
            obtain ⟨ma, hma⟩ := a.2
            change a.1 * zstar 1 ^ (k + 1) ∈ convexHullSubring hM hN ι
            rw [← hma]
            exact (convexHullSubring hM hN ι).mul_mem (emb_mem_convexHull hM hN ι ma)
              ((convexHullSubring hM hN ι).pow_mem hz1V _)
      obtain ⟨c2, hc2⟩ := hmemV_all g
      refine ⟨c1, c2 + 1, hc1_pos, ?_, hc1_le, ?_⟩
      · have h0 : (0 : N) ≤ ι c2 := le_trans (abs_nonneg _) hc2
        have h0' : (0 : M) ≤ c2 := by
          by_contra hlt; push Not at hlt
          have : ι c2 < 0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlt
          linarith
        linarith
      · have : ι (c2 + 1) = ι c2 + 1 := by
          change embRingHom hM hN ι (c2 + 1) = _; rw [map_add, map_one]; rfl
        linarith
    -- Every nonzero `f(zstar 1, zstar 0)` (in `MvPolynomial (Fin 2) C`) satisfies
    -- `ι c1 * |zstar 0|^d ≤ |f(zstar 1, zstar 0)| ≤ ι c2 * |zstar 0|^d`!
    have hpoly2_lu : ∀ f : MvPolynomial (Fin 2) C, f ≠ 0 →
        ∃ (c1 c2 : M) (d : ℕ), 0 < c1 ∧ 0 < c2 ∧
          ι c1 * |zstar 0| ^ d ≤ |MvPolynomial.aeval ![zstar 1, zstar 0] f| ∧
          |MvPolynomial.aeval ![zstar 1, zstar 0] f| ≤ ι c2 * |zstar 0| ^ d := by
      intro f hf_ne
      -- View `f` as a polynomial in `X 1` (evaluated at `zstar 0`) over `Polynomial C` (evaluated at `zstar 1`)!
      let F : Polynomial (Polynomial C) :=
        ∑ α ∈ f.support, Polynomial.monomial (α 1) (Polynomial.monomial (α 0) (f.coeff α))
      have hF_coeff : ∀ j i, (F.coeff j).coeff i = f.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) := by
        intro j i
        have hcoeff_sum : (F.coeff j).coeff i =
            ∑ α ∈ f.support, (((Polynomial.monomial (α 1)) ((Polynomial.monomial (α 0)) (f.coeff α))).coeff j).coeff i := by
          dsimp only [F]
          rw [← Polynomial.lcoeff_apply (R := C), ← Polynomial.lcoeff_apply (R := Polynomial C),
            map_sum, map_sum]
          rfl
        rw [hcoeff_sum]
        by_cases hmem : Finsupp.equivFunOnFinite.symm ![i, j] ∈ f.support
        · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm ![i, j])]
          · simp
          · intro α _ hne
            by_cases hj : α 1 = j
            · simp only [hj, Polynomial.coeff_monomial_same]
              have hi : α 0 ≠ i := fun hi0 => hne (by ext k; fin_cases k <;> assumption)
              exact Polynomial.coeff_monomial_of_ne _ hi.symm
            · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hj), Polynomial.coeff_zero]
          · intro h; exact absurd hmem h
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun α hα => ?_
          by_cases hj : α 1 = j
          · simp only [hj, Polynomial.coeff_monomial_same]
            have hi : α 0 ≠ i := fun hi0 => hmem (by
              have hαeq : α = Finsupp.equivFunOnFinite.symm ![i, j] := by ext k; fin_cases k <;> assumption
              exact hαeq ▸ hα)
            exact Polynomial.coeff_monomial_of_ne _ hi.symm
          · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hj), Polynomial.coeff_zero]
      have hF_ne : F ≠ 0 := by
        obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hf_ne
        intro h0
        have hc := congr_arg (fun q : Polynomial (Polynomial C) => (q.coeff (α 1)).coeff (α 0)) h0
        rw [Polynomial.coeff_zero, Polynomial.coeff_zero, hF_coeff] at hc
        have hαeq : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by ext k; fin_cases k <;> rfl
        rw [hαeq] at hc
        exact MvPolynomial.mem_support_iff.mp hα hc
      have hF_ev : MvPolynomial.aeval ![zstar 1, zstar 0] f =
          ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j := by
        have hF_coeff_ev : ∀ j, Polynomial.aeval (zstar 1) (F.coeff j) =
            ∑ α ∈ f.support, if α 1 = j then (f.coeff α).1 * (zstar 1) ^ α 0 else 0 := fun j => by
          dsimp only [F]
          rw [← Polynomial.lcoeff_apply, map_sum, map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hj : α 1 = j
          · rw [if_pos hj, Polynomial.lcoeff_apply, hj, Polynomial.coeff_monomial_same,
              Polynomial.aeval_monomial]; rfl
          · rw [if_neg hj, Polynomial.lcoeff_apply, Polynomial.coeff_monomial_of_ne _ (Ne.symm hj), map_zero]
        simp_rw [hF_coeff_ev, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => rw [MvPolynomial.as_sum f, map_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hα1_le : α 1 < F.natDegree + 1 := by
          have hmem : α 1 ∈ F.support := by
            rw [Polynomial.mem_support_iff]; intro h0
            have hc := congr_arg (fun q : Polynomial C => q.coeff (α 0)) h0
            rw [Polynomial.coeff_zero, hF_coeff] at hc
            have hαeq : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by ext k; fin_cases k <;> rfl
            rw [hαeq] at hc
            exact MvPolynomial.mem_support_iff.mp hα hc
          exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hmem)
        rw [Finset.sum_eq_single (α 1)]
        · rw [if_pos rfl, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset α (Finset.subset_univ _) _
            (fun _ _ => pow_zero _), Fin.prod_univ_two]
          change (f.coeff α).1 * ((zstar 1) ^ α 0 * (zstar 0) ^ α 1) = _
          ring
        · intro j _ hj; rw [if_neg (Ne.symm hj), zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr hα1_le) h
      let d := F.natDegree
      have hFd_ne : F.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
      obtain ⟨c_lo, c_hi, hclo_pos, hchi_pos, hFd_lo, hFd_hi⟩ := hu_lu (F.coeff d) hFd_ne
      have hcoeff_hi : ∀ j : ℕ, ∃ B : M, 0 < B ∧ |Polynomial.aeval (zstar 1) (F.coeff j)| ≤ ι B := fun j => by
        by_cases hj : F.coeff j = 0
        · exact ⟨1, zero_lt_one, by rw [hj, map_zero, abs_zero, emb_one hM hN ι]; exact zero_le_one⟩
        · obtain ⟨_, B, _, hB_pos, _, hB_le⟩ := hu_lu (F.coeff j) hj
          exact ⟨B, hB_pos, hB_le⟩
      choose Bj hBj_pos hBj_le using hcoeff_hi
      let Ssum : M := ∑ j ∈ Finset.range d, Bj j
      have hSsum_nn : 0 ≤ Ssum := Finset.sum_nonneg fun j _ => le_of_lt (hBj_pos j)
      have hω_gt : ∀ m : M, ι m < |zstar 0| := fun m => by
        by_contra hle; push Not at hle; exact hω_notV ⟨m, hle⟩
      have hω_ge1 : 1 ≤ |zstar 0| := by
        have := hω_gt 1; rw [emb_one hM hN ι] at this; exact le_of_lt this
      refine ⟨c_lo / 2, c_hi + Ssum + 1, d, by linarith, by linarith, ?_, ?_⟩
      · rw [hF_ev]
        change ι (c_lo / 2) * |zstar 0| ^ d ≤ |∑ j ∈ Finset.range (d + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j|
        rw [Finset.sum_range_succ]
        cases hd : d with
        | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
            have hhalf : ι (c_lo / 2) = ι c_lo / 2 := by
              change embRingHom hM hN ι (c_lo / 2) = _; rw [map_div₀, map_ofNat]; rfl
            rw [hd] at hFd_lo
            rw [hhalf]
            have : (0 : N) < ι c_lo := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hclo_pos
            linarith
        | succ m =>
            have htail : |∑ j ∈ Finset.range (m + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j| ≤
                ι Ssum * |zstar 0| ^ m := by
              have hS_emb : ι Ssum = ∑ j ∈ Finset.range (m + 1), ι (Bj j) := by
                dsimp only [Ssum]; rw [hd]
                change embRingHom hM hN ι (∑ j ∈ Finset.range (m + 1), Bj j) = _
                rw [map_sum]; rfl
              rw [hS_emb, Finset.sum_mul]
              calc |∑ j ∈ Finset.range (m + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j|
                  ≤ ∑ j ∈ Finset.range (m + 1), |Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j ∈ Finset.range (m + 1), |Polynomial.aeval (zstar 1) (F.coeff j)| * |zstar 0| ^ j :=
                    Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
                _ ≤ ∑ j ∈ Finset.range (m + 1), ι (Bj j) * |zstar 0| ^ m :=
                    Finset.sum_le_sum fun j hj => mul_le_mul (hBj_le j)
                      (pow_le_pow_right₀ hω_ge1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                      (pow_nonneg (abs_nonneg _) _) (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt (hBj_pos j)))
            have hgt := hω_gt (2 * Ssum / c_lo)
            have hemb : ι (2 * Ssum / c_lo) = 2 * ι Ssum / ι c_lo := by
              change embRingHom hM hN ι (2 * Ssum / c_lo) = _; rw [map_div₀, map_mul, map_ofNat]; rfl
            rw [hemb, div_lt_iff₀ (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hclo_pos)] at hgt
            have hhalf : ι (c_lo / 2) = ι c_lo / 2 := by
              change embRingHom hM hN ι (c_lo / 2) = _; rw [map_div₀, map_ofNat]; rfl
            have htri : |Polynomial.aeval (zstar 1) (F.coeff (m + 1)) * (zstar 0) ^ (m + 1)| ≤
                |∑ j ∈ Finset.range (m + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j +
                  Polynomial.aeval (zstar 1) (F.coeff (m + 1)) * (zstar 0) ^ (m + 1)| +
                |∑ j ∈ Finset.range (m + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j| := by
              have hsub : Polynomial.aeval (zstar 1) (F.coeff (m + 1)) * (zstar 0) ^ (m + 1) =
                  (∑ j ∈ Finset.range (m + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j +
                    Polynomial.aeval (zstar 1) (F.coeff (m + 1)) * (zstar 0) ^ (m + 1)) -
                  ∑ j ∈ Finset.range (m + 1), Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j := by ring
              conv_lhs => rw [hsub]
              exact abs_sub _ _
            rw [abs_mul, abs_pow, pow_succ] at htri
            rw [hd] at hFd_lo
            rw [hhalf, pow_succ]
            have hpow_nn : 0 ≤ |zstar 0| ^ m := pow_nonneg (abs_nonneg _) m
            have hFd_lo' : ι c_lo * |zstar 0| ^ (m + 1) ≤
                |Polynomial.aeval (zstar 1) (F.coeff (m + 1))| * |zstar 0| ^ (m + 1) :=
              mul_le_mul_of_nonneg_right hFd_lo (pow_nonneg (abs_nonneg _) _)
            rw [pow_succ] at hFd_lo'
            nlinarith
      · rw [hF_ev, Finset.sum_range_succ]
        have hS_emb : ι Ssum = ∑ j ∈ Finset.range d, ι (Bj j) := by
          dsimp only [Ssum]
          change embRingHom hM hN ι (∑ j ∈ Finset.range d, Bj j) = _
          rw [map_sum]; rfl
        have htail : |∑ j ∈ Finset.range d, Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j| ≤
            ι Ssum * |zstar 0| ^ d := by
          rw [hS_emb, Finset.sum_mul]
          calc |∑ j ∈ Finset.range d, Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j|
              ≤ ∑ j ∈ Finset.range d, |Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j ∈ Finset.range d, |Polynomial.aeval (zstar 1) (F.coeff j)| * |zstar 0| ^ j :=
                Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
            _ ≤ ∑ j ∈ Finset.range d, ι (Bj j) * |zstar 0| ^ d :=
                Finset.sum_le_sum fun j hj => mul_le_mul (hBj_le j)
                  (pow_le_pow_right₀ hω_ge1 (le_of_lt (Finset.mem_range.mp hj)))
                  (pow_nonneg (abs_nonneg _) _) (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt (hBj_pos j)))
        have htop : |Polynomial.aeval (zstar 1) (F.coeff d) * (zstar 0) ^ d| ≤ ι c_hi * |zstar 0| ^ d := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_right hFd_hi (pow_nonneg (abs_nonneg _) _)
        have hsum_emb : ι (c_hi + Ssum + 1) = ι c_hi + ι Ssum + 1 := by
          change embRingHom hM hN ι (c_hi + Ssum + 1) = _; rw [map_add, map_add, map_one]; rfl
        rw [hsum_emb]
        have htri := abs_add_le (∑ j ∈ Finset.range d, Polynomial.aeval (zstar 1) (F.coeff j) * (zstar 0) ^ j)
          (Polynomial.aeval (zstar 1) (F.coeff d) * (zstar 0) ^ d)
        have hpow_nn : 0 ≤ |zstar 0| ^ d := pow_nonneg (abs_nonneg _) _
        nlinarith
    have hind_uω : AlgebraicIndependent C ![zstar 1, zstar 0] := by
      rw [algebraicIndependent_iff]
      intro f hf0
      by_contra hf_ne
      obtain ⟨c1, _, d, hc1_pos, _, hlo, _⟩ := hpoly2_lu f hf_ne
      rw [hf0, abs_zero] at hlo
      have hω_pos : 0 < |zstar 0| := by
        have : (0 : N) < |zstar 0| := by
          by_contra hle; push Not at hle; exact hω_notV ⟨0, by rwa [emb_zero hM hN ι]⟩
        exact this
      have hc1_pos_N : (0 : N) < ι c1 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc1_pos
      have hpos : 0 < ι c1 * |zstar 0| ^ d := mul_pos hc1_pos_N (pow_pos hω_pos d)
      linarith
    let Luω : Subfield N := Subfield.closure (C.carrier ∪ {zstar 1, zstar 0})
    have hC_le_L : C ≤ Luω := fun a ha => Subfield.subset_closure (Or.inl ha)
    have hu_mem_L : zstar 1 ∈ Luω := Subfield.subset_closure (Or.inr (Or.inl rfl))
    have hω_mem_L : zstar 0 ∈ Luω := Subfield.subset_closure (Or.inr (Or.inr rfl))
    have hL_bound : ∀ a : Luω, a ≠ 0 → ∃ (c : M) (d : ℕ), 0 < c ∧ |a.1| ≤ ι c * |zstar 0| ^ d := by
      let fracSet : Subfield N :=
        { carrier := {x : N | ∃ P Qp : MvPolynomial (Fin 2) C, Qp ≠ 0 ∧
            x * MvPolynomial.aeval ![zstar 1, zstar 0] Qp = MvPolynomial.aeval ![zstar 1, zstar 0] P}
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          add_mem' := fun ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
            ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, by
              simp only [map_add, map_mul]; linear_combination
                MvPolynomial.aeval ![zstar 1, zstar 0] q2 * h1 + MvPolynomial.aeval ![zstar 1, zstar 0] q1 * h2⟩
          neg_mem' := fun ⟨p, q, hq, h⟩ => ⟨-p, q, hq, by simp only [map_neg]; linear_combination -h⟩
          mul_mem' := fun {x y} ⟨p1, q1, hq1, h1⟩ ⟨p2, q2, hq2, h2⟩ =>
            ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by
              simp only [map_mul]; linear_combination
                (y * MvPolynomial.aeval ![zstar 1, zstar 0] q2) * h1 + (MvPolynomial.aeval ![zstar 1, zstar 0] p1) * h2⟩
          inv_mem' := fun {x} ⟨p, q, hq, h⟩ => by
            by_cases hx0 : x = 0
            · subst hx0; exact ⟨0, 1, one_ne_zero, by simp⟩
            · have hq_ev_ne : MvPolynomial.aeval ![zstar 1, zstar 0] q ≠ 0 :=
                fun h0 => hq (algebraicIndependent_iff.mp hind_uω q h0)
              have hp_ne : p ≠ 0 := by
                intro hp0; rw [hp0, map_zero] at h
                exact mul_ne_zero hx0 hq_ev_ne h
              refine ⟨q, p, hp_ne, ?_⟩
              rw [inv_mul_eq_iff_eq_mul₀ hx0]; exact h.symm }
      have hL_le : Luω ≤ fracSet := Subfield.closure_le.mpr fun x hx => by
        rcases hx with hxC | hx1 | hx2
        · exact ⟨MvPolynomial.C ⟨x, hxC⟩, 1, one_ne_zero, by simp; rfl⟩
        · subst hx1
          exact ⟨MvPolynomial.X 0, 1, one_ne_zero, by simp⟩
        · rw [Set.mem_singleton_iff] at hx2; subst hx2
          exact ⟨MvPolynomial.X 1, 1, one_ne_zero, by simp⟩
      intro ⟨a, ha⟩ ha_ne
      obtain ⟨P, Qp, hQp_ne, hPQ⟩ := hL_le ha
      have hP_ne : P ≠ 0 := by
        intro hP0; rw [hP0, map_zero] at hPQ
        have hq_ev_ne : MvPolynomial.aeval ![zstar 1, zstar 0] Qp ≠ 0 :=
          fun h0 => hQp_ne (algebraicIndependent_iff.mp hind_uω Qp h0)
        exact mul_ne_zero (fun h => ha_ne (Subtype.ext h)) hq_ev_ne hPQ
      obtain ⟨_, cP, dP, _, hcP_pos, _, hP_hi⟩ := hpoly2_lu P hP_ne
      obtain ⟨cQ, _, dQ, hcQ_pos, _, hQ_lo, _⟩ := hpoly2_lu Qp hQp_ne
      have hω_ge1 : 1 ≤ |zstar 0| := by
        have : ι (1 : M) < |zstar 0| := by
          by_contra hle; push Not at hle; exact hω_notV ⟨1, hle⟩
        rw [emb_one hM hN ι] at this; exact le_of_lt this
      have hcQ_pos_N : (0 : N) < ι cQ := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hcQ_pos
      have hQ_lo1 : ι cQ ≤ |MvPolynomial.aeval ![zstar 1, zstar 0] Qp| :=
        le_trans (le_mul_of_one_le_right (le_of_lt hcQ_pos_N) (one_le_pow₀ hω_ge1)) hQ_lo
      refine ⟨cP / cQ, dP, div_pos hcP_pos hcQ_pos, ?_⟩
      have hmul : |a| * |MvPolynomial.aeval ![zstar 1, zstar 0] Qp| = |MvPolynomial.aeval ![zstar 1, zstar 0] P| := by
        rw [← abs_mul, hPQ]
      have hle1 : |a| * ι cQ ≤ ι cP * |zstar 0| ^ dP := by
        calc |a| * ι cQ ≤ |a| * |MvPolynomial.aeval ![zstar 1, zstar 0] Qp| :=
              mul_le_mul_of_nonneg_left hQ_lo1 (abs_nonneg _)
          _ = |MvPolynomial.aeval ![zstar 1, zstar 0] P| := hmul
          _ ≤ ι cP * |zstar 0| ^ dP := hP_hi
      have hemb : ι (cP / cQ) = ι cP / ι cQ := by
        change embRingHom hM hN ι (cP / cQ) = _; rw [map_div₀]; rfl
      rw [hemb, div_mul_eq_mul_div, le_div_iff₀ hcQ_pos_N]
      exact hle1
    have htrans_eω := mExp_transcendental_of_poly_bounded hM hN ι (zstar 0) hω_notV Luω hL_bound
    have hind3 : AlgebraicIndependent C ![zstar 1, zstar 0, mExp (zstar 0)] :=
      algIndep_triple_of_pair_trans C Luω hC_le_L (zstar 1) (zstar 0) (mExp (zstar 0)) hu_mem_L hω_mem_L
        hind_uω htrans_eω
    let s : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inl 0, Sum.inr 0}
    have hs_card : s.card = 3 := by decide
    apply hcontra3 s hs_card
    let e : s ↪ Fin 3 :=
      ⟨fun p => match p.1 with | Sum.inl 1 => 0 | Sum.inl 0 => 1 | _ => 2,
       fun p₁ p₂ h => by
         rcases p₁ with ⟨x₁, hx₁⟩; rcases p₂ with ⟨x₂, hx₂⟩
         ext
         simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
         rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> simp_all⟩
    have hcomp : (fun p : s => Sum.elim zstar (mExp (M := N) ∘ zstar) p.1) =
        ![zstar 1, zstar 0, mExp (zstar 0)] ∘ e := by
      funext ⟨x, hx⟩
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    rw [hcomp]
    exact hind3.comp e e.injective

end KhovanskiiDim2

end FODecide.RealExp
