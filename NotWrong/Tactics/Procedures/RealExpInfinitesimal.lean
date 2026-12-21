module

public import NotWrong.Tactics.Procedures.RealExpDim1

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Arbitrary-Order Taylor Bounds and Infinitesimal Transcendence of `mExp`

This module proves two fundamental results in any model `N` of `mwAxioms`:
1. **`mw_exp_taylor_bound`**: For every `x ∈ N` with `|x| ≤ 1` and every `d : ℕ`,
   `|mExp x - ∑ k ∈ Finset.range (d + 1), x ^ k / (k.factorial : N)| ≤
     4 * |x| ^ (d + 1) / ((d + 1).factorial : N)`.
2. **`exp_infinitesimal_transcendental`**: For any subfield `K : Subfield N` and any nonzero
   `ε ∈ N` that is infinitesimal with respect to `K` (`∀ c : K, 0 < c.1 → |ε| < c.1`),
   `mExp ε` is transcendental over `K(ε)` (in fact, for every nonzero `P : MvPolynomial (Fin 2) K`,
   `aeval ![ε, mExp ε] P ≠ 0`).
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section ExpTaylor

variable {N : Type*} [ringUnaryLang.Structure N]

/-- Truncated Taylor polynomial `∑_{k=0}^d X^k / k!` as a 1-variable exponential polynomial. -/
noncomputable def expTaylorPoly (hN : ModelsMW N) (d : ℕ) :
    letI := mwField hN; MvPolynomial (Fin (1 + 1)) N :=
  letI := mwField hN
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.C ((k.factorial : N)⁻¹) * (MvPolynomial.X 0) ^ k

lemma ev1_expTaylorPoly (hN : ModelsMW N) (d : ℕ) (x : N) :
    letI := mwField hN
    ev1 hN (expTaylorPoly hN d) x =
      ∑ k ∈ Finset.range (d + 1), x ^ k / (k.factorial : N) := by
  letI := mwField hN
  dsimp only [ev1, expTaylorPoly]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [expLiftRing, show (0 : Fin (1 + 1)).1 < 1 from Nat.zero_lt_one, ↓reduceDIte]
  rw [div_eq_inv_mul]

lemma expPDeriv_expTaylorPoly_succ (hN : ModelsMW N) (d : ℕ) :
    letI := mwField hN
    expPDerivRing 1 0 (expTaylorPoly hN (d + 1)) = expTaylorPoly hN d := by
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  -- `expTaylorPoly` has no `X 1`, so `pderiv 1 = 0` and `pderiv 0` differentiates term-by-term.
  dsimp only [expTaylorPoly, expPDerivRing]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ']
  have h0 : pderiv (Fin.castAdd 1 0)
      (MvPolynomial.C ((Nat.factorial 0 : N)⁻¹) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ 0) +
      MvPolynomial.X (Fin.natAdd 1 0) * pderiv (Fin.natAdd 1 0)
      (MvPolynomial.C ((Nat.factorial 0 : N)⁻¹) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ 0) = 0 := by
    simp [pderiv_C]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hne : (Fin.natAdd 1 0 : Fin (1 + 1)) ≠ 0 := by decide
  have hpd1 : pderiv (Fin.natAdd 1 0)
      (MvPolynomial.C (((k + 1).factorial : N)⁻¹) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ (k + 1)) = 0 := by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz_pow,
      pderiv_X_of_ne hne.symm, smul_zero, smul_zero, smul_zero]
  rw [hpd1, mul_zero, add_zero]
  have hpd0 : pderiv (Fin.castAdd 1 0)
      (MvPolynomial.C (((k + 1).factorial : N)⁻¹) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ (k + 1)) =
      MvPolynomial.C (((k + 1).factorial : N)⁻¹) *
        (((k + 1 : ℕ) : MvPolynomial (Fin (1 + 1)) N) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ k) := by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz_pow,
      show (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 from rfl, pderiv_X_self, smul_eq_mul, smul_eq_mul,
      mul_one, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [hpd0, ← map_natCast MvPolynomial.C (k + 1), ← mul_assoc, ← map_mul]
  congr 2
  have hk1_ne : ((k + 1 : ℕ) : N) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : ((k + 1).factorial : N) = ((k + 1 : ℕ) : N) * (k.factorial : N) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, mul_inv, mul_comm (((k + 1 : ℕ) : N)⁻¹), mul_assoc, inv_mul_cancel₀ hk1_ne, mul_one]

/-- Helper: `mExp 0 = 1` with `Field N` notation. -/
private lemma mExp_zero_eq_one (hN : ModelsMW N) :
    letI := mwField hN
    mExp (0 : N) = 1 := m_exp_zero hN

/-- Helper: `mExp (a + b) = mExp a * mExp b` with `Field N` notation. -/
private lemma mExp_add_eq_mul (hN : ModelsMW N) (a b : N) :
    letI := mwField hN
    mExp (a + b) = mExp a * mExp b := m_exp_add hN a b

/-- Helper: `mExp 1 ≤ 4` in any model `N ⊨ mwAxioms`. -/
lemma mExp_one_le_four (hN : ModelsMW N) :
    letI := mwField hN; letI := mwLinearOrder hN
    mExp (1 : N) ≤ 4 := by
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  have hge : (3 : N) / 4 ≤ mExp (-(1 : N) / 4) := by
    have := mw_exp_ge hN (-(1 : N) / 4)
    linarith
  have hmul : mExp ((1 : N) / 4) * mExp (-(1 : N) / 4) = 1 := by
    rw [← mExp_add_eq_mul hN, show (1 : N) / 4 + -(1 : N) / 4 = 0 by ring, mExp_zero_eq_one hN]
  have hpos : 0 < mExp ((1 : N) / 4) := mw_exp_pos hN _
  have hle1 : mExp ((1 : N) / 4) ≤ 4 / 3 := by
    have h1 : mExp ((1 : N) / 4) * ((3 : N) / 4) ≤ 1 := by
      calc mExp ((1 : N) / 4) * ((3 : N) / 4)
          ≤ mExp ((1 : N) / 4) * mExp (-(1 : N) / 4) := mul_le_mul_of_nonneg_left hge (le_of_lt hpos)
        _ = 1 := hmul
    linarith
  have hpow : mExp (1 : N) = (mExp ((1 : N) / 4)) ^ 4 := by
    have h1 : (1 : N) = (1 : N) / 4 + ((1 : N) / 4 + ((1 : N) / 4 + (1 : N) / 4)) := by ring
    rw [h1, mExp_add_eq_mul hN, mExp_add_eq_mul hN, mExp_add_eq_mul hN]; ring
  rw [hpow]
  have hsq : (mExp ((1 : N) / 4)) ^ 2 ≤ (4 / 3 : N) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (mExp ((1 : N) / 4))]

/-- Helper: if `P : MvPolynomial (Fin 2) N` satisfies `ev1 hN (expPDerivRing 1 0 P) t ≥ 0` on
`[a, b]`, then `ev1 hN P a ≤ ev1 hN P b`. -/
private lemma ev1_mono_of_deriv_nonneg (hN : ModelsMW N)
    (P : letI := mwField hN; MvPolynomial (Fin (1 + 1)) N) (a b : N) :
    letI := mwField hN; letI := mwLinearOrder hN
    a ≤ b →
    (∀ t : N, a ≤ t → t ≤ b → 0 ≤ ev1 hN (expPDerivRing 1 0 P) t) →
    ev1 hN P a ≤ ev1 hN P b := by
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  intro hab hderiv
  by_cases heq : a = b
  · subst heq; exact le_refl _
  · have hlt : a < b := lt_of_le_of_ne hab heq
    -- Apply `mw_rolle_expPoly` to `Q(t) = (b - a) * P(t) - (P(b) - P(a)) * t`!
    let Q : MvPolynomial (Fin (1 + 1)) N :=
      MvPolynomial.C (b - a) * P - MvPolynomial.C (ev1 hN P b - ev1 hN P a) * MvPolynomial.X 0
    have hQab : ev1 hN Q a = ev1 hN Q b := by
      simp only [Q, ev1_sub, ev1_mul, ev1_C, ev1_X0]; ring
    obtain ⟨c, hac, hcb, hc0⟩ := mw_rolle_expPoly hN Q a b hlt hQab
    have hQd : expPDerivRing 1 0 Q =
        MvPolynomial.C (b - a) * expPDerivRing 1 0 P -
        MvPolynomial.C (ev1 hN P b - ev1 hN P a) := by
      dsimp only [Q, expPDerivRing]
      have hne : (Fin.natAdd 1 0 : Fin (1 + 1)) ≠ 0 := by decide
      simp only [map_sub, Derivation.leibniz, pderiv_C, smul_zero, add_zero,
        show (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 from rfl, pderiv_X_self,
        pderiv_X_of_ne hne.symm, smul_eq_mul, mul_one, mul_zero, sub_zero, mul_sub]
      ring
    rw [hQd, ev1_sub, ev1_mul, ev1_C, ev1_C] at hc0
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hnn := hderiv c (le_of_lt hac) (le_of_lt hcb)
    nlinarith

/-- **Arbitrary-Order Taylor Bound for `mExp`** in any model `N ⊨ mwAxioms`:
for `|x| ≤ 1` and any `d : ℕ`,
`|mExp x - ∑_{k=0}^d x^k / k!| ≤ 4 * |x|^{d+1} / (d+1)!`. -/
theorem mw_exp_taylor_bound (hN : ModelsMW N) (d : ℕ) (x : N) :
    letI := mwField hN; letI := mwLinearOrder hN
    |x| ≤ 1 →
    |mExp x - ∑ k ∈ Finset.range (d + 1), x ^ k / (k.factorial : N)| ≤
      4 * |x| ^ (d + 1) / ((d + 1).factorial : N) := by
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  induction d generalizing x with
  | zero =>
      intro hx1
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      -- `|mExp x - 1| ≤ 4 * |x|` for `|x| ≤ 1`
      have hexp_le : ∀ t : N, |t| ≤ 1 → mExp t ≤ 4 := fun t ht =>
        le_trans (mExp_mono hN (abs_le.mp ht).2) (mExp_one_le_four hN)
      -- Consider `P_+ = 4 * X_0 - X_1` and `P_- = X_1 + 4 * X_0`:
      -- `P_+' = 4 - mExp t ≥ 0` and `P_-' = mExp t + 4 ≥ 0` on `[-1, 1]`!
      let Pp : MvPolynomial (Fin (1 + 1)) N := MvPolynomial.C 4 * MvPolynomial.X 0 - MvPolynomial.X 1
      let Pm : MvPolynomial (Fin (1 + 1)) N := MvPolynomial.X 1 + MvPolynomial.C 4 * MvPolynomial.X 0
      have hPp_d : ∀ t : N, |t| ≤ 1 → 0 ≤ ev1 hN (expPDerivRing 1 0 Pp) t := fun t ht => by
        have hd : expPDerivRing 1 0 Pp = MvPolynomial.C 4 - MvPolynomial.X 1 := by
          dsimp only [Pp, expPDerivRing]
          have hne01 : (0 : Fin (1 + 1)) ≠ 1 := by decide
          rw [show (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 from rfl,
            show (Fin.natAdd 1 0 : Fin (1 + 1)) = 1 from rfl]
          simp [Derivation.leibniz, pderiv_X_of_ne hne01, pderiv_X_of_ne hne01.symm]
          ring
        rw [hd, ev1_sub, ev1_C, ev1_X1]; linarith [hexp_le t ht]
      have hPm_d : ∀ t : N, |t| ≤ 1 → 0 ≤ ev1 hN (expPDerivRing 1 0 Pm) t := fun t ht => by
        have hd : expPDerivRing 1 0 Pm = MvPolynomial.X 1 + MvPolynomial.C 4 := by
          dsimp only [Pm, expPDerivRing]
          have hne01 : (0 : Fin (1 + 1)) ≠ 1 := by decide
          rw [show (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 from rfl,
            show (Fin.natAdd 1 0 : Fin (1 + 1)) = 1 from rfl]
          simp [Derivation.leibniz, pderiv_X_of_ne hne01, pderiv_X_of_ne hne01.symm]
          ring
        rw [hd, ev1_add, ev1_X1, ev1_C]; linarith [mw_exp_pos hN t]
      rcases le_total 0 x with hx0 | hx0
      · have h1 := ev1_mono_of_deriv_nonneg hN Pp 0 x hx0 (fun t ht0 htx =>
          hPp_d t (abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hx1).2]⟩))
        have h2 := ev1_mono_of_deriv_nonneg hN Pm 0 x hx0 (fun t ht0 htx =>
          hPm_d t (abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hx1).2]⟩))
        simp only [Pp, Pm, ev1_sub, ev1_add, ev1_mul, ev1_C, ev1_X0, ev1_X1, mExp_zero_eq_one hN] at h1 h2
        rw [abs_of_nonneg hx0, abs_le]; constructor <;> linarith
      · have h1 := ev1_mono_of_deriv_nonneg hN Pp x 0 hx0 (fun t htx ht0 =>
          hPp_d t (abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1], by linarith⟩))
        have h2 := ev1_mono_of_deriv_nonneg hN Pm x 0 hx0 (fun t htx ht0 =>
          hPm_d t (abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1], by linarith⟩))
        simp only [Pp, Pm, ev1_sub, ev1_add, ev1_mul, ev1_C, ev1_X0, ev1_X1, mExp_zero_eq_one hN] at h1 h2
        rw [abs_of_nonpos hx0, abs_le]; constructor <;> linarith
  | succ d ih =>
      intro hx1
      let Rnext : MvPolynomial (Fin (1 + 1)) N := MvPolynomial.X 1 - expTaylorPoly hN (d + 1)
      let Rcur : MvPolynomial (Fin (1 + 1)) N := MvPolynomial.X 1 - expTaylorPoly hN d
      have hRd : expPDerivRing 1 0 Rnext = Rcur := by
        dsimp only [Rnext, Rcur, expPDerivRing]
        have hne01 : (0 : Fin (1 + 1)) ≠ 1 := by decide
        have hX1 : expPDerivRing 1 0 (MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) N) = MvPolynomial.X 1 := by
          dsimp only [expPDerivRing]
          rw [show (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 from rfl,
            show (Fin.natAdd 1 0 : Fin (1 + 1)) = 1 from rfl]
          simp [pderiv_X_of_ne hne01.symm, pderiv_X_self]
        calc pderiv (Fin.castAdd 1 0) (MvPolynomial.X 1 - expTaylorPoly hN (d + 1)) +
              MvPolynomial.X (Fin.natAdd 1 0) * pderiv (Fin.natAdd 1 0) (MvPolynomial.X 1 - expTaylorPoly hN (d + 1))
            = expPDerivRing 1 0 (MvPolynomial.X 1) - expPDerivRing 1 0 (expTaylorPoly hN (d + 1)) := by
              dsimp only [expPDerivRing]; simp only [map_sub, mul_sub]; ring
          _ = MvPolynomial.X 1 - expTaylorPoly hN d := by rw [hX1, expPDeriv_expTaylorPoly_succ hN d]
      have hRnext0 : ev1 hN Rnext 0 = 0 := by
        simp only [Rnext, ev1_sub, ev1_X1, ev1_expTaylorPoly, mExp_zero_eq_one hN]
        rw [Finset.sum_range_succ']
        simp [zero_pow]
      have hfac_pos : (0 : N) < ((d + 2).factorial : N) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (d + 2))
      have hfac_succ : ((d + 2).factorial : N) = ((d + 2 : ℕ) : N) * ((d + 1).factorial : N) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hmon_d : ∀ (s : N), expPDerivRing 1 0
          (MvPolynomial.C (4 * s / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2)) =
          MvPolynomial.C (4 * s / ((d + 1).factorial : N)) * (MvPolynomial.X 0) ^ (d + 1) := fun s => by
        dsimp only [expPDerivRing]
        have hne01 : (0 : Fin (1 + 1)) ≠ 1 := by decide
        rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz_pow,
          show (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 from rfl, pderiv_X_self,
          Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz_pow,
          show (Fin.natAdd 1 0 : Fin (1 + 1)) = 1 from rfl, pderiv_X_of_ne hne01,
          smul_zero, smul_zero, smul_zero, mul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_one,
          nsmul_eq_mul, show d + 2 - 1 = d + 1 from rfl, ← map_natCast MvPolynomial.C (d + 2), ← mul_assoc, ← map_mul]
        congr 2
        have hd2_ne : ((d + 2 : ℕ) : N) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [hfac_succ]; field_simp [hd2_ne, ne_of_gt (Nat.cast_pos (α := N) |>.mpr (Nat.factorial_pos (d + 1)))]
      rcases le_total 0 x with hx0 | hx0
      · -- `0 ≤ x ≤ 1`: use `4 * X_0^{d+2} / (d+2)! ± Rnext`
        let Pp := MvPolynomial.C (4 * 1 / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2) - Rnext
        let Pm := MvPolynomial.C (4 * 1 / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2) + Rnext
        have hPp_d : ∀ t : N, 0 ≤ t → t ≤ x → 0 ≤ ev1 hN (expPDerivRing 1 0 Pp) t := fun t ht0 htx => by
          have hd : expPDerivRing 1 0 Pp =
              MvPolynomial.C (4 * 1 / ((d + 1).factorial : N)) * (MvPolynomial.X 0) ^ (d + 1) - Rcur := by
            dsimp only [Pp]; rw [← hmon_d 1, ← hRd]; dsimp only [expPDerivRing]; simp only [map_sub, mul_sub]; ring
          rw [hd, ev1_sub, ev1_mul, ev1_C, show ev1 hN ((MvPolynomial.X 0) ^ (d + 1)) t = t ^ (d + 1) by
            simp [ev1, expLiftRing] ]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hx1).2]⟩
          have hih := ih t ht1
          rw [abs_of_nonneg ht0] at hih
          have hRcur : ev1 hN Rcur t = mExp t - ∑ k ∈ Finset.range (d + 1), t ^ k / (k.factorial : N) := by
            simp only [Rcur, ev1_sub, ev1_X1, ev1_expTaylorPoly]
          rw [hRcur]
          have hle := (abs_le.mp hih).2
          linarith [show 4 * 1 / ((d + 1).factorial : N) * t ^ (d + 1) = 4 * t ^ (d + 1) / ((d + 1).factorial : N) by ring]
        have hPm_d : ∀ t : N, 0 ≤ t → t ≤ x → 0 ≤ ev1 hN (expPDerivRing 1 0 Pm) t := fun t ht0 htx => by
          have hd : expPDerivRing 1 0 Pm =
              MvPolynomial.C (4 * 1 / ((d + 1).factorial : N)) * (MvPolynomial.X 0) ^ (d + 1) + Rcur := by
            dsimp only [Pm]; rw [← hmon_d 1, ← hRd]; dsimp only [expPDerivRing]; simp only [map_add, mul_add]; ring
          rw [hd, ev1_add, ev1_mul, ev1_C, show ev1 hN ((MvPolynomial.X 0) ^ (d + 1)) t = t ^ (d + 1) by
            simp [ev1, expLiftRing] ]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hx1).2]⟩
          have hih := ih t ht1
          rw [abs_of_nonneg ht0] at hih
          have hRcur : ev1 hN Rcur t = mExp t - ∑ k ∈ Finset.range (d + 1), t ^ k / (k.factorial : N) := by
            simp only [Rcur, ev1_sub, ev1_X1, ev1_expTaylorPoly]
          rw [hRcur]
          have hge := (abs_le.mp hih).1
          linarith [show 4 * 1 / ((d + 1).factorial : N) * t ^ (d + 1) = 4 * t ^ (d + 1) / ((d + 1).factorial : N) by ring]
        have h1 := ev1_mono_of_deriv_nonneg hN Pp 0 x hx0 hPp_d
        have h2 := ev1_mono_of_deriv_nonneg hN Pm 0 x hx0 hPm_d
        have hpow_ev : ∀ u : N, ev1 hN ((MvPolynomial.X 0) ^ (d + 2)) u = u ^ (d + 2) := fun u => by
          simp [ev1, expLiftRing]
        simp only [Pp, Pm, ev1_sub, ev1_add, ev1_mul, ev1_C, hpow_ev, zero_pow (Nat.succ_ne_zero _),
          mul_zero, hRnext0, sub_zero, add_zero] at h1 h2
        have hRnextx : ev1 hN Rnext x = mExp x - ∑ k ∈ Finset.range (d + 2), x ^ k / (k.factorial : N) := by
          simp only [Rnext, ev1_sub, ev1_X1, ev1_expTaylorPoly]
        rw [hRnextx] at h1 h2
        rw [abs_of_nonneg hx0, abs_le]
        have heq_rhs : 4 * 1 / ((d + 2).factorial : N) * x ^ (d + 2) = 4 * x ^ (d + 2) / ((d + 2).factorial : N) := by ring
        constructor <;> linarith
      · -- `-1 ≤ x ≤ 0`: `|t| = -t`, so `|t|^{d+1} = (-1)^{d+1} * t^{d+1}`, and we want
        -- `|Rnext x| ≤ 4 * (-x)^{d+2} / (d+2)! = 4 * (-1)^{d+2} * x^{d+2} / (d+2)!`!
        let sgn : N := (-1 : N) ^ (d + 1)
        let Pp := Rnext - MvPolynomial.C (4 * sgn / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2)
        let Pm := MvPolynomial.C (4 * sgn / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2) + Rnext
        -- Wait: on `[x, 0]`, `d/dt (4 * (-t)^{d+2} / (d+2)!) = -4 * (-t)^{d+1} / (d+1)! = -4 * sgn * t^{d+1} / (d+1)!`.
        -- So `d/dt (Rnext + 4 * (-t)^{d+2}/(d+2)!) = Rcur - 4 * (-t)^{d+1}/(d+1)! ≤ 0` on `[x, 0]`,
        -- hence `d/dt (-Rnext - 4 * (-t)^{d+2}/(d+2)!) ≥ 0` on `[x, 0]`,
        -- and `d/dt (Rnext - 4 * (-t)^{d+2}/(d+2)!) = Rcur + 4 * (-t)^{d+1}/(d+1)! ≥ 0` on `[x, 0]`!
        let Q1 := MvPolynomial.C (4 * (-sgn) / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2) - Rnext
        let Q2 := Rnext - MvPolynomial.C (4 * (-sgn) / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2)
        -- Actually check sign: `(-t)^{d+2} = (-1)^{d+2} * t^{d+2} = (-sgn) * t^{d+2}`!
        -- So `d/dt (4 * (-sgn) * t^{d+2} / (d+2)!) = 4 * (-sgn) * t^{d+1} / (d+1)! = -4 * (-t)^{d+1} / (d+1)!`.
        -- Thus:
        -- `(Rnext - 4 * (-sgn) * t^{d+2}/(d+2)!)' = Rcur + 4 * (-t)^{d+1}/(d+1)! ≥ 0` (so `Q2(x) ≤ Q2(0) = 0`, i.e. `Rnext x ≤ 4 * (-x)^{d+2}/(d+2)!`),
        -- `(-Rnext - 4 * (-sgn) * t^{d+2}/(d+2)!)' = -Rcur + 4 * (-t)^{d+1}/(d+1)! ≥ 0` (so `Q3(x) ≤ Q3(0) = 0`, i.e. `-Rnext x ≤ 4 * (-x)^{d+2}/(d+2)!`)!
        let Q3 := -Rnext - MvPolynomial.C (4 * (-sgn) / ((d + 2).factorial : N)) * (MvPolynomial.X 0) ^ (d + 2)
        have hpow_neg : ∀ (k : ℕ) (t : N), (-t) ^ k = (-1 : N) ^ k * t ^ k := fun k t => by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hQ2_d : ∀ t : N, x ≤ t → t ≤ 0 → 0 ≤ ev1 hN (expPDerivRing 1 0 Q2) t := fun t hxt ht0 => by
          have hd : expPDerivRing 1 0 Q2 =
              Rcur - MvPolynomial.C (4 * (-sgn) / ((d + 1).factorial : N)) * (MvPolynomial.X 0) ^ (d + 1) := by
            dsimp only [Q2]; rw [← hmon_d (-sgn), ← hRd]; dsimp only [expPDerivRing]; simp only [map_sub, mul_sub]; ring
          rw [hd, ev1_sub, ev1_mul, ev1_C, show ev1 hN ((MvPolynomial.X 0) ^ (d + 1)) t = t ^ (d + 1) by
            simp [ev1, expLiftRing] ]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1], by linarith⟩
          have hih := ih t ht1
          rw [abs_of_nonpos ht0, hpow_neg] at hih
          have hRcur : ev1 hN Rcur t = mExp t - ∑ k ∈ Finset.range (d + 1), t ^ k / (k.factorial : N) := by
            simp only [Rcur, ev1_sub, ev1_X1, ev1_expTaylorPoly]
          rw [hRcur]
          have hge := (abs_le.mp hih).1
          have heq : 4 * (-sgn) / ((d + 1).factorial : N) * t ^ (d + 1) =
              -(4 * ((-1 : N) ^ (d + 1) * t ^ (d + 1)) / ((d + 1).factorial : N)) := by
            dsimp only [sgn]; ring
          linarith
        have hQ3_d : ∀ t : N, x ≤ t → t ≤ 0 → 0 ≤ ev1 hN (expPDerivRing 1 0 Q3) t := fun t hxt ht0 => by
          have hd : expPDerivRing 1 0 Q3 =
              -Rcur - MvPolynomial.C (4 * (-sgn) / ((d + 1).factorial : N)) * (MvPolynomial.X 0) ^ (d + 1) := by
            dsimp only [Q3]; rw [← hmon_d (-sgn), ← hRd]; dsimp only [expPDerivRing]; simp only [map_sub, map_neg, mul_sub, mul_neg]; ring
          rw [hd, ev1_sub, ev1_neg, ev1_mul, ev1_C, show ev1 hN ((MvPolynomial.X 0) ^ (d + 1)) t = t ^ (d + 1) by
            simp [ev1, expLiftRing] ]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1], by linarith⟩
          have hih := ih t ht1
          rw [abs_of_nonpos ht0, hpow_neg] at hih
          have hRcur : ev1 hN Rcur t = mExp t - ∑ k ∈ Finset.range (d + 1), t ^ k / (k.factorial : N) := by
            simp only [Rcur, ev1_sub, ev1_X1, ev1_expTaylorPoly]
          rw [hRcur]
          have hle := (abs_le.mp hih).2
          have heq : 4 * (-sgn) / ((d + 1).factorial : N) * t ^ (d + 1) =
              -(4 * ((-1 : N) ^ (d + 1) * t ^ (d + 1)) / ((d + 1).factorial : N)) := by
            dsimp only [sgn]; ring
          linarith
        have h1 := ev1_mono_of_deriv_nonneg hN Q2 x 0 hx0 hQ2_d
        have h2 := ev1_mono_of_deriv_nonneg hN Q3 x 0 hx0 hQ3_d
        have hpow_ev : ∀ u : N, ev1 hN ((MvPolynomial.X 0) ^ (d + 2)) u = u ^ (d + 2) := fun u => by
          simp [ev1, expLiftRing]
        simp only [Q2, Q3, ev1_sub, ev1_neg, ev1_mul, ev1_C, hpow_ev, zero_pow (Nat.succ_ne_zero _),
          mul_zero, hRnext0, neg_zero, sub_zero] at h1 h2
        have hRnextx : ev1 hN Rnext x = mExp x - ∑ k ∈ Finset.range (d + 2), x ^ k / (k.factorial : N) := by
          simp only [Rnext, ev1_sub, ev1_X1, ev1_expTaylorPoly]
        rw [hRnextx] at h1 h2
        rw [abs_of_nonpos hx0, hpow_neg, pow_succ, abs_le]
        have heq_rhs : 4 * (-sgn) / ((d + 2).factorial : N) * x ^ (d + 2) =
            4 * ((-1 : N) ^ (d + 1) * (-1 : N) * x ^ (d + 2)) / ((d + 2).factorial : N) := by
          dsimp only [sgn]; ring
        constructor <;> linarith

end ExpTaylor

/-! ## Section 2: Infinitesimal Transcendence of `mExp` over Arbitrary Subfields -/

section InfinitesimalTranscendence

variable {N : Type*} [ringUnaryLang.Structure N]

private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

/-- Truncated Taylor polynomial `∑_{k=0}^d X^k / k!` in `Polynomial K`. -/
private noncomputable def taylorPolyK {K : Type*} [Field K] (d : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C ((k.factorial : K)⁻¹) * Polynomial.X ^ k

private lemma coeff_taylorPolyK {K : Type*} [Field K] (d r : ℕ) :
    (taylorPolyK (K := K) d).coeff r = if r ≤ d then (r.factorial : K)⁻¹ else 0 := by
  unfold taylorPolyK
  rw [poly_finset_sum_coeff]
  by_cases hr : r ≤ d
  · rw [if_pos hr, Finset.sum_eq_single r]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hkr
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hkr.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma derivative_taylorPolyK_succ {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (taylorPolyK (K := K) (d + 1)).derivative = taylorPolyK (K := K) d := by
  ext r
  rw [Polynomial.coeff_derivative, coeff_taylorPolyK, coeff_taylorPolyK]
  split_ifs with h1 h2
  · have hr_ne : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast at hr_ne ⊢
    field_simp [hr_ne]
  · omega
  · omega
  · simp

private lemma coeff_pow_mod {K : Type*} [CommRing K] (f g : Polynomial K) (d : ℕ)
    (hfg : ∀ r ≤ d, f.coeff r = g.coeff r) :
    ∀ (m : ℕ) (r : ℕ), r ≤ d → (f ^ m).coeff r = (g ^ m).coeff r := by
  intro m; induction m with
  | zero => intro r _; simp
  | succ m ih =>
      intro r hr
      rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega), hfg p.2 (by omega)]

private lemma coeff_mul_mod {K : Type*} [CommRing K] (a f g : Polynomial K) (d : ℕ)
    (hfg : ∀ r ≤ d, f.coeff r = g.coeff r) :
    ∀ r ≤ d, (a * f).coeff r = (a * g).coeff r := by
  intro r hr
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hfg p.2 (by omega)]

/-- Formal `exp`-substitution into `Q : Polynomial (Polynomial K)`: `∑_{j} Q.coeff j * (taylorPolyK d)^j`. -/
private noncomputable def evalTaylorPoly {K : Type*} [Field K]
    (Q : Polynomial (Polynomial K)) (d : ℕ) : Polynomial K :=
  Q.eval (taylorPolyK d)

private lemma evalTaylorPoly_coeff_stable {K : Type*} [Field K]
    (Q : Polynomial (Polynomial K)) {d₁ d₂ r : ℕ} (hr1 : r ≤ d₁) (hr2 : r ≤ d₂) :
    (evalTaylorPoly Q d₁).coeff r = (evalTaylorPoly Q d₂).coeff r := by
  have hT : ∀ k ≤ r, (taylorPolyK (K := K) d₁).coeff k = (taylorPolyK (K := K) d₂).coeff k := fun k hk => by
    rw [coeff_taylorPolyK, coeff_taylorPolyK, if_pos (le_trans hk hr1), if_pos (le_trans hk hr2)]
  unfold evalTaylorPoly
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    poly_finset_sum_coeff, poly_finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact coeff_mul_mod (Q.coeff j) _ _ r (coeff_pow_mod _ _ r hT j) r (le_refl r)

/-- Differential operator `D_Y(∑ a_j Y^j) = ∑ (a_j' + j * a_j) Y^j` on `Polynomial (Polynomial K)`. -/
private noncomputable def expDiffPoly {K : Type*} [Field K]
    (Q : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  ∑ j ∈ Q.support, Polynomial.monomial j ((Q.coeff j).derivative + Polynomial.C (j : K) * Q.coeff j)

private lemma expDiffPoly_coeff {K : Type*} [Field K]
    (Q : Polynomial (Polynomial K)) (j : ℕ) :
    (expDiffPoly Q).coeff j = (Q.coeff j).derivative + Polynomial.C (j : K) * Q.coeff j := by
  unfold expDiffPoly
  rw [poly_finset_sum_coeff]
  by_cases hj : j ∈ Q.support
  · rw [Finset.sum_eq_single j]
    · exact Polynomial.coeff_monomial_same j _
    · intro k _ hkj; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hkj)
    · intro h; exact absurd hj h
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.derivative_zero, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hj (h ▸ hk))

private lemma expDiffPoly_evalTaylor_mod {K : Type*} [Field K] [CharZero K]
    (Q : Polynomial (Polynomial K)) (d : ℕ) :
    ∀ r ≤ d, (evalTaylorPoly Q (d + 1)).derivative.coeff r = (evalTaylorPoly (expDiffPoly Q) d).coeff r := by
  intro r hr
  have hT_eq : ∀ k ≤ d, (taylorPolyK (K := K) (d + 1)).coeff k = (taylorPolyK (K := K) d).coeff k := fun k hk => by
    rw [coeff_taylorPolyK, coeff_taylorPolyK, if_pos (by omega), if_pos hk]
  have hderiv : (evalTaylorPoly Q (d + 1)).derivative =
      ∑ j ∈ Q.support, ((Q.coeff j).derivative * (taylorPolyK (d + 1)) ^ j +
        Q.coeff j * (Polynomial.C (j : K) * (taylorPolyK (d + 1)) ^ (j - 1) * taylorPolyK d)) := by
    unfold evalTaylorPoly
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, derivative_taylorPolyK_succ]
  rw [hderiv, poly_finset_sum_coeff]
  have hrhs : evalTaylorPoly (expDiffPoly Q) d =
      ∑ j ∈ Q.support, ((Q.coeff j).derivative * (taylorPolyK d) ^ j +
        Q.coeff j * (Polynomial.C (j : K) * (taylorPolyK d) ^ j)) := by
    unfold evalTaylorPoly expDiffPoly
    change Polynomial.evalRingHom (taylorPolyK d) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Polynomial.eval (taylorPolyK d) _ = _
    rw [Polynomial.eval_monomial]; ring
  rw [hrhs, poly_finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  congr 1
  · exact coeff_mul_mod _ _ _ d (coeff_pow_mod _ _ d hT_eq j) r hr
  · refine coeff_mul_mod (Q.coeff j) _ _ d (fun k hk => ?_) r hr
    cases j with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [mul_assoc]
        refine coeff_mul_mod (Polynomial.C ((m + 1 : ℕ) : K)) _ _ d (fun s hs => ?_) k hk
        rw [pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [coeff_pow_mod _ _ d hT_eq m p.1 (by omega)]

/-- Formal algebraic independence of `X` and `exp(X)` in `K[[X]]` (stated via `evalTaylorPoly`):
if `(evalTaylorPoly Q d).coeff r = 0` for all `r ≤ d`, then `Q = 0`. -/
private lemma eq_zero_of_evalTaylorPoly_zero {K : Type*} [Field K] [CharZero K] :
    ∀ (m : ℕ) (Q : Polynomial (Polynomial K)), Q.natDegree ≤ m →
      (∀ d r, r ≤ d → (evalTaylorPoly Q d).coeff r = 0) → Q = 0 := by
  intro m
  induction m with
  | zero =>
      intro Q hdeg h0
      have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [hQ]
      have ha0 : Q.coeff 0 = 0 := by
        ext r
        have h := h0 r r (le_refl r)
        rw [hQ] at h
        simpa [evalTaylorPoly] using h
      rw [ha0, map_zero]
  | succ m ih =>
      intro Q hdeg h0
      by_cases hle : Q.natDegree ≤ m
      · exact ih Q hle h0
      · have hdeg_eq : Q.natDegree = m + 1 := by omega
        have ham_ne : Q.coeff (m + 1) ≠ 0 := by
          rw [← hdeg_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
            intro hQ0; rw [hQ0, Polynomial.natDegree_zero] at hdeg_eq; omega)
        -- Form `Qtilde = C (a_m' + (m+1)*a_m) * Q - C a_m * expDiffPoly Q`, which has `natDegree ≤ m`!
        let am := Q.coeff (m + 1)
        let bm := am.derivative + Polynomial.C ((m + 1 : ℕ) : K) * am
        let Qtilde : Polynomial (Polynomial K) := Polynomial.C bm * Q - Polynomial.C am * expDiffPoly Q
        have hQt_coeff : ∀ j, Qtilde.coeff j = bm * Q.coeff j - am * (expDiffPoly Q).coeff j := fun j => by
          simp [Qtilde]
        have hQt_deg : Qtilde.natDegree ≤ m := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [hQt_coeff j, expDiffPoly_coeff]
          by_cases hjeq : j = m + 1
          · subst hjeq; dsimp only [am, bm]; ring
          · have hgt : Q.natDegree < j := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have hQt_zero : ∀ d r, r ≤ d → (evalTaylorPoly Qtilde d).coeff r = 0 := by
          intro d r hr
          have hev : evalTaylorPoly Qtilde d =
              bm * evalTaylorPoly Q d - am * evalTaylorPoly (expDiffPoly Q) d := by
            simp [evalTaylorPoly, Qtilde]
          rw [hev, Polynomial.coeff_sub]
          have h1 : (bm * evalTaylorPoly Q d).coeff r = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            rw [h0 d p.2 (by omega), mul_zero]
          have h2 : (am * evalTaylorPoly (expDiffPoly Q) d).coeff r = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hp2 : p.2 ≤ d := by omega
            rw [← expDiffPoly_evalTaylor_mod Q d p.2 hp2, Polynomial.coeff_derivative,
              h0 (d + 1) (p.2 + 1) (by omega), zero_mul, mul_zero]
          rw [h1, h2, sub_self]
        have hQt0 : Qtilde = 0 := ih Qtilde hQt_deg hQt_zero
        -- Therefore for every `j < m + 1`, `Q.coeff j = 0` (by comparing degrees in `X`!)
        have hj_zero : ∀ j < m + 1, Q.coeff j = 0 := by
          intro j hj
          by_contra haj_ne
          have hrel := congr_arg (fun p => p.coeff j) hQt0
          rw [Polynomial.coeff_zero, hQt_coeff j, expDiffPoly_coeff, sub_eq_zero] at hrel
          dsimp only [bm] at hrel
          have hdiff : Polynomial.C (((m + 1 - j : ℕ) : K)) * (am * Q.coeff j) =
              am * (Q.coeff j).derivative - am.derivative * Q.coeff j := by
            have hcast : ((m + 1 - j : ℕ) : K) = ((m + 1 : ℕ) : K) - (j : K) :=
              Nat.cast_sub (le_of_lt hj)
            rw [hcast, map_sub]
            linear_combination hrel
          have hc_ne : (((m + 1 - j : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hdeg_lhs : (Polynomial.C (((m + 1 - j : ℕ) : K)) * (am * Q.coeff j)).natDegree =
              am.natDegree + (Q.coeff j).natDegree := by
            rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_mul ham_ne haj_ne]
          -- Degree of `am * aj' - am' * aj` is strictly `< am.natDegree + aj.natDegree` (or it's `0`)!
          have h1_lt : (am * (Q.coeff j).derivative).natDegree < am.natDegree + (Q.coeff j).natDegree ∨
              (Q.coeff j).derivative = 0 := by
            by_cases h0' : (Q.coeff j).derivative = 0
            · exact Or.inr h0'
            · left
              rw [Polynomial.natDegree_mul ham_ne h0']
              have hnz : (Q.coeff j).natDegree ≠ 0 := fun h => h0' (Polynomial.derivative_eq_zero.mpr h)
              exact Nat.add_lt_add_left (Polynomial.natDegree_derivative_lt hnz) am.natDegree
          have h2_lt : (am.derivative * Q.coeff j).natDegree < am.natDegree + (Q.coeff j).natDegree ∨
              am.derivative = 0 := by
            by_cases h0' : am.derivative = 0
            · exact Or.inr h0'
            · left
              rw [Polynomial.natDegree_mul h0' haj_ne]
              have : am.natDegree ≠ 0 := fun h => h0' (Polynomial.derivative_eq_zero.mpr h)
              have := Polynomial.natDegree_derivative_lt this
              omega
          have hcoeff_top : (am * (Q.coeff j).derivative - am.derivative * Q.coeff j).coeff
              (am.natDegree + (Q.coeff j).natDegree) = 0 := by
            rw [Polynomial.coeff_sub]
            have hc1 : (am * (Q.coeff j).derivative).coeff (am.natDegree + (Q.coeff j).natDegree) = 0 := by
              rcases h1_lt with hlt | h0'
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
              · rw [h0', mul_zero, Polynomial.coeff_zero]
            have hc2 : (am.derivative * Q.coeff j).coeff (am.natDegree + (Q.coeff j).natDegree) = 0 := by
              rcases h2_lt with hlt | h0'
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
              · rw [h0', zero_mul, Polynomial.coeff_zero]
            rw [hc1, hc2, sub_self]
          rw [← hdiff] at hcoeff_top
          have hne_top : (Polynomial.C (((m + 1 - j : ℕ) : K)) * (am * Q.coeff j)).coeff
              (am.natDegree + (Q.coeff j).natDegree) ≠ 0 := by
            rw [← hdeg_lhs]
            exact Polynomial.leadingCoeff_ne_zero.mpr
              (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (mul_ne_zero ham_ne haj_ne))
          exact hne_top hcoeff_top
        -- Now `Q = monomial (m + 1) am`, so `evalTaylorPoly Q d = am * (taylorPolyK d)^{m+1}`!
        -- Pick the smallest `k` with `am.coeff k ≠ 0`: since `(taylorPolyK k)^{m+1}` has constant term `1`,
        -- `(evalTaylorPoly Q k).coeff k = am.coeff k ≠ 0`, contradiction!
        have hQ_mon : Q = Polynomial.monomial (m + 1) am := by
          apply Polynomial.ext; intro j
          by_cases hjeq : j = m + 1
          · subst hjeq; simp [am]
          · rw [Polynomial.coeff_monomial_of_ne _ hjeq]
            by_cases hlt : j < m + 1
            · exact hj_zero j hlt
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg_eq]; omega)
        have hsupp_ne : am.support.Nonempty := Polynomial.support_nonempty.mpr ham_ne
        let k₀ := am.support.min' hsupp_ne
        have hk₀_ne : am.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp (Finset.min'_mem _ hsupp_ne)
        have hk₀_min : ∀ s < k₀, am.coeff s = 0 := fun s hs => by
          by_contra hne
          have hle := Finset.min'_le am.support s (Polynomial.mem_support_iff.mpr hne)
          omega
        have h0_k₀ := h0 k₀ k₀ (le_refl k₀)
        rw [hQ_mon] at h0_k₀
        unfold evalTaylorPoly at h0_k₀
        rw [Polynomial.eval_monomial, Polynomial.coeff_mul] at h0_k₀
        have hsum_single : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k₀,
            am.coeff p.1 * ((taylorPolyK (K := K) k₀) ^ (m + 1)).coeff p.2 =
            am.coeff k₀ * ((taylorPolyK (K := K) k₀) ^ (m + 1)).coeff 0 := by
          rw [Finset.sum_eq_single (k₀, 0)]
          · intro p hp hpne
            have hp_sum : p.1 + p.2 = k₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hp1_lt : p.1 < k₀ := by
              by_contra hge
              have hp1 : p.1 = k₀ := by omega
              have hp2 : p.2 = 0 := by omega
              exact hpne (Prod.ext hp1 hp2)
            rw [hk₀_min p.1 hp1_lt, zero_mul]
          · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k₀)) h
        have hconst : ((taylorPolyK (K := K) k₀) ^ (m + 1)).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero, coeff_taylorPolyK, if_pos (Nat.zero_le _)]
          simp
        rw [hsum_single, hconst, mul_one] at h0_k₀
        exact absurd h0_k₀ hk₀_ne

/-- **Quantitative Lower Bound for Infinitesimal `mExp` over Arbitrary Subfields**:
If `K : Subfield N` and `ε ∈ N` is nonzero and infinitesimal with respect to `K`
(`∀ c : K, 0 < c.1 → |ε| < c.1`), then for every nonzero `P : MvPolynomial (Fin (1 + 1)) K`,
there exist `c : K` (`0 < c.1`) and `r : ℕ` such that
`c.1 * |ε| ^ r ≤ |aeval (expLiftRing mExp 1 (fun _ => ε)) P|`. -/
theorem exp_infinitesimal_lower_bound (hN : ModelsMW N)
    (K : letI := mwField hN; Subfield N) (ε : N) :
    letI := mwField hN; letI := mwLinearOrder hN
    ε ≠ 0 →
    (∀ c : K, 0 < c.1 → |ε| < c.1) →
    ∀ P : MvPolynomial (Fin (1 + 1)) K, P ≠ 0 →
      ∃ (c : K) (r : ℕ), 0 < c.1 ∧
        c.1 * |ε| ^ r ≤ |aeval (expLiftRing (mExp (M := N)) 1 (fun _ => ε)) P| := by
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  intro hε_ne hε_inf P hP_ne
  let valP : N := aeval (expLiftRing (mExp (M := N)) 1 (fun _ => ε)) P
  have hε_abs_pos : 0 < |ε| := abs_pos.mpr hε_ne
  have hε_le_1 : |ε| ≤ 1 := le_of_lt (hε_inf 1 zero_lt_one)
  -- Build `Q : Polynomial (Polynomial K)` directly from `P.support`!
  let Q : Polynomial (Polynomial K) :=
    ∑ α ∈ P.support, Polynomial.monomial (α 1) (Polynomial.monomial (α 0) (P.coeff α))
  have hQ_coeff : ∀ j i : ℕ, (Q.coeff j).coeff i = P.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) := by
    intro j i
    dsimp only [Q]
    rw [poly_finset_sum_coeff, poly_finset_sum_coeff]
    by_cases hmem : Finsupp.equivFunOnFinite.symm ![i, j] ∈ P.support
    · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm ![i, j])]
      · have h1 : (Finsupp.equivFunOnFinite.symm ![i, j] : Fin 2 →₀ ℕ) 1 = j := rfl
        have h0 : (Finsupp.equivFunOnFinite.symm ![i, j] : Fin 2 →₀ ℕ) 0 = i := rfl
        rw [h1, Polynomial.coeff_monomial_same, h0, Polynomial.coeff_monomial_same]
      · intro α _ hαne
        by_cases hj : α 1 = j
        · rw [hj, Polynomial.coeff_monomial_same]
          have hi : α 0 ≠ i := fun hi0 => hαne (by
            ext k; fin_cases k
            · exact hi0
            · exact hj)
          exact Polynomial.coeff_monomial_of_ne _ hi.symm
        · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hj), Polynomial.coeff_zero]
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun α hα => ?_
      by_cases hj : α 1 = j
      · rw [hj, Polynomial.coeff_monomial_same]
        have hi : α 0 ≠ i := fun hi0 => hmem (by
          have heq : α = Finsupp.equivFunOnFinite.symm ![i, j] := by
            ext k; fin_cases k <;> assumption
          exact heq ▸ hα)
        exact Polynomial.coeff_monomial_of_ne _ hi.symm
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hj), Polynomial.coeff_zero]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP_ne
    apply MvPolynomial.ext; intro α
    have h := congr_arg (fun q : Polynomial (Polynomial K) => (q.coeff (α 1)).coeff (α 0)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero, hQ_coeff] at h
    have hα : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by
      ext k; fin_cases k <;> rfl
    rw [hα] at h
    exact h
  -- Evaluate `Q` at `(ε, mExp ε)` = `valP`!
  have hQ_ev0 : ∑ j ∈ Q.support, Polynomial.aeval ε (Q.coeff j) * (mExp ε) ^ j = valP := by
    have hev : ∑ j ∈ Q.support, Polynomial.aeval ε (Q.coeff j) * (mExp ε) ^ j =
        aeval (expLiftRing (mExp (M := N)) 1 (fun _ => ε)) P := by
      -- Show both equal `∑ α ∈ P.support, (P.coeff α).1 * ε^(α 0) * (mExp ε)^(α 1)`
      have h1 : aeval (expLiftRing (mExp (M := N)) 1 (fun _ => ε)) P =
          ∑ α ∈ P.support, (P.coeff α).1 * ε ^ (α 0) * (mExp ε) ^ (α 1) := by
        conv_lhs => rw [MvPolynomial.as_sum P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset α (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_two]
        simp only [expLiftRing, show (0 : Fin (1 + 1)).1 < 1 from Nat.zero_lt_one, ↓reduceDIte,
          show ¬((1 : Fin (1 + 1)).1 < 1) from Nat.not_lt.mpr (le_refl 1)]
        change (P.coeff α).1 * (ε ^ α 0 * mExp ε ^ α 1) = _
        ring
      have h2 : ∑ j ∈ Q.support, Polynomial.aeval ε (Q.coeff j) * (mExp ε) ^ j =
          ∑ α ∈ P.support, (P.coeff α).1 * ε ^ (α 0) * (mExp ε) ^ (α 1) := by
        have hsub : Q.support ⊆ Finset.range (Q.natDegree + 1) :=
          fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
        have hsum_Q : ∑ j ∈ Q.support, Polynomial.aeval ε (Q.coeff j) * (mExp ε) ^ j =
            ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.aeval ε (Q.coeff j) * (mExp ε) ^ j :=
          Finset.sum_subset hsub fun j _ hj => by
            rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_mul]
        rw [hsum_Q]
        -- Substitute `Q = ∑ α ∈ P.support, monomial (α 1) (monomial (α 0) (P.coeff α))`
        have hQ_eval : ∀ j, Polynomial.aeval ε (Q.coeff j) =
            ∑ α ∈ P.support, if α 1 = j then (P.coeff α).1 * ε ^ (α 0) else 0 := fun j => by
          dsimp only [Q]
          rw [poly_finset_sum_coeff, map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hj : α 1 = j
          · rw [if_pos hj, hj, Polynomial.coeff_monomial_same, Polynomial.aeval_monomial]
            rfl
          · rw [if_neg hj, Polynomial.coeff_monomial_of_ne _ (Ne.symm hj), map_zero]
        simp_rw [hQ_eval, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hα1_le : α 1 < Q.natDegree + 1 := by
          have hmem : α 1 ∈ Q.support := by
            rw [Polynomial.mem_support_iff]
            intro h0
            have hc := congr_arg (fun p : Polynomial K => p.coeff (α 0)) h0
            rw [Polynomial.coeff_zero, hQ_coeff] at hc
            have hαeq : Finsupp.equivFunOnFinite.symm ![α 0, α 1] = α := by ext k; fin_cases k <;> rfl
            rw [hαeq] at hc
            exact MvPolynomial.mem_support_iff.mp hα hc
          exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hmem)
        rw [Finset.sum_eq_single (α 1)]
        · rw [if_pos rfl]
        · intro j _ hj; rw [if_neg (Ne.symm hj), zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr hα1_le) h
      rw [h1, h2]
    exact hev
  -- Bound `|aeval ε (evalTaylorPoly Q d)| ≤ C_Q * |ε|^{d+1}` for some `C_Q : K` (`0 < C_Q.1`)!
  have hT_ev : ∀ d : ℕ, Polynomial.aeval ε (taylorPolyK (K := K) d) =
      ∑ k ∈ Finset.range (d + 1), ε ^ k / (k.factorial : N) := fun d => by
    unfold taylorPolyK
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    change (((k.factorial : K)⁻¹ : K) : N) * ε ^ k = _
    push_cast; rw [div_eq_inv_mul]
  have hT_err : ∀ d : ℕ, |mExp ε - Polynomial.aeval ε (taylorPolyK (K := K) d)| ≤ 4 * |ε| ^ (d + 1) := fun d => by
    rw [hT_ev d]
    have h1 := mw_exp_taylor_bound hN d ε hε_le_1
    have hfac_ge : (1 : N) ≤ ((d + 1).factorial : N) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (d + 1))
    calc |mExp ε - ∑ k ∈ Finset.range (d + 1), ε ^ k / (k.factorial : N)|
        ≤ 4 * |ε| ^ (d + 1) / ((d + 1).factorial : N) := h1
      _ ≤ 4 * |ε| ^ (d + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac_ge
      _ = 4 * |ε| ^ (d + 1) := div_one _
  have hmExp_le4 : |mExp ε| ≤ 4 := by
    rw [abs_of_pos (mw_exp_pos hN ε)]
    exact le_trans (mExp_mono hN (abs_le.mp hε_le_1).2) (mExp_one_le_four hN)
  have hT_le8 : ∀ d : ℕ, |Polynomial.aeval ε (taylorPolyK (K := K) d)| ≤ 8 := fun d => by
    have h1 := hT_err d
    have hpow : |ε| ^ (d + 1) ≤ 1 := pow_le_one₀ (abs_nonneg ε) hε_le_1
    have htri : |Polynomial.aeval ε (taylorPolyK (K := K) d)| ≤
        |mExp ε| + |mExp ε - Polynomial.aeval ε (taylorPolyK (K := K) d)| := by
      have : Polynomial.aeval ε (taylorPolyK (K := K) d) =
          mExp ε - (mExp ε - Polynomial.aeval ε (taylorPolyK (K := K) d)) := by ring
      conv_lhs => rw [this]
      exact abs_sub _ _
    linarith
  -- Bound `|aeval ε f|` by a constant in `K` for any `f : Polynomial K`!
  have hpoly_bound : ∀ f : Polynomial K, ∃ B : K, 0 < B.1 ∧ |Polynomial.aeval ε f| ≤ B.1 := fun f => by
    let Bval : N := 1 + ∑ k ∈ f.support, |(f.coeff k).1|
    have hB_mem : Bval ∈ K := by
      refine K.add_mem K.one_mem (K.sum_mem fun k _ => ?_)
      rcases le_total 0 (f.coeff k).1 with h | h
      · rw [abs_of_nonneg h]; exact (f.coeff k).2
      · rw [abs_of_nonpos h]; exact K.neg_mem (f.coeff k).2
    refine ⟨⟨Bval, hB_mem⟩, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ k ∈ f.support, |(f.coeff k).1| := Finset.sum_nonneg fun k _ => abs_nonneg _
      linarith
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      calc |∑ k ∈ f.support, (f.coeff k).1 * ε ^ k|
          ≤ ∑ k ∈ f.support, |(f.coeff k).1 * ε ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ f.support, |(f.coeff k).1| * |ε| ^ k :=
            Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ f.support, |(f.coeff k).1| :=
            Finset.sum_le_sum fun k _ =>
              mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hε_le_1)
        _ ≤ Bval := by dsimp only [Bval]; linarith
  choose Bf hBf_pos hBf_le using fun j : ℕ => hpoly_bound (Q.coeff j)
  -- Uniform constant `C_Q ∈ K` such that `|aeval ε (evalTaylorPoly Q d)| ≤ C_Q * |ε|^{d+1}`!
  let CQ_val : N := 1 + ∑ j ∈ Q.support, (Bf j).1 * ((j : N) * 8 ^ j * 4)
  have hCQ_mem : CQ_val ∈ K :=
    K.add_mem K.one_mem (K.sum_mem fun j _ => K.mul_mem (Bf j).2
      (K.mul_mem (K.mul_mem (natCast_mem K j) (K.pow_mem (natCast_mem K 8) j)) (natCast_mem K 4)))
  let CQ : K := ⟨CQ_val, hCQ_mem⟩
  have hCQ_pos : 0 < CQ.1 := by
    have hnn : 0 ≤ ∑ j ∈ Q.support, (Bf j).1 * ((j : N) * 8 ^ j * 4) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hBf_pos j)) (by positivity)
    dsimp only [CQ, CQ_val]; linarith
  have hpow_diff : ∀ (a b : N) (j : ℕ), |a| ≤ 8 → |b| ≤ 8 →
      |a ^ j - b ^ j| ≤ (j : N) * 8 ^ j * |a - b| := by
    intro a b j ha hb
    induction j with
    | zero => simp
    | succ j ih =>
        have h1 : a ^ (j + 1) - b ^ (j + 1) = a * (a ^ j - b ^ j) + (a - b) * b ^ j := by ring
        rw [h1]
        have hbj : |b| ^ j ≤ 8 ^ j := pow_le_pow_left₀ (abs_nonneg b) hb j
        have h8j_nn : (0 : N) ≤ 8 ^ j := pow_nonneg (by norm_num) j
        calc |a * (a ^ j - b ^ j) + (a - b) * b ^ j|
            ≤ |a * (a ^ j - b ^ j)| + |(a - b) * b ^ j| := abs_add_le _ _
          _ = |a| * |a ^ j - b ^ j| + |a - b| * |b| ^ j := by rw [abs_mul, abs_mul, abs_pow]
          _ ≤ 8 * ((j : N) * 8 ^ j * |a - b|) + |a - b| * 8 ^ j := by
              nlinarith [abs_nonneg (a ^ j - b ^ j), abs_nonneg (a - b)]
          _ ≤ ((j + 1 : ℕ) : N) * 8 ^ (j + 1) * |a - b| := by
              push_cast; rw [pow_succ]; nlinarith [abs_nonneg (a - b), h8j_nn]
  have hEval_err : ∀ d : ℕ, |Polynomial.aeval ε (evalTaylorPoly Q d) - valP| ≤ CQ.1 * |ε| ^ (d + 1) := fun d => by
    have hev_Td : Polynomial.aeval ε (evalTaylorPoly Q d) =
        ∑ j ∈ Q.support, Polynomial.aeval ε (Q.coeff j) * (Polynomial.aeval ε (taylorPolyK (K := K) d)) ^ j := by
      unfold evalTaylorPoly
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]
    rw [hev_Td, ← hQ_ev0, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Q.support, (Polynomial.aeval ε (Q.coeff j) * (Polynomial.aeval ε (taylorPolyK (K := K) d)) ^ j -
            Polynomial.aeval ε (Q.coeff j) * (mExp ε) ^ j)|
        ≤ ∑ j ∈ Q.support, |Polynomial.aeval ε (Q.coeff j) *
            ((Polynomial.aeval ε (taylorPolyK (K := K) d)) ^ j - (mExp ε) ^ j)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [mul_sub]
      _ = ∑ j ∈ Q.support, |Polynomial.aeval ε (Q.coeff j)| *
            |(Polynomial.aeval ε (taylorPolyK (K := K) d)) ^ j - (mExp ε) ^ j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ Q.support, (Bf j).1 * ((j : N) * 8 ^ j * (4 * |ε| ^ (d + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hpd := hpow_diff (Polynomial.aeval ε (taylorPolyK (K := K) d)) (mExp ε) j
            (hT_le8 d) (by linarith)
          rw [abs_sub_comm (Polynomial.aeval ε (taylorPolyK (K := K) d)) (mExp ε)] at hpd
          have hpd2 : |(Polynomial.aeval ε (taylorPolyK (K := K) d)) ^ j - (mExp ε) ^ j| ≤
              (j : N) * 8 ^ j * (4 * |ε| ^ (d + 1)) :=
            le_trans hpd (mul_le_mul_of_nonneg_left (hT_err d) (by positivity))
          exact mul_le_mul (hBf_le j) hpd2 (abs_nonneg _) (le_of_lt (hBf_pos j))
      _ = (∑ j ∈ Q.support, (Bf j).1 * ((j : N) * 8 ^ j * 4)) * |ε| ^ (d + 1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ CQ.1 * |ε| ^ (d + 1) := by
          dsimp only [CQ, CQ_val]; nlinarith [pow_nonneg (abs_nonneg ε) (d + 1)]
  -- Since `Q ≠ 0`, by `eq_zero_of_evalTaylorPoly_zero`, there is a smallest `r : ℕ` with `(evalTaylorPoly Q r).coeff r ≠ 0`!
  have hex_r : ∃ r : ℕ, (evalTaylorPoly Q r).coeff r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_ne (eq_zero_of_evalTaylorPoly_zero Q.natDegree Q (le_refl _) fun d r hr => by
      rw [evalTaylorPoly_coeff_stable Q hr (le_refl r)]; exact hall r)
  have hex_r_min : ∃ r : ℕ, (evalTaylorPoly Q r).coeff r ≠ 0 ∧
      ∀ k < r, (evalTaylorPoly Q k).coeff k = 0 := by
    classical
    exact ⟨Nat.find hex_r, Nat.find_spec hex_r, fun k hk => by
      by_contra hne; exact Nat.find_min hex_r hk hne⟩
  obtain ⟨r, hr_ne, hr_min⟩ := hex_r_min
  let f := evalTaylorPoly Q r
  have hlt0 : ∀ k < r, f.coeff k = 0 := fun k hk => by
    rw [evalTaylorPoly_coeff_stable Q (le_of_lt hk) (le_refl k)]
    exact hr_min k hk
  let tail : N := ∑ k ∈ f.support.filter (r < ·), (f.coeff k).1 * ε ^ (k - (r + 1))
  have hsplit : Polynomial.aeval ε f = (f.coeff r).1 * ε ^ r + tail * ε ^ (r + 1) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hpart : f.support = (f.support.filter (· < r)) ∪
        ((f.support.filter (· = r)) ∪ (f.support.filter (r < ·))) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        rcases lt_trichotomy k r with h | h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr (Or.inl ⟨hk, h⟩)
        · exact Or.inr (Or.inr ⟨hk, h⟩)
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj1 : Disjoint (f.support.filter (· < r))
        ((f.support.filter (· = r)) ∪ (f.support.filter (r < ·))) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have hk1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · have := (Finset.mem_filter.mp h2a).2; omega
      · have := (Finset.mem_filter.mp h2b).2; omega
    have hdisj2 : Disjoint (f.support.filter (· = r)) (f.support.filter (r < ·)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hsum_lt : ∑ k ∈ f.support.filter (· < r), (f.coeff k).1 * ε ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hlt0 k (Finset.mem_filter.mp hk).2]; simp
    have hsum_eq : ∑ k ∈ f.support.filter (· = r), (f.coeff k).1 * ε ^ k = (f.coeff r).1 * ε ^ r := by
      by_cases hr : r ∈ f.support
      · rw [Finset.sum_eq_single r]
        · intro k hk hne; exact absurd (Finset.mem_filter.mp hk).2 hne
        · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hr, rfl⟩))
      · rw [Polynomial.notMem_support_iff.mp hr]; simp only [ZeroMemClass.coe_zero, zero_mul]
        exact Finset.sum_eq_zero fun k hk => absurd ((Finset.mem_filter.mp hk).2 ▸ (Finset.mem_filter.mp hk).1) hr
    have hsum_gt : ∑ k ∈ f.support.filter (r < ·), (f.coeff k).1 * ε ^ k = tail * ε ^ (r + 1) := by
      dsimp only [tail]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hge : r + 1 ≤ k := (Finset.mem_filter.mp hk).2
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
    change ∑ k ∈ f.support.filter (· < r), (f.coeff k).1 * ε ^ k +
        (∑ k ∈ f.support.filter (· = r), (f.coeff k).1 * ε ^ k +
          ∑ k ∈ f.support.filter (r < ·), (f.coeff k).1 * ε ^ k) = _
    rw [hsum_lt, hsum_eq, hsum_gt, zero_add]
  let Btail_val : N := 1 + ∑ k ∈ f.support.filter (r < ·), |(f.coeff k).1|
  have hBtail_mem : Btail_val ∈ K :=
    K.add_mem K.one_mem (K.sum_mem fun k _ => by
      rcases le_total 0 (f.coeff k).1 with h | h
      · rw [abs_of_nonneg h]; exact (f.coeff k).2
      · rw [abs_of_nonpos h]; exact K.neg_mem (f.coeff k).2)
  have htail_le : |tail| ≤ Btail_val := by
    calc |tail| ≤ ∑ k ∈ f.support.filter (r < ·), |(f.coeff k).1 * ε ^ (k - (r + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ f.support.filter (r < ·), |(f.coeff k).1| * |ε| ^ (k - (r + 1)) :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ k ∈ f.support.filter (r < ·), |(f.coeff k).1| :=
          Finset.sum_le_sum fun k _ =>
            mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hε_le_1)
      _ ≤ Btail_val := by dsimp only [Btail_val]; linarith
  have hle_pow : |(f.coeff r).1| * |ε| ^ r ≤ |valP| + (CQ.1 + Btail_val) * |ε| ^ (r + 1) := by
    have h1 : (f.coeff r).1 * ε ^ r = valP + ((Polynomial.aeval ε f - valP) - tail * ε ^ (r + 1)) := by linarith
    have h2 : |(f.coeff r).1| * |ε| ^ r = |(f.coeff r).1 * ε ^ r| := by rw [abs_mul, abs_pow]
    have h3 : |(f.coeff r).1 * ε ^ r| ≤ |valP| + |(Polynomial.aeval ε f - valP) - tail * ε ^ (r + 1)| := by
      rw [h1]; exact abs_add_le _ _
    have h4 : |(Polynomial.aeval ε f - valP) - tail * ε ^ (r + 1)| ≤
        |Polynomial.aeval ε f - valP| + |tail * ε ^ (r + 1)| := abs_sub _ _
    have h5 : |tail * ε ^ (r + 1)| = |tail| * |ε| ^ (r + 1) := by rw [abs_mul, abs_pow]
    have h6 : |tail| * |ε| ^ (r + 1) ≤ Btail_val * |ε| ^ (r + 1) :=
      mul_le_mul_of_nonneg_right htail_le (pow_nonneg (abs_nonneg _) _)
    have h7 := hEval_err r
    linarith
  have hfr_pos : 0 < |(f.coeff r).1| := abs_pos.mpr (fun h => hr_ne (Subtype.ext h))
  have hden_pos : 0 < 2 * (CQ.1 + Btail_val) := by
    have hnn : 0 ≤ ∑ k ∈ f.support.filter (r < ·), |(f.coeff k).1| :=
      Finset.sum_nonneg fun k _ => abs_nonneg _
    dsimp only [Btail_val]; linarith
  have hfr_mem : |(f.coeff r).1| ∈ K := by
    rcases le_total 0 (f.coeff r).1 with h | h
    · rw [abs_of_nonneg h]; exact (f.coeff r).2
    · rw [abs_of_nonpos h]; exact K.neg_mem (f.coeff r).2
  have hc_mem : |(f.coeff r).1| / (2 * (CQ.1 + Btail_val)) ∈ K :=
    K.div_mem hfr_mem (K.mul_mem (natCast_mem K 2) (K.add_mem CQ.2 hBtail_mem))
  have hlt := hε_inf ⟨|(f.coeff r).1| / (2 * (CQ.1 + Btail_val)), hc_mem⟩ (div_pos hfr_pos hden_pos)
  have hmul : (CQ.1 + Btail_val) * |ε| < |(f.coeff r).1| / 2 := by
    have h1 := mul_lt_mul_of_pos_left hlt hden_pos
    rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at h1
    linarith
  have hhalf_mem : |(f.coeff r).1| / 2 ∈ K := K.div_mem hfr_mem (natCast_mem K 2)
  refine ⟨⟨|(f.coeff r).1| / 2, hhalf_mem⟩, r, by linarith, ?_⟩
  rw [pow_succ] at hle_pow
  have hpow_pos : 0 < |ε| ^ r := pow_pos hε_abs_pos r
  nlinarith

/-- **Infinitesimal Transcendence of `mExp` over Arbitrary Subfields**:
If `K : Subfield N` and `ε ∈ N` is nonzero and infinitesimal with respect to `K`
(`∀ c : K, 0 < c.1 → |ε| < c.1`), then `{ε, mExp ε}` is algebraically independent over `K`
(equivalently, no nonzero `P : MvPolynomial (Fin (1 + 1)) K` vanishes at `(ε, mExp ε)`). -/
theorem exp_infinitesimal_transcendental (hN : ModelsMW N)
    (K : letI := mwField hN; Subfield N) (ε : N) :
    letI := mwField hN; letI := mwLinearOrder hN
    ε ≠ 0 →
    (∀ c : K, 0 < c.1 → |ε| < c.1) →
    ∀ P : MvPolynomial (Fin (1 + 1)) K, P ≠ 0 →
      aeval (expLiftRing (mExp (M := N)) 1 (fun _ => ε)) P ≠ 0 := by
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hN
  intro hε_ne hε_inf P hP_ne hP0
  obtain ⟨c, r, hc_pos, hle⟩ := exp_infinitesimal_lower_bound hN K ε hε_ne hε_inf P hP_ne
  rw [hP0, abs_zero] at hle
  have hpos : 0 < c.1 * |ε| ^ r := mul_pos hc_pos (pow_pos (abs_pos.mpr hε_ne) r)
  linarith

end InfinitesimalTranscendence

end FODecide.RealExp
