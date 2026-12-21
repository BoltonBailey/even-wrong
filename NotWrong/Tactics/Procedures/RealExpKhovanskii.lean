module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Khovanskii's Finiteness Theorem for Exponential Polynomials

This module establishes computable uniform finiteness bounds for zero sets of exponential
polynomials over `ℝ`:
1. **Real Non-Degenerate Bézout's Theorem (`real_bezout_nondeg`)**: any system of `n` real
   polynomials of total degree `≤ d` in `n` variables has at most `(d + 1)^n` non-degenerate real
   zeros. Proved completely elementarily via `Q_i = P_i + ε X_i^{d+1}`, total-degree reduction
   modulo `(Q_1, ..., Q_n)`, Lagrange interpolation, and the Inverse Function Theorem.
-/

namespace FODecide.RealExp

open MvPolynomial

/-! ## Section 1: Real Non-Degenerate Bézout's Theorem -/

/-- Smoothness of `aeval` on `Fin n → ℝ` for real multivariate polynomials. -/
lemma contDiff_aeval_real {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have : (fun x : Fin n → ℝ => aeval x (C a)) = fun _ => a := by
        funext x; simp
      rw [this]; exact contDiff_const
  | add p q ihp ihq =>
      have : (fun x : Fin n → ℝ => aeval x (p + q)) = fun x => aeval x p + aeval x q := by
        funext x; simp
      rw [this]; exact ihp.add ihq
  | mul_X p j ihp =>
      have : (fun x : Fin n → ℝ => aeval x (p * X j)) = fun x => aeval x p * x j := by
        funext x; simp
      rw [this]
      exact ihp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff

/-- Derivative of `aeval` on `Fin n → ℝ` for real multivariate polynomials. -/
lemma hasFDerivAt_aeval_real {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => aeval y P)
      (∑ j : Fin n, aeval x (pderiv j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h0 : (∑ j : Fin n, aeval x (pderiv j (C a)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp
      rw [h0]
      have hf : (fun y : Fin n → ℝ => aeval y (C a)) = fun _ => a := by
        funext y; simp
      rw [hf]; exact hasFDerivAt_const a x
  | add p q ihp ihq =>
      have hf : (fun y : Fin n → ℝ => aeval y (p + q)) = fun y => aeval y p + aeval y q := by
        funext y; simp
      rw [hf]
      have hder : (∑ j : Fin n, aeval x (pderiv j (p + q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
          (∑ j : Fin n, aeval x (pderiv j p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) +
          (∑ j : Fin n, aeval x (pderiv j q) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := by
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [map_add]; ring
      rw [hder]
      exact ihp.fun_add ihq
  | mul_X p i ihp =>
      have hf : (fun y : Fin n → ℝ => aeval y (p * X i)) = fun y => aeval y p * y i := by
        funext y; simp
      rw [hf]
      have hproj : HasFDerivAt (fun y : Fin n → ℝ => y i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      have hmul := ihp.fun_mul hproj
      have hder : (∑ j : Fin n, aeval x (pderiv j (p * X i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
          aeval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          x i • (∑ j : Fin n, aeval x (pderiv j p) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := by
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Finset.mul_sum]
        have hi : aeval x p * v i =
            ∑ j : Fin n, (if j = i then aeval x p else 0) * v j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hi, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp; ring
        · simp [hji, Ne.symm hji]; ring
      rw [hder]
      exact hmul.congr_fderiv (by ext v; simp [add_comm])

/-- Perturbation persistence: near a non-degenerate zero `a` of `F : (Fin n → ℝ) → (Fin n → ℝ)`,
    for any smooth perturbation `G : (Fin n → ℝ) → (Fin n → ℝ)` and any open ball `U` around `a`,
    for all sufficiently small `ε > 0`, `F x + ε • G x = 0` has a solution in `U`. -/
lemma exists_zero_perturbed {n : ℕ}
    (F G : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (a : Fin n → ℝ) (hFa : F a = 0)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hF_deriv : HasFDerivAt F (Matrix.toLin' M).toContinuousLinearMap a)
    (hM_det : M.det ≠ 0)
    (U : Set (Fin n → ℝ)) (hU : U ∈ nhds a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → ∃ x ∈ U, ∀ i, F x i + ε * G x i = 0 := by
  -- Apply the Implicit Function Theorem to H(ε, x) = (ε, F(x) + ε • G(x)) at (0, a)!
  let H : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (p.1, F p.2 + p.1 • G p.2)
  have hH_cd : ContDiff ℝ 1 H :=
    contDiff_fst.prodMk ((hF.comp contDiff_snd).add (contDiff_fst.smul (hG.comp contDiff_snd)))
  -- Derivative of H at (0, a) is (dε, dε • G a + M.mulVec dx), which is invertible!
  let L_lin : ℝ × (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    { toFun := fun v => (v.1, v.1 • G a + M.mulVec v.2)
      map_add' := fun u v => by
        ext
        · rfl
        · simp [add_smul, Matrix.mulVec_add]; abel
      map_smul' := fun r v => by
        ext
        · rfl
        · simp [smul_smul, Matrix.mulVec_smul, smul_add] }
  let L_inv : ℝ × (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    { toFun := fun w => (w.1, M⁻¹.mulVec (w.2 - w.1 • G a))
      map_add' := fun u v => by
        ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, add_smul, Matrix.mulVec_add]
          rw [show u.2 + v.2 - (u.1 • G a + v.1 • G a) = (u.2 - u.1 • G a) + (v.2 - v.1 • G a) by abel,
            Matrix.mulVec_add]
      map_smul' := fun r w => by
        ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul]
          rw [show r • w.2 - r • (w.1 • G a) = r • (w.2 - w.1 • G a) by rw [smul_sub],
            Matrix.mulVec_smul]
          simp [RingHom.id_apply] }
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  let eH : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (ℝ × (Fin n → ℝ)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := L_lin
        invFun := L_inv
        left_inv := fun v => by
          ext
          · rfl
          · simp [L_lin, L_inv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit]
        right_inv := fun w => by
          ext
          · rfl
          · simp [L_lin, L_inv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit] }
  have hH_deriv : HasFDerivAt H (eH : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) (0, a) := by
    have h1 : HasFDerivAt (fun p : ℝ × (Fin n → ℝ) => p.1)
        (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) (0, a) := hasFDerivAt_fst
    have h2F : HasFDerivAt (fun p : ℝ × (Fin n → ℝ) => F p.2)
        ((Matrix.toLin' M).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)))
        (0, a) := hF_deriv.comp (0, a) hasFDerivAt_snd
    have h2G : HasFDerivAt (fun p : ℝ × (Fin n → ℝ) => p.1 • G p.2)
        ((0 : ℝ) • ((fderiv ℝ G a).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) +
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (G a)) (0, a) :=
      h1.smul (((hG.differentiable one_ne_zero a).hasFDerivAt).comp (0, a) hasFDerivAt_snd)
    have hprod := h1.prodMk (h2F.fun_add h2G)
    have hderiv_eq : (eH : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) =
        (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).prod
          ((Matrix.toLin' M).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)) +
            ((0 : ℝ) • ((fderiv ℝ G a).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) +
              (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).smulRight (G a))) := by
      apply ContinuousLinearMap.ext; rintro ⟨t, v⟩
      apply Prod.ext
      · rfl
      · simp [eH, L_lin, add_comm]
    rw [hderiv_eq]
    exact hprod
  have hH_at : ContDiffAt ℝ 1 H (0, a) := hH_cd.contDiffAt
  have hH_strict : HasStrictFDerivAt H (eH : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) (0, a) :=
    hH_at.hasStrictFDerivAt hH_deriv one_ne_zero
  let Hinv := hH_at.localInverse hH_deriv one_ne_zero
  have hH0 : H (0, a) = (0, 0) := by simp [H, hFa]
  have hri : ∀ᶠ q in nhds (0, (0 : Fin n → ℝ)), H (Hinv q) = q := by
    rw [← hH0]; exact hH_strict.eventually_right_inverse
  have hHinv_cont : ContinuousAt Hinv (0, (0 : Fin n → ℝ)) := by
    rw [← hH0]; exact (hH_at.to_localInverse hH_deriv one_ne_zero).continuousAt
  have hHinv0 : Hinv (0, (0 : Fin n → ℝ)) = (0, a) := by
    rw [← hH0]; exact hH_at.localInverse_apply_image hH_deriv one_ne_zero
  have hmemU : ∀ᶠ q in nhds (0, (0 : Fin n → ℝ)), (Hinv q).2 ∈ U := by
    have hcont2 : ContinuousAt (fun q => (Hinv q).2) (0, (0 : Fin n → ℝ)) :=
      continuous_snd.continuousAt.comp hHinv_cont
    have hU' : U ∈ nhds ((Hinv (0, (0 : Fin n → ℝ))).2) := by rwa [hHinv0]
    exact hcont2.eventually hU'
  have hev : ∀ᶠ ε : ℝ in nhds (0 : ℝ),
      H (Hinv (ε, (0 : Fin n → ℝ))) = (ε, (0 : Fin n → ℝ)) ∧ (Hinv (ε, (0 : Fin n → ℝ))).2 ∈ U := by
    have hmap : ContinuousAt (fun ε : ℝ => (ε, (0 : Fin n → ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact hmap.eventually (hri.and hmemU)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := hev
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hε_dist : dist ε 0 < ε₀ := by simpa [Real.dist_eq] using hε
  obtain ⟨hHeq, hxU⟩ := hball hε_dist
  refine ⟨(Hinv (ε, 0)).2, hxU, fun i => ?_⟩
  have hfst : (Hinv (ε, 0)).1 = ε := congr_arg Prod.fst hHeq
  have hsnd : F (Hinv (ε, 0)).2 + (Hinv (ε, 0)).1 • G (Hinv (ε, 0)).2 = 0 :=
    congr_arg Prod.snd hHeq
  rw [hfst] at hsnd
  simpa using congr_fun hsnd i

/-- Total-degree reduction modulo `(P_i + ε X_i^{d+1})`: every polynomial in `ℝ[X₁, ..., Xₙ]`
    is congruent modulo `I = Ideal.span {P_i + ε X_i^{d+1}}` to an `ℝ`-linear combination of
    monomials `X^e` with `∀ i, e i ≤ d`. -/
lemma span_quotient_le_deg_bound {n d : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ d) {ε : ℝ} (hε : ε ≠ 0) :
    let Q : Fin n → MvPolynomial (Fin n) ℝ := fun i => P i + C ε * (X i) ^ (d + 1)
    let I : Ideal (MvPolynomial (Fin n) ℝ) := Ideal.span (Set.range Q)
    let B : Finset (Fin n → Fin (d + 1)) := Finset.univ
    let gen : (Fin n → Fin (d + 1)) → MvPolynomial (Fin n) ℝ ⧸ I :=
      fun e => Ideal.Quotient.mk I (∏ i : Fin n, (X i) ^ (e i).val)
    ⊤ ≤ Submodule.span ℝ (Set.range gen) := by
  intro Q I B gen
  let S : Submodule ℝ (MvPolynomial (Fin n) ℝ ⧸ I) := Submodule.span ℝ (Set.range gen)
  -- Show by strong induction on D that every f with totalDegree f ≤ D maps into S
  have hred : ∀ D : ℕ, ∀ f : MvPolynomial (Fin n) ℝ,
      f.totalDegree ≤ D → Ideal.Quotient.mk I f ∈ S := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
        intro f hf
        rw [f.as_sum, map_sum]
        refine Submodule.sum_mem S fun m hm => ?_
        have hm_deg : m.sum (fun _ k => k) ≤ D :=
          le_trans (Finset.le_sup (f := fun s => s.sum fun _ k => k) hm) hf
        by_cases hle : ∀ i : Fin n, m i ≤ d
        · -- Monomial already has all exponents ≤ d!
          let e : Fin n → Fin (d + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hle i)⟩
          have hmon : monomial m (f.coeff m) = C (f.coeff m) * ∏ i : Fin n, (X i) ^ (e i).val := by
            rw [monomial_eq]
            congr 1
            rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          rw [hmon, map_mul]
          have hC : Ideal.Quotient.mk I (C (f.coeff m)) = algebraMap ℝ _ (f.coeff m) := rfl
          rw [hC, ← Algebra.smul_def]
          exact Submodule.smul_mem S _ (Submodule.subset_span ⟨e, rfl⟩)
        · -- Some coordinate i has m i ≥ d + 1: reduce X_i^{d+1} ≡ -ε⁻¹ P_i (mod I)!
          push_neg at hle
          obtain ⟨i, hi⟩ := hle
          let m' : Fin n →₀ ℕ := m - Finsupp.single i (d + 1)
          have hm_eq : m = m' + Finsupp.single i (d + 1) := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [m']; omega
            · simp [m', hji]
          have hmon_split : monomial m (f.coeff m) =
              monomial m' (f.coeff m) * (X i) ^ (d + 1) := by
            rw [hm_eq, X_pow_eq_monomial, monomial_mul, mul_one]
          have hXi_eq : (X i : MvPolynomial (Fin n) ℝ) ^ (d + 1) =
              C ε⁻¹ * Q i - C ε⁻¹ * P i := by
            simp only [Q, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hε, map_one, one_mul]
            ring
          have hQ_zero : Ideal.Quotient.mk I (Q i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
          have hmk_eq : Ideal.Quotient.mk I (monomial m (f.coeff m)) =
              Ideal.Quotient.mk I (-(monomial m' (f.coeff m) * (C ε⁻¹ * P i))) := by
            rw [hmon_split, hXi_eq, mul_sub, map_sub, map_mul, map_mul, hQ_zero, mul_zero,
              mul_zero, zero_sub, map_neg]
          rw [hmk_eq]
          -- Show totalDegree (-(monomial m' (f.coeff m) * (C ε⁻¹ * P i))) < D!
          have hm'_sum : m'.sum (fun _ k => k) + (d + 1) = m.sum (fun _ k => k) := by
            have h1 : m.sum (fun _ k => k) = (m' + Finsupp.single i (d + 1)).sum (fun _ k => k) :=
              congr_arg (fun s => s.sum fun _ k => k) hm_eq
            rw [h1, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
          have hdeg_lt : (-(monomial m' (f.coeff m) * (C ε⁻¹ * P i))).totalDegree ≤ D - 1 := by
            have hneg : -(monomial m' (f.coeff m) * (C ε⁻¹ * P i)) =
                C (-1 : ℝ) * (monomial m' (f.coeff m) * (C ε⁻¹ * P i)) := by simp
            rw [hneg]
            calc (C (-1 : ℝ) * (monomial m' (f.coeff m) * (C ε⁻¹ * P i))).totalDegree
                ≤ (C (-1 : ℝ)).totalDegree + (monomial m' (f.coeff m) * (C ε⁻¹ * P i)).totalDegree :=
                  totalDegree_mul _ _
              _ ≤ 0 + ((monomial m' (f.coeff m)).totalDegree + (C ε⁻¹ * P i).totalDegree) := by
                  rw [totalDegree_C]; gcongr; exact totalDegree_mul _ _
              _ ≤ 0 + (m'.sum (fun _ k => k) + (0 + (P i).totalDegree)) := by
                  gcongr
                  · exact totalDegree_monomial_le (c := f.coeff m) m'
                  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
              _ ≤ m'.sum (fun _ k => k) + d := by linarith [hdeg i]
              _ ≤ D - 1 := by omega
          have hD_pos : 0 < D := by omega
          exact ih (D - 1) (by omega) _ hdeg_lt
  rintro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hred f.totalDegree f le_rfl

/-- **Real Non-Degenerate Bézout's Theorem**: any system of `n` real polynomials `P : Fin n → ℝ[X₁..Xₙ]`
    of total degree `≤ d` has at most `(d + 1)^n` non-degenerate real zeros. -/
theorem real_bezout_nondeg {n d : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ i, (P i).totalDegree ≤ d)
    (S : Finset (Fin n → ℝ))
    (hzeros : ∀ a ∈ S, ∀ i, aeval a (P i) = 0)
    (hnondeg : ∀ a ∈ S,
      (Matrix.of fun i j : Fin n => aeval a (pderiv j (P i))).det ≠ 0) :
    S.card ≤ (d + 1) ^ n := by
  classical
  -- Step 1: Choose pairwise disjoint open balls around points in S
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => aeval x (P i)
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => (x i) ^ (d + 1)
  have hF_cd : ContDiff ℝ 1 F :=
    contDiff_pi.mpr fun i => (contDiff_aeval_real (P i)).of_le (by simp)
  have hG_cd : ContDiff ℝ 1 G :=
    contDiff_pi.mpr fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.pow (d + 1)).of_le
        le_top
  -- Minimum pairwise separation δ > 0 between distinct points of S
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * δ ≤ dist a b := by
    by_cases hle1 : S.card ≤ 1
    · refine ⟨1, zero_lt_one, fun a ha b hb hab => ?_⟩
      exfalso; exact hab (Finset.card_le_one.mp hle1 a ha b hb)
    · let pairs := (S ×ˢ S).filter fun p => p.1 ≠ p.2
      have hp_ne : pairs.Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
      obtain ⟨p0, hp0, hp0_min⟩ := Finset.exists_min_image pairs (fun p => dist p.1 p.2) hp_ne
      have hdist_pos : 0 < dist p0.1 p0.2 :=
        dist_pos.mpr (Finset.mem_filter.mp hp0).2
      refine ⟨dist p0.1 p0.2 / 2, half_pos hdist_pos, fun a ha b hb hab => ?_⟩
      have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      linarith [hp0_min (a, b) hmem]
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hsep
  -- Step 2: For each a ∈ S, get ε₀(a) > 0 from perturbation persistence
  have hpert : ∀ a ∈ S, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, |ε| < ε₀ → ∃ x ∈ Metric.ball a δ, ∀ i, F x i + ε * G x i = 0 := by
    intro a ha
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => aeval a (pderiv j (P i))
    have hF_deriv : HasFDerivAt F (Matrix.toLin' M).toContinuousLinearMap a := by
      have hpi : HasFDerivAt F (ContinuousLinearMap.pi fun i =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
            (Matrix.toLin' M).toContinuousLinearMap) a := by
        rw [hasFDerivAt_pi]
        intro i
        have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
            (Matrix.toLin' M).toContinuousLinearMap =
            ∑ j : Fin n, aeval a (pderiv j (P i)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j := by
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            M, Matrix.of_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul]
        rw [heq]
        exact hasFDerivAt_aeval_real (P i) a
      convert hpi using 1
      ext v i; simp
    exact exists_zero_perturbed F G hF_cd hG_cd a (funext fun i => hzeros a ha i)
      M hF_deriv (hnondeg a ha) (Metric.ball a δ) (Metric.ball_mem_nhds a hδ_pos)
  -- Pick a single positive ε < min_{a ∈ S} ε₀(a)
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ S, ∃ x ∈ Metric.ball a δ, ∀ i, F x i + ε * G x i = 0 := by
    by_cases hS : S.Nonempty
    · choose εfun hεfun_pos hεfun_spec using fun a : S => hpert a.1 a.2
      obtain ⟨a0, _, ha0_min⟩ := Finset.exists_min_image (Finset.univ : Finset S) εfun
        (Finset.univ_nonempty_iff.mpr ⟨⟨hS.choose, hS.choose_spec⟩⟩)
      refine ⟨εfun a0 / 2, half_pos (hεfun_pos a0), fun a ha => ?_⟩
      apply hεfun_spec ⟨a, ha⟩
      rw [abs_of_pos (half_pos (hεfun_pos a0))]
      linarith [ha0_min ⟨a, ha⟩ (Finset.mem_univ _), hεfun_pos a0]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨1, zero_lt_one, by simp [hS]⟩
  obtain ⟨ε, hε_pos, hε_sol⟩ := hex_eps
  choose sol hsol_ball hsol_eq using fun a : S => hε_sol a.1 a.2
  have hsol_inj : Function.Injective sol := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have h1 : dist (sol a) a.1 < δ := Metric.mem_ball.mp (hsol_ball a)
    have h2 : dist (sol b) b.1 < δ := Metric.mem_ball.mp (hsol_ball b)
    have h3 : 2 * δ ≤ dist a.1 b.1 := hδ_sep a.1 a.2 b.1 b.2 hne'
    have htri : dist a.1 b.1 ≤ dist (sol a) a.1 + dist (sol b) b.1 := by
      rw [dist_comm (sol a) a.1, ← hab]; exact dist_triangle _ _ _
    linarith
  -- Step 3: Evaluate ℝ[X₁..Xₙ] / I at the S.card distinct roots `sol a`!
  let Q : Fin n → MvPolynomial (Fin n) ℝ := fun i => P i + C ε * (X i) ^ (d + 1)
  let I : Ideal (MvPolynomial (Fin n) ℝ) := Ideal.span (Set.range Q)
  have hI_vanish : ∀ f ∈ I, ∀ a : S, aeval (sol a) f = 0 := by
    intro f hf a
    refine Submodule.span_induction ?_ (by rw [map_zero])
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
    rintro _ ⟨i, rfl⟩
    simp only [Q, map_add, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact hsol_eq a i
  -- Induced linear map ev : (ℝ[X] / I) →ₗ[ℝ] (S → ℝ)
  let evPoly : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f a => aeval (sol a) f
      map_add' := fun f g => by funext a; simp
      map_smul' := fun r f => by funext a; simp }
  let ev : (MvPolynomial (Fin n) ℝ ⧸ I) →ₗ[ℝ] (S → ℝ) :=
    Submodule.liftQ (I.restrictScalars ℝ) evPoly (fun f hf => by
      funext a; exact hI_vanish f hf a)
  -- Step 4: ev is surjective (Lagrange interpolation on distinct points `sol a`)!
  have hev_surj : Function.Surjective ev := by
    intro v
    -- For each a : S, build polynomial L_a vanishing at sol b (b ≠ a) with L_a(sol a) = 1
    have hlag : ∀ a : S, ∃ L : MvPolynomial (Fin n) ℝ,
        aeval (sol a) L = 1 ∧ ∀ b : S, b ≠ a → aeval (sol b) L = 0 := by
      intro a
      let prodP : MvPolynomial (Fin n) ℝ :=
        ∏ b ∈ Finset.univ.erase a,
          ∑ j : Fin n, C (sol a j - sol b j) * (X j - C (sol b j))
      have hpos_a : aeval (sol a) prodP ≠ 0 := by
        simp only [prodP, map_prod, map_sum, map_mul, map_sub, aeval_C, aeval_X,
          Algebra.algebraMap_self, RingHom.id_apply]
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        have hba : sol a ≠ sol b := fun h =>
          (Finset.mem_erase.mp hb).1 (hsol_inj h).symm
        have hne_j : ∃ j : Fin n, sol a j ≠ sol b j := by
          by_contra hall; push_neg at hall; exact hba (funext hall)
        obtain ⟨j0, hj0⟩ := hne_j
        have hsum_pos : 0 < ∑ j : Fin n, (sol a j - sol b j) * (sol a j - sol b j) := by
          apply Finset.sum_pos' (fun j _ => mul_self_nonneg _)
          exact ⟨j0, Finset.mem_univ j0, mul_self_pos.mpr (sub_ne_zero.mpr hj0)⟩
        exact ne_of_gt hsum_pos
      refine ⟨C (aeval (sol a) prodP)⁻¹ * prodP, ?_, ?_⟩
      · rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel₀ hpos_a]
      · intro b hba
        simp only [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have h0 : aeval (sol b) prodP = 0 := by
          simp only [prodP, map_prod]
          apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
          simp only [map_sum, map_mul, map_sub, aeval_C, aeval_X, Algebra.algebraMap_self,
            RingHom.id_apply, sub_self, mul_zero, Finset.sum_const_zero]
        rw [h0, mul_zero]
    choose L hLa hLb using hlag
    refine ⟨Ideal.Quotient.mk I (∑ a : S, C (v a) * L a), ?_⟩
    funext b
    change aeval (sol b) (∑ a : S, C (v a) * L a) = v b
    rw [map_sum, Finset.sum_eq_single b]
    · rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hLa b, mul_one]
    · intro a _ hab
      rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hLb a b hab.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Step 5: Compare finranks: S.card = finrank (S → ℝ) ≤ finrank (ℝ[X]/I) ≤ (d+1)^n!
  let gen : (Fin n → Fin (d + 1)) → MvPolynomial (Fin n) ℝ ⧸ I :=
    fun e => Ideal.Quotient.mk I (∏ i : Fin n, (X i) ^ (e i).val)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range gen) :=
    span_quotient_le_deg_bound P hdeg (ne_of_gt hε_pos)
  have hfin_Q : Module.Finite ℝ (MvPolynomial (Fin n) ℝ ⧸ I) := by
    rw [Module.finite_def]
    refine ⟨(Finset.univ.image gen), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact top_le_iff.mp hspan
  have hcard_S : S.card = Module.finrank ℝ (S → ℝ) := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hle1 : Module.finrank ℝ (S → ℝ) ≤ Module.finrank ℝ (MvPolynomial (Fin n) ℝ ⧸ I) :=
    LinearMap.finrank_le_finrank_of_surjective hev_surj
  have hle2 : Module.finrank ℝ (MvPolynomial (Fin n) ℝ ⧸ I) ≤ (d + 1) ^ n := by
    have htop : Submodule.span ℝ (Set.range gen) = ⊤ := top_le_iff.mp hspan
    have h1 : Module.finrank ℝ (MvPolynomial (Fin n) ℝ ⧸ I) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range gen)) := by
      rw [htop, finrank_top]
    rw [h1]
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range gen))
        ≤ Fintype.card (Fin n → Fin (d + 1)) := finrank_span_le_card (Set.range gen) |>.trans (by
          calc (Set.range gen).toFinset.card = (Finset.univ.image gen).card := by
                congr 1; ext x; simp
          _ ≤ (Finset.univ : Finset (Fin n → Fin (d + 1))).card := Finset.card_image_le
          _ = Fintype.card (Fin n → Fin (d + 1)) := rfl)
      _ = (d + 1) ^ n := by simp
  omega

end FODecide.RealExp
