/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpFieldDeriv
public import NotWrong.Tactics.Procedures.RealExpMultiAx

@[expose] public section

set_option maxHeartbeats 2400000

/-!
# Multivariable Hensel Lifting of Khovanskii Points from `ResField` to `V`

For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms`:
1. **`mvPoly_bounds_in_M`** and **`expPoly_taylor_bound_in_M`**: uniform value, Lipschitz, and
   quadratic Taylor bounds for `MvPolynomial.map (embRingHom hM hN ι) P` on `[-ι R, ι R]^n`
   in `N`, with all bounding constants lying in `M`.
2. **`res_khovanskii_lift_to_V`**: if `u : Fin k → convexHullSubring hM hN ι` and
   `Q : Fin k → MvPolynomial (Fin (k + k)) M` satisfy `Q_i(u, e^u) ∈ m_V` for all `i` and
   `det J_Q(u) ∉ m_V` (i.e., `res(u)` is a non-degenerate zero of `Q` in `ResField`), then there
   exists `u' : Fin k → convexHullSubring hM hN ι` with `u' j - u j ∈ m_V` for all `j`,
   `Q_i(u', e^{u'}) = 0` **exactly** in `N`, and `det J_Q(u') ≠ 0`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Matrix FODecide.Theories

section ResLift

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- Uniform value, Lipschitz, and quadratic Taylor bounds in `N` for `map ι P` on `[-ι R, ι R]^m`,
with all constants `B, L, C ∈ M`. -/
lemma mvPoly_bounds_in_M (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {m : ℕ} (P : letI := mwField hM; MvPolynomial (Fin m) M) (R : M)
    (hR : letI := mwField hM; letI := mwLinearOrder hM; 0 ≤ R) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    let PN := MvPolynomial.map (embRingHom hM hN ι) P
    ∃ B L C : M, 0 ≤ B ∧ 0 ≤ L ∧ 0 ≤ C ∧
      (∀ u : Fin m → N, (∀ j, |u j| ≤ ι R) → |aeval u PN| ≤ ι B) ∧
      (∀ u v : Fin m → N, (∀ j, |u j| ≤ ι R) → (∀ j, |v j| ≤ ι R) →
        |aeval v PN - aeval u PN| ≤ ι L * ∑ j : Fin m, |v j - u j|) ∧
      (∀ u v : Fin m → N, (∀ j, |u j| ≤ ι R) → (∀ j, |v j| ≤ ι R) →
        |aeval v PN - aeval u PN - ∑ j : Fin m, aeval u (pderiv j PN) * (v j - u j)| ≤
          ι C * (∑ j : Fin m, |v j - u j|) ^ 2) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  have hR_N : (0 : N) ≤ ι R := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hR
  induction P using MvPolynomial.induction_on with
  | C a =>
      refine ⟨|a|, 0, 0, abs_nonneg a, le_refl 0, le_refl 0, ?_, ?_, ?_⟩
      · intro u _
        simp only [MvPolynomial.map_C, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have habs : |embRingHom hM hN ι a| = ι |a| := by
          rcases le_total 0 a with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h)]; rfl
          · rw [abs_of_nonpos h, abs_of_nonpos (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι h),
              emb_neg hM hN ι]; rfl
        exact le_of_eq habs
      · intro u v _ _
        simp [emb_zero hM hN ι]
      · intro u v _ _
        simp [emb_zero hM hN ι]
  | add P₁ P₂ ih₁ ih₂ =>
      obtain ⟨B₁, L₁, C₁, hB₁, hL₁, hC₁, hv₁, hl₁, ht₁⟩ := ih₁
      obtain ⟨B₂, L₂, C₂, hB₂, hL₂, hC₂, hv₂, hl₂, ht₂⟩ := ih₂
      refine ⟨B₁ + B₂, L₁ + L₂, C₁ + C₂, add_nonneg hB₁ hB₂, add_nonneg hL₁ hL₂,
        add_nonneg hC₁ hC₂, ?_, ?_, ?_⟩
      · intro u hu
        simp only [map_add, emb_add hM hN ι]
        exact (abs_add_le _ _).trans (add_le_add (hv₁ u hu) (hv₂ u hu))
      · intro u v hu hv
        simp only [map_add, emb_add hM hN ι]
        have h1 : aeval v (MvPolynomial.map (embRingHom hM hN ι) P₁) +
            aeval v (MvPolynomial.map (embRingHom hM hN ι) P₂) -
            (aeval u (MvPolynomial.map (embRingHom hM hN ι) P₁) +
              aeval u (MvPolynomial.map (embRingHom hM hN ι) P₂)) =
            (aeval v (MvPolynomial.map (embRingHom hM hN ι) P₁) -
              aeval u (MvPolynomial.map (embRingHom hM hN ι) P₁)) +
            (aeval v (MvPolynomial.map (embRingHom hM hN ι) P₂) -
              aeval u (MvPolynomial.map (embRingHom hM hN ι) P₂)) := by ring
        rw [h1, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (hl₁ u v hu hv) (hl₂ u v hu hv))
      · intro u v hu hv
        simp only [map_add, emb_add hM hN ι, add_mul, Finset.sum_add_distrib]
        have h1 : aeval v (MvPolynomial.map (embRingHom hM hN ι) P₁) +
            aeval v (MvPolynomial.map (embRingHom hM hN ι) P₂) -
            (aeval u (MvPolynomial.map (embRingHom hM hN ι) P₁) +
              aeval u (MvPolynomial.map (embRingHom hM hN ι) P₂)) -
            (∑ x, aeval u (pderiv x (MvPolynomial.map (embRingHom hM hN ι) P₁)) * (v x - u x) +
              ∑ x, aeval u (pderiv x (MvPolynomial.map (embRingHom hM hN ι) P₂)) * (v x - u x)) =
            (aeval v (MvPolynomial.map (embRingHom hM hN ι) P₁) -
              aeval u (MvPolynomial.map (embRingHom hM hN ι) P₁) -
              ∑ x, aeval u (pderiv x (MvPolynomial.map (embRingHom hM hN ι) P₁)) * (v x - u x)) +
            (aeval v (MvPolynomial.map (embRingHom hM hN ι) P₂) -
              aeval u (MvPolynomial.map (embRingHom hM hN ι) P₂) -
              ∑ x, aeval u (pderiv x (MvPolynomial.map (embRingHom hM hN ι) P₂)) * (v x - u x)) := by ring
        rw [h1]
        exact (abs_add_le _ _).trans (add_le_add (ht₁ u v hu hv) (ht₂ u v hu hv))
  | mul_X P k ih =>
      obtain ⟨BP, LP, CP, hBP, hLP, hCP, hP_val, hP_lip, hP_tay⟩ := ih
      let PN := MvPolynomial.map (embRingHom hM hN ι) P
      refine ⟨BP * R, LP * R + BP, CP * R + LP, mul_nonneg hBP hR,
        add_nonneg (mul_nonneg hLP hR) hBP, add_nonneg (mul_nonneg hCP hR) hLP, ?_, ?_, ?_⟩
      · intro u hu
        simp only [map_mul, MvPolynomial.map_X, aeval_X, abs_mul, emb_mul hM hN ι]
        exact mul_le_mul (hP_val u hu) (hu k) (abs_nonneg _) (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hBP)
      · intro u v hu hv
        simp only [map_mul, MvPolynomial.map_X, aeval_X, emb_add hM hN ι, emb_mul hM hN ι]
        have h1 : aeval v PN * v k - aeval u PN * u k =
            (aeval v PN - aeval u PN) * v k + aeval u PN * (v k - u k) := by ring
        rw [h1]
        have hsum_ge : |v k - u k| ≤ ∑ j : Fin m, |v j - u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j - u j)) (Finset.mem_univ k)
        calc |(aeval v PN - aeval u PN) * v k + aeval u PN * (v k - u k)|
            ≤ |(aeval v PN - aeval u PN) * v k| + |aeval u PN * (v k - u k)| := abs_add_le _ _
          _ = |aeval v PN - aeval u PN| * |v k| + |aeval u PN| * |v k - u k| := by rw [abs_mul, abs_mul]
          _ ≤ (ι LP * ∑ j, |v j - u j|) * ι R + ι BP * (∑ j, |v j - u j|) := by
              have hLP_N : (0 : N) ≤ ι LP := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hLP
              have hBP_N : (0 : N) ≤ ι BP := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hBP
              exact add_le_add
                (mul_le_mul (hP_lip u v hu hv) (hv k) (abs_nonneg _)
                  (mul_nonneg hLP_N (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
                (mul_le_mul (hP_val u hu) hsum_ge (abs_nonneg _) hBP_N)
          _ = (ι LP * ι R + ι BP) * ∑ j, |v j - u j| := by ring
      · intro u v hu hv
        simp only [map_mul, MvPolynomial.map_X, aeval_X, emb_add hM hN ι, emb_mul hM hN ι]
        have hderiv : ∑ j : Fin m, aeval u (pderiv j (PN * X k)) * (v j - u j) =
            (∑ j : Fin m, aeval u (pderiv j PN) * (v j - u j)) * u k + aeval u PN * (v k - u k) := by
          have hpd : ∀ j : Fin m, aeval u (pderiv j (PN * X k)) * (v j - u j) =
              aeval u (pderiv j PN) * (v j - u j) * u k +
                (if j = k then aeval u PN * (v j - u j) else 0) := fun j => by
            simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X]
            by_cases hjk : j = k
            · subst hjk; simp only [Pi.single_eq_same, map_one, mul_one, ite_true]; ring
            · simp only [Pi.single_eq_of_ne (Ne.symm hjk), map_zero, mul_zero, zero_add, hjk, ite_false]; ring
          simp_rw [hpd, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have h1 : aeval v PN * v k - aeval u PN * u k -
              ∑ j : Fin m, aeval u (pderiv j (PN * X k)) * (v j - u j) =
            (aeval v PN - aeval u PN - ∑ j, aeval u (pderiv j PN) * (v j - u j)) * u k +
            (aeval v PN - aeval u PN) * (v k - u k) := by
          rw [hderiv]; ring
        rw [h1]
        have hsum_nn : 0 ≤ ∑ j : Fin m, |v j - u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsum_ge : |v k - u k| ≤ ∑ j : Fin m, |v j - u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j - u j)) (Finset.mem_univ k)
        have hCP_N : (0 : N) ≤ ι CP := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hCP
        have hLP_N : (0 : N) ≤ ι LP := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hLP
        calc _ ≤ |(aeval v PN - aeval u PN - ∑ j, aeval u (pderiv j PN) * (v j - u j)) * u k| +
                |(aeval v PN - aeval u PN) * (v k - u k)| := abs_add_le _ _
          _ = |aeval v PN - aeval u PN - ∑ j, aeval u (pderiv j PN) * (v j - u j)| * |u k| +
                |aeval v PN - aeval u PN| * |v k - u k| := by rw [abs_mul, abs_mul]
          _ ≤ (ι CP * (∑ j, |v j - u j|) ^ 2) * ι R +
                (ι LP * ∑ j, |v j - u j|) * (∑ j, |v j - u j|) :=
              add_le_add
                (mul_le_mul (hP_tay u v hu hv) (hu k) (abs_nonneg _) (mul_nonneg hCP_N (sq_nonneg _)))
                (mul_le_mul (hP_lip u v hu hv) hsum_ge (abs_nonneg _) (mul_nonneg hLP_N hsum_nn))
          _ = (ι CP * ι R + ι LP) * (∑ j, |v j - u j|) ^ 2 := by ring

/-- Uniform value, Lipschitz, and quadratic Taylor bounds in `N` for an exponential polynomial
`map ι P` on `[-ι R, ι R]^n`, with all constants `B, L, C ∈ M`. -/
lemma expPoly_taylor_bound_in_M (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {n : ℕ} (P : letI := mwField hM; MvPolynomial (Fin (n + n)) M) (R : M)
    (hR : letI := mwField hM; letI := mwLinearOrder hM; 0 ≤ R) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    let PN := MvPolynomial.map (embRingHom hM hN ι) P
    ∃ B L C : M, 0 ≤ B ∧ 0 ≤ L ∧ 0 ≤ C ∧
      (∀ x : Fin n → N, (∀ j, |x j| ≤ ι R) →
        |aeval (expLiftRing (mExp (M := N)) n x) PN| ≤ ι B) ∧
      (∀ x y : Fin n → N, (∀ j, |x j| ≤ ι R) → (∀ j, |y j| ≤ ι R) →
        (∀ j, |y j - x j| ≤ (2 : N)⁻¹) →
        |aeval (expLiftRing (mExp (M := N)) n y) PN -
          aeval (expLiftRing (mExp (M := N)) n x) PN| ≤ ι L * ∑ j : Fin n, |y j - x j|) ∧
      (∀ x y : Fin n → N, (∀ j, |x j| ≤ ι R) → (∀ j, |y j| ≤ ι R) →
        (∀ j, |y j - x j| ≤ (2 : N)⁻¹) →
        |aeval (expLiftRing (mExp (M := N)) n y) PN -
          aeval (expLiftRing (mExp (M := N)) n x) PN -
          ∑ j : Fin n, aeval (expLiftRing (mExp (M := N)) n x) (expPDerivRing n j PN) * (y j - x j)| ≤
          ι C * (∑ j : Fin n, |y j - x j|) ^ 2) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  let PN := MvPolynomial.map (embRingHom hM hN ι) P
  let E : M := mExp R
  have hE_pos : 0 < E := mw_exp_pos hM R
  let R' : M := max R E
  have hR'_nn : 0 ≤ R' := le_trans hR (le_max_left R E)
  obtain ⟨BP, LP, CP, hBP, hLP, hCP, hP_val, hP_lip, hP_tay⟩ := mvPoly_bounds_in_M hM hN ι P R' hR'_nn
  have hpd_bdd : ∃ D : M, 0 ≤ D ∧ ∀ (j : Fin n) (u : Fin (n + n) → N),
      (∀ k, |u k| ≤ ι R') → |aeval u (pderiv (Fin.natAdd n j) PN)| ≤ ι D := by
    have h1 : ∀ j : Fin n, ∃ Dj : M, 0 ≤ Dj ∧ ∀ u : Fin (n + n) → N,
        (∀ k, |u k| ≤ ι R') → |aeval u (pderiv (Fin.natAdd n j) PN)| ≤ ι Dj := fun j => by
      obtain ⟨Bj, _, _, hBj, _, _, hval, _, _⟩ :=
        mvPoly_bounds_in_M hM hN ι (pderiv (Fin.natAdd n j) P) R' hR'_nn
      refine ⟨Bj, hBj, fun u hu => ?_⟩
      rw [show pderiv (Fin.natAdd n j) PN = MvPolynomial.map (embRingHom hM hN ι) (pderiv (Fin.natAdd n j) P)
        from MvPolynomial.pderiv_map]
      exact hval u hu
    choose Dj hDj_nn hDj using h1
    refine ⟨∑ j : Fin n, Dj j, Finset.sum_nonneg fun j _ => hDj_nn j, fun j u hu => ?_⟩
    have hle : Dj j ≤ ∑ i : Fin n, Dj i :=
      Finset.single_le_sum (fun i _ => hDj_nn i) (Finset.mem_univ j)
    exact (hDj j u hu).trans (emb_le hM hN ι hle)
  obtain ⟨D, hD_nn, hD⟩ := hpd_bdd
  have hlift_bdd : ∀ (x : Fin n → N), (∀ j, |x j| ≤ ι R) →
      ∀ k : Fin (n + n), |expLiftRing (mExp (M := N)) n x k| ≤ ι R' := by
    intro x hx k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [expLiftRing, Fin.val_castAdd, j.2, ↓reduceDIte, Fin.eta]
      exact (hx j).trans (emb_le hM hN ι (le_max_left R E))
    · have hnot : ¬((Fin.natAdd n j).1 < n) := by simp
      have hidx : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin n) = j := by ext; simp
      simp only [expLiftRing, hnot, ↓reduceDIte, hidx]
      rw [abs_of_pos (mw_exp_pos hN (x j))]
      have hle : x j ≤ ι R := (abs_le.mp (hx j)).2
      calc mExp (x j) ≤ mExp (ι R) := mExp_mono hN hle
        _ = ι E := (emb_exp ι R).symm
        _ ≤ ι R' := emb_le hM hN ι (le_max_right R E)
  have hlift_diff : ∀ (x y : Fin n → N), (∀ j, |x j| ≤ ι R) → (∀ j, |y j - x j| ≤ (2 : N)⁻¹) →
      ∑ k : Fin (n + n), |expLiftRing (mExp (M := N)) n y k - expLiftRing (mExp (M := N)) n x k| ≤
        ι (1 + 2 * E) * ∑ j : Fin n, |y j - x j| := by
    intro x y hx hdx
    rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin n, |expLiftRing (mExp (M := N)) n y (Fin.castAdd n j) -
        expLiftRing (mExp (M := N)) n x (Fin.castAdd n j)| = ∑ j : Fin n, |y j - x j| :=
      Finset.sum_congr rfl fun j _ => by simp [expLiftRing]
    have h2 : ∑ j : Fin n, |expLiftRing (mExp (M := N)) n y (Fin.natAdd n j) -
        expLiftRing (mExp (M := N)) n x (Fin.natAdd n j)| ≤
        2 * ι E * ∑ j : Fin n, |y j - x j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hnot : ¬((Fin.natAdd n j).1 < n) := by simp
      have hidx : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin n) = j := by ext; simp
      simp only [expLiftRing, hnot, ↓reduceDIte, hidx]
      have hsub : mExp (y j) - mExp (x j) = mExp (x j) * (mExp (y j - x j) - 1) := by
        have hadd : mExp (x j) * mExp (y j - x j) = mExp (y j) := by
          change mMul (mExp (x j)) (mExp (y j - x j)) = mExp (y j)
          rw [← m_exp_add hN]; congr 1; change x j + (y j - x j) = y j; ring
        rw [mul_sub, mul_one, hadd]
      rw [hsub, abs_mul, abs_of_pos (mw_exp_pos hN (x j))]
      have hexp_le : mExp (x j) ≤ ι E := by
        calc mExp (x j) ≤ mExp (ι R) := mExp_mono hN (abs_le.mp (hx j)).2
          _ = ι E := (emb_exp ι R).symm
      have hdiff_le : |mExp (y j - x j) - 1| ≤ 2 * |y j - x j| :=
        abs_mExp_sub_one_le hN (hdx j)
      calc mExp (x j) * |mExp (y j - x j) - 1|
          ≤ ι E * (2 * |y j - x j|) :=
            mul_le_mul hexp_le hdiff_le (abs_nonneg _) (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt hE_pos))
        _ = 2 * ι E * |y j - x j| := by ring
    have hemb : ι (1 + 2 * E) = 1 + 2 * ι E := by
      change embRingHom hM hN ι (1 + 2 * E) = _; rw [map_add, map_one, map_mul, map_ofNat]; rfl
    rw [h1, hemb]; linarith
  refine ⟨BP, LP * (1 + 2 * E), CP * (1 + 2 * E) ^ 2 + 2 * D * E,
    hBP, mul_nonneg hLP (by linarith), add_nonneg (mul_nonneg hCP (sq_nonneg _)) (by nlinarith),
    ?_, ?_, ?_⟩
  · intro x hx; exact hP_val _ (hlift_bdd x hx)
  · intro x y hx hy hdx
    have hemb : ι (LP * (1 + 2 * E)) = ι LP * ι (1 + 2 * E) := emb_mul hM hN ι _ _
    rw [hemb, mul_assoc]
    exact (hP_lip _ _ (hlift_bdd x hx) (hlift_bdd y hy)).trans
      (mul_le_mul_of_nonneg_left (hlift_diff x y hx hdx)
        (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hLP))
  · intro x y hx hy hdx
    let ux := expLiftRing (mExp (M := N)) n x
    let uy := expLiftRing (mExp (M := N)) n y
    have hsplit : aeval uy PN - aeval ux PN -
          ∑ j : Fin n, aeval ux (expPDerivRing n j PN) * (y j - x j) =
        (aeval uy PN - aeval ux PN - ∑ k : Fin (n + n), aeval ux (pderiv k PN) * (uy k - ux k)) +
        ∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) *
          (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)) := by
      rw [Fin.sum_univ_add]
      have hcast : ∑ j : Fin n, aeval ux (pderiv (Fin.castAdd n j) PN) * (uy (Fin.castAdd n j) - ux (Fin.castAdd n j)) =
          ∑ j : Fin n, aeval ux (pderiv (Fin.castAdd n j) PN) * (y j - x j) :=
        Finset.sum_congr rfl fun j _ => by simp [ux, uy, expLiftRing]
      have hnat : ∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) * (uy (Fin.natAdd n j) - ux (Fin.natAdd n j)) =
          ∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) * (mExp (y j) - mExp (x j)) :=
        Finset.sum_congr rfl fun j _ => by
          have hnot : ¬((Fin.natAdd n j).1 < n) := by simp
          have hidx : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin n) = j := by ext; simp
          simp [ux, uy, expLiftRing, hnot, hidx]
      have hexp_d : ∑ j : Fin n, aeval ux (expPDerivRing n j PN) * (y j - x j) =
          (∑ j : Fin n, aeval ux (pderiv (Fin.castAdd n j) PN) * (y j - x j)) +
          ∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) * (mExp (x j) * (y j - x j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬((Fin.natAdd n j).1 < n) := by simp
        have hidx : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin n) = j := by ext; simp
        simp only [expPDerivRing, map_add, map_mul, aeval_X, ux, expLiftRing, hnot, ↓reduceDIte, hidx]
        ring
      rw [hcast, hnat, hexp_d]
      have hsum_sub : (∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) * (mExp (y j) - mExp (x j))) -
          (∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) * (mExp (x j) * (y j - x j))) =
          ∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) *
            (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hsplit]
    have ht1 : |aeval uy PN - aeval ux PN - ∑ k : Fin (n + n), aeval ux (pderiv k PN) * (uy k - ux k)| ≤
        ι (CP * (1 + 2 * E) ^ 2) * (∑ j : Fin n, |y j - x j|) ^ 2 := by
      have hCP_N : (0 : N) ≤ ι CP := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hCP
      have hemb : ι (CP * (1 + 2 * E) ^ 2) = ι CP * (ι (1 + 2 * E)) ^ 2 := by
        change embRingHom hM hN ι (CP * (1 + 2 * E) ^ 2) = _; rw [map_mul, map_pow]; rfl
      rw [hemb]
      calc _ ≤ ι CP * (∑ k : Fin (n + n), |uy k - ux k|) ^ 2 :=
            hP_tay ux uy (hlift_bdd x hx) (hlift_bdd y hy)
        _ ≤ ι CP * (ι (1 + 2 * E) * ∑ j : Fin n, |y j - x j|) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hCP_N
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (hlift_diff x y hx hdx) 2
        _ = ι CP * (ι (1 + 2 * E)) ^ 2 * (∑ j : Fin n, |y j - x j|) ^ 2 := by ring
    have ht2 : |∑ j : Fin n, aeval ux (pderiv (Fin.natAdd n j) PN) *
          (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j))| ≤
        ι (2 * D * E) * (∑ j : Fin n, |y j - x j|) ^ 2 := by
      have hD_N : (0 : N) ≤ ι D := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι hD_nn
      have hE_N : (0 : N) ≤ ι E := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (le_of_lt hE_pos)
      have hemb : ι (2 * D * E) = 2 * ι D * ι E := by
        change embRingHom hM hN ι (2 * D * E) = _; rw [map_mul, map_mul, map_ofNat]; rfl
      rw [hemb]
      calc _ ≤ ∑ j : Fin n, |aeval ux (pderiv (Fin.natAdd n j) PN) *
              (mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, ι D * (2 * ι E * |y j - x j| ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hexp_rem : |mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)| ≤
                2 * mExp (x j) * |y j - x j| ^ 2 := by
              have h := abs_mExp_sub_linear_le hN (x j) (hdx j)
              rw [add_sub_cancel, ← sq, ← sq_abs] at h
              exact h
            have hexp_le : mExp (x j) ≤ ι E := by
              calc mExp (x j) ≤ mExp (ι R) := mExp_mono hN (abs_le.mp (hx j)).2
                _ = ι E := (emb_exp ι R).symm
            refine mul_le_mul (hD j ux (hlift_bdd x hx)) ?_ (abs_nonneg _) hD_N
            calc |mExp (y j) - mExp (x j) - mExp (x j) * (y j - x j)|
                ≤ 2 * mExp (x j) * |y j - x j| ^ 2 := hexp_rem
              _ ≤ 2 * ι E * |y j - x j| ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (sq_nonneg _)
        _ = 2 * ι D * ι E * ∑ j : Fin n, |y j - x j| ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * ι D * ι E * (∑ j : Fin n, |y j - x j|) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq : ∀ (s : Finset (Fin n)), ∑ j ∈ s, |y j - x j| ^ 2 ≤ (∑ j ∈ s, |y j - x j|) ^ 2 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
                  have hnn : 0 ≤ 2 * |y a - x a| * ∑ j ∈ s, |y j - x j| :=
                    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
                      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  linarith
            exact hsq Finset.univ
    have hemb_add : ι (CP * (1 + 2 * E) ^ 2 + 2 * D * E) = ι (CP * (1 + 2 * E) ^ 2) + ι (2 * D * E) :=
      emb_add hM hN ι _ _
    rw [hemb_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- **Multivariable Hensel Lifting of Khovanskii Points from `ResField` to `V`**:
If `u : Fin k → convexHullSubring hM hN ι` and `Q : Fin k → MvPolynomial (Fin (k + k)) M` satisfy
`Q_i(u, e^u) ∈ m_V` for all `i` and `det J_Q(u) ∉ m_V` (i.e. `|det J_Q(u)| ≥ ι c₀ > 0`),
then there exists `u' : Fin k → convexHullSubring hM hN ι` with `u' j - u j ∈ m_V` for all `j`,
`Q_i(u', e^{u'}) = 0` **exactly** in `N`, and `det J_Q(u') ≠ 0`. -/
theorem res_khovanskii_lift_to_V (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {k : ℕ}
    (u : Fin k → convexHullSubring hM hN ι)
    (Q : letI := mwField hM; Fin k → MvPolynomial (Fin (k + k)) M) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    let QN : Fin k → MvPolynomial (Fin (k + k)) N := fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)
    (∀ i : Fin k, ∀ m : M, 0 < m → |aeval (expLiftRing (mExp (M := N)) k (fun j => (u j).1)) (QN i)| < ι m) →
    (∃ c₀ : M, 0 < c₀ ∧ ι c₀ ≤ |(expSysJacRing (mExp (M := N)) k QN (fun j => (u j).1)).det|) →
    ∃ u' : Fin k → convexHullSubring hM hN ι,
      (∀ j : Fin k, ∀ m : M, 0 < m → |(u' j).1 - (u j).1| < ι m) ∧
      (∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) k (fun j => (u' j).1)) (QN i) = 0) ∧
      (expSysJacRing (mExp (M := N)) k QN (fun j => (u' j).1)).det ≠ 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  intro QN hQ_inf ⟨c₀, hc₀_pos, hc₀_le⟩
  let uN : Fin k → N := fun j => (u j).1
  let J₀ : Matrix (Fin k) (Fin k) N := expSysJacRing (mExp (M := N)) k QN uN
  have hc₀_pos_N : (0 : N) < ι c₀ := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc₀_pos
  have hJ₀_det_ne : J₀.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hc₀_le; linarith
  -- If `Q(u, e^u) = 0` already, take `u' = u`!
  by_cases hQ0 : ∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) k uN) (QN i) = 0
  · refine ⟨u, fun j m hm => by
      rw [sub_self, abs_zero, ← emb_zero hM hN ι]; exact emb_lt hM hN ι hm, hQ0, hJ₀_det_ne⟩
  -- Otherwise `qmax := ∑ i, |QN i (u)| > 0` and `qmax ∈ m_V`!
  push Not at hQ0
  obtain ⟨i₀, hi₀_ne⟩ := hQ0
  have hk_pos : 0 < k := Fin.pos i₀
  haveI : Nonempty (Fin k) := ⟨i₀⟩
  let qmax : N := ∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k uN) (QN i)|
  have hqmax_pos : 0 < qmax :=
    lt_of_lt_of_le (abs_pos.mpr hi₀_ne)
      (Finset.single_le_sum (f := fun i : Fin k => |aeval (expLiftRing (mExp (M := N)) k uN) (QN i)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i₀))
  have hqmax_inf : ∀ m : M, 0 < m → qmax < ι m := by
    intro m hm
    have hkM_pos : (0 : M) < (k : M) := Nat.cast_pos.mpr hk_pos
    have hdiv_pos : 0 < m / (k : M) := div_pos hm hkM_pos
    calc qmax < ∑ _i : Fin k, ι (m / (k : M)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hQ_inf i (m / (k : M)) hdiv_pos
      _ = (k : N) * ι (m / (k : M)) := by simp
      _ = ι ((k : M) * (m / (k : M))) := by
          change (k : N) * embRingHom hM hN ι (m / (k : M)) = embRingHom hM hN ι _
          rw [map_mul, map_natCast]
      _ = ι m := by rw [mul_div_cancel₀ _ (ne_of_gt hkM_pos)]
  -- Uniform bound `R_M ∈ M_{>0}` on `u`:
  have hR_ex : ∃ R_M : M, 0 ≤ R_M ∧ ∀ j : Fin k, |uN j| ≤ ι R_M := by
    choose Rj hRj using fun j : Fin k => (u j).2
    have hRj_nn : ∀ j : Fin k, 0 ≤ Rj j := fun j => by
      by_contra hlt; push Not at hlt
      have : ι (Rj j) < 0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlt
      linarith [abs_nonneg (uN j), hRj j]
    refine ⟨∑ j : Fin k, Rj j, Finset.sum_nonneg fun j _ => hRj_nn j, fun j => ?_⟩
    exact (hRj j).trans (emb_le hM hN ι (Finset.single_le_sum (fun l _ => hRj_nn l) (Finset.mem_univ j)))
  obtain ⟨R_M, hR_M_nn, hR_M⟩ := hR_ex
  let R_box : M := R_M + 1
  have hR_box_nn : 0 ≤ R_box := by linarith
  -- Uniform Taylor bounds in `M` for `Q i` on `[-ι R_box, ι R_box]^k`:
  choose Bi Li Ci hBi hLi hCi hQ_val hQ_lip hQ_tay using
    fun i : Fin k => expPoly_taylor_bound_in_M hM hN ι (Q i) R_box hR_box_nn
  let C_M : M := (∑ i : Fin k, Ci i) + 1
  have hC_M_pos : 0 < C_M := by
    have : 0 ≤ ∑ i : Fin k, Ci i := Finset.sum_nonneg fun i _ => hCi i
    linarith
  -- Uniform bound `B_inv ∈ M_{>0}` on entries of `J₀⁻¹`: `∀ i j, |J₀⁻¹ i j| ≤ ι B_inv`!
  have hJinv_bdd : ∃ B_inv : M, 0 < B_inv ∧ ∀ i j : Fin k, |J₀⁻¹ i j| ≤ ι B_inv := by
    -- Every entry of `J₀` lies in `V` (since `uN j ∈ V` and `expPDerivRing` is a polynomial over `M`),
    -- so every entry of `J₀.adjugate` lies in `V`, and `|J₀.det| ≥ ι c₀` gives `J₀⁻¹ i j ∈ V`!
    have hJ0_V : ∀ i j : Fin k, J₀ i j ∈ convexHullSubring hM hN ι := fun i j => by
      dsimp only [J₀, expSysJacRing, Matrix.of_apply]
      have hmap : expPDerivRing k j (QN i) = MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing k j (Q i)) := by
        simp only [QN, expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
      rw [hmap]
      obtain ⟨B_ij, _, _, _, _, _, hval, _, _⟩ :=
        expPoly_taylor_bound_in_M hM hN ι (expPDerivRing k j (Q i)) R_box hR_box_nn
      refine ⟨B_ij, hval uN fun l => (hR_M l).trans (emb_le hM hN ι (by dsimp [R_box]; linarith))⟩
    have hadj_V : ∀ i j : Fin k, J₀.adjugate i j ∈ convexHullSubring hM hN ι := by
      -- Every entry of `J₀.adjugate` is a polynomial in entries of `J₀`, hence in `V`!
      let V := convexHullSubring hM hN ι
      let J_V : Matrix (Fin k) (Fin k) V := Matrix.of fun i j => ⟨J₀ i j, hJ0_V i j⟩
      have hmap : J_V.map V.subtype = J₀ := by ext i j; rfl
      intro i j
      have hadj_map : J₀.adjugate = (J_V.adjugate).map V.subtype := by
        rw [← hmap]; exact (RingHom.map_adjugate V.subtype J_V).symm
      rw [hadj_map]; exact (J_V.adjugate i j).2
    choose Aij hAij using fun p : Fin k × Fin k => hadj_V p.1 p.2
    have hAij_nn : ∀ p : Fin k × Fin k, 0 ≤ Aij p := fun p => by
      by_contra hlt; push Not at hlt
      have : ι (Aij p) < 0 := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hlt
      linarith [abs_nonneg (J₀.adjugate p.1 p.2), hAij p]
    let Amax : M := (∑ p : Fin k × Fin k, Aij p) + 1
    have hAmax_pos : 0 < Amax := by
      have : 0 ≤ ∑ p : Fin k × Fin k, Aij p := Finset.sum_nonneg fun p _ => hAij_nn p
      linarith
    refine ⟨Amax / c₀, div_pos hAmax_pos hc₀_pos, fun i j => ?_⟩
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
    have hadj_le : |J₀.adjugate i j| ≤ ι Amax := by
      have h1 : Aij (i, j) ≤ Amax := by
        have := Finset.single_le_sum (fun p _ => hAij_nn p) (Finset.mem_univ (i, j))
        dsimp only [Amax]; linarith
      exact (hAij (i, j)).trans (emb_le hM hN ι h1)
    have hinv_le : |J₀.det|⁻¹ ≤ (ι c₀)⁻¹ := inv_anti₀ hc₀_pos_N hc₀_le
    have hemb : ι (Amax / c₀) = ι Amax / ι c₀ := by
      change embRingHom hM hN ι (Amax / c₀) = _; rw [map_div₀]; rfl
    rw [hemb, div_eq_inv_mul]
    exact mul_le_mul hinv_le hadj_le (abs_nonneg _) (inv_nonneg.mpr (le_of_lt hc₀_pos_N))
  obtain ⟨B_inv, hB_inv_pos, hB_inv⟩ := hJinv_bdd
  -- Also uniform Lipschitz bound in `M` for `det J_Q(x)` near `u`:
  -- Since `|u' j - u j| ≤ r ∈ m_V`, `J_Q(u') i j - J_Q(u) i j ∈ m_V`, so `det J_Q(u') - det J_Q(u) ∈ m_V`!
  -- Choose box radius `r := 4 * ((k : N) + 1) ^ 2 * ι B_inv * qmax ∈ m_V`!
  let r : N := 4 * ((k : N) + 1) ^ 2 * ι B_inv * qmax
  have hB_inv_pos_N : (0 : N) < ι B_inv := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hB_inv_pos
  have hr_pos : 0 < r := by positivity
  have hr_inf : ∀ m : M, 0 < m → r < ι m := by
    intro m hm
    let K_M : M := 4 * ((k : M) + 1) ^ 2 * B_inv
    have hK_pos : 0 < K_M := by positivity
    have hq_lt := hqmax_inf (m / K_M) (div_pos hm hK_pos)
    have hK_emb : ι K_M = 4 * ((k : N) + 1) ^ 2 * ι B_inv := by
      change embRingHom hM hN ι _ = _
      simp only [K_M, map_mul, map_pow, map_add, map_natCast, map_one, map_ofNat]; rfl
    have hK_pos_N : (0 : N) < ι K_M := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hK_pos
    have hmul := mul_lt_mul_of_pos_left hq_lt hK_pos_N
    have hrhs : ι K_M * ι (m / K_M) = ι m := by
      rw [← emb_mul hM hN ι, mul_div_cancel₀ _ (ne_of_gt hK_pos)]
    rw [hrhs, hK_emb] at hmul
    exact hmul
  have hr_le_half : r ≤ (2 : N)⁻¹ := by
    have hlt := hr_inf (2 : M)⁻¹ (by positivity)
    have h2 : ι (2 : M)⁻¹ = (2 : N)⁻¹ := by
      change embRingHom hM hN ι (2 : M)⁻¹ = _; rw [map_inv₀, map_ofNat]
    linarith
  -- Minimize `f(x) := ∑ i, (QN i (x))^2` on `[uN - r, uN + r]` via `mw_min_sum_sq_on_box`!
  let lo : Fin k → N := fun j => uN j - r
  let hi : Fin k → N := fun j => uN j + r
  have hlohi : ∀ j : Fin k, lo j ≤ hi j := fun j => by dsimp [lo, hi]; linarith
  obtain ⟨u'N, hu'_mem, hu'_min⟩ := mw_min_sum_sq_on_box hN QN lo hi hlohi
  have hu'_dist : ∀ j : Fin k, |u'N j - uN j| ≤ r := fun j => by
    have ⟨h1, h2⟩ := hu'_mem j
    exact abs_le.mpr ⟨by dsimp [lo] at h1; linarith, by dsimp [hi] at h2; linarith⟩
  have hu'_inf : ∀ j : Fin k, ∀ m : M, 0 < m → |u'N j - uN j| < ι m := fun j m hm =>
    lt_of_le_of_lt (hu'_dist j) (hr_inf m hm)
  have hu'_V : ∀ j : Fin k, u'N j ∈ convexHullSubring hM hN ι := fun j => by
    refine ⟨R_box, ?_⟩
    have htri : |u'N j| ≤ |u'N j - uN j| + |uN j| := by
      have := abs_add_le (u'N j - uN j) (uN j); rwa [sub_add_cancel] at this
    have hle1 : |u'N j - uN j| ≤ 1 := le_trans (hu'_dist j) (le_trans hr_le_half (by norm_num))
    have hemb : ι R_box = ι R_M + 1 := by
      change embRingHom hM hN ι (R_M + 1) = _; rw [map_add, map_one]; rfl
    linarith [hR_M j]
  -- Show `u'N` is strictly in the INTERIOR of `[lo, hi]`: `∀ j, |u'N j - uN j| < r`!
  have hu'_interior : ∀ j : Fin k, |u'N j - uN j| < r := by
    intro j₀
    by_contra hnot
    have heq_r : |u'N j₀ - uN j₀| = r := le_antisymm (hu'_dist j₀) (not_lt.mp hnot)
    -- Lower bound `∑ i, |J₀ *ᵥ (u'N - uN) i|` using `u'N - uN = J₀⁻¹ *ᵥ (J₀ *ᵥ (u'N - uN))`:
    let dx : Fin k → N := fun j => u'N j - uN j
    let Jdx : Fin k → N := J₀ *ᵥ dx
    have hinv_dx : J₀⁻¹ *ᵥ Jdx = dx := by
      dsimp only [Jdx]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J₀ (isUnit_iff_ne_zero.mpr hJ₀_det_ne),
        Matrix.one_mulVec]
    have hr_le_Jdx : r ≤ ι B_inv * ∑ i : Fin k, |Jdx i| := by
      have h1 : r = |∑ i : Fin k, J₀⁻¹ j₀ i * Jdx i| := by
        rw [← heq_r]; congr 1
        have := congr_fun hinv_dx j₀
        simpa [Matrix.mulVec, dotProduct] using this.symm
      rw [h1, Finset.mul_sum]
      calc |∑ i : Fin k, J₀⁻¹ j₀ i * Jdx i|
          ≤ ∑ i : Fin k, |J₀⁻¹ j₀ i * Jdx i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin k, |J₀⁻¹ j₀ i| * |Jdx i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin k, ι B_inv * |Jdx i| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hB_inv j₀ i) (abs_nonneg _)
    -- Compare `∑ i, |QN i (u'N)|` with `∑ i, |Jdx i|` via `hQ_tay`:
    have huN_box : ∀ j, |uN j| ≤ ι R_box := fun j =>
      (hR_M j).trans (emb_le hM hN ι (by dsimp [R_box]; linarith))
    have hu'N_box : ∀ j, |u'N j| ≤ ι R_box := fun j => by
      have htri : |u'N j| ≤ |u'N j - uN j| + |uN j| := by
        have := abs_add_le (u'N j - uN j) (uN j); rwa [sub_add_cancel] at this
      have hle1 : |u'N j - uN j| ≤ 1 := le_trans (hu'_dist j) (le_trans hr_le_half (by norm_num))
      have hemb : ι R_box = ι R_M + 1 := by
        change embRingHom hM hN ι (R_M + 1) = _; rw [map_add, map_one]; rfl
      linarith [hR_M j]
    have hsum_dx_le : ∑ j : Fin k, |dx j| ≤ (k : N) * r := by
      calc ∑ j : Fin k, |dx j| ≤ ∑ _j : Fin k, r := Finset.sum_le_sum fun j _ => hu'_dist j
        _ = (k : N) * r := by simp
    have htay_sum : ∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) -
          aeval (expLiftRing (mExp (M := N)) k uN) (QN i) - Jdx i| ≤
        ι C_M * ((k : N) * r) ^ 2 := by
      have h1 : ∀ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) -
            aeval (expLiftRing (mExp (M := N)) k uN) (QN i) - Jdx i| ≤
          ι (Ci i) * ((k : N) * r) ^ 2 := fun i => by
        have ht := hQ_tay i uN u'N huN_box hu'N_box (fun j => le_trans (hu'_dist j) hr_le_half)
        have hJdx_eq : Jdx i = ∑ j : Fin k, aeval (expLiftRing (mExp (M := N)) k uN)
            (expPDerivRing k j (QN i)) * (u'N j - uN j) := rfl
        rw [hJdx_eq]
        exact ht.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_dx_le 2)
          (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (hCi i)))
      calc _ ≤ ∑ i : Fin k, ι (Ci i) * ((k : N) * r) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
        _ = (∑ i : Fin k, ι (Ci i)) * ((k : N) * r) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ ι C_M * ((k : N) * r) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hsum_emb : ∑ i : Fin k, ι (Ci i) = ι (∑ i : Fin k, Ci i) := by
              change ∑ i : Fin k, embRingHom hM hN ι (Ci i) = embRingHom hM hN ι _
              rw [map_sum]
            rw [hsum_emb]; exact emb_le hM hN ι (by dsimp [C_M]; linarith)
    -- Since `r ∈ m_V`, `ι C_M * (k * r)^2 ≤ r / (4 * ι B_inv)`!
    have hquad_small : ι C_M * ((k : N) * r) ^ 2 ≤ r / (4 * ι B_inv) := by
      let bound_M : M := (4 * B_inv * C_M * ((k : M) ^ 2 + 1))⁻¹
      have hbm_pos : 0 < bound_M := by positivity
      have hr_lt := hr_inf bound_M hbm_pos
      have hemb_bm : ι bound_M = (4 * ι B_inv * ι C_M * ((k : N) ^ 2 + 1))⁻¹ := by
        change embRingHom hM hN ι _ = _
        simp only [bound_M, map_inv₀, map_mul, map_add, map_pow, map_natCast, map_one, map_ofNat]; rfl
      rw [hemb_bm] at hr_lt
      have hden_pos : 0 < 4 * ι B_inv * ι C_M * ((k : N) ^ 2 + 1) := by
        have hCM_N : (0 : N) < ι C_M := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hC_M_pos
        positivity
      have hr_prod : 4 * ι B_inv * ι C_M * ((k : N) ^ 2 + 1) * r < 1 := by
        have := mul_lt_mul_of_pos_left hr_lt hden_pos
        rwa [mul_inv_cancel₀ (ne_of_gt hden_pos)] at this
      rw [le_div_iff₀ (by positivity : (0 : N) < 4 * ι B_inv)]
      have hCM_N : (0 : N) < ι C_M := by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hC_M_pos
      have h1 : ι C_M * ((k : N) * r) ^ 2 * (4 * ι B_inv) =
          (4 * ι B_inv * ι C_M * (k : N) ^ 2 * r) * r := by ring
      rw [h1]
      have h2 : 4 * ι B_inv * ι C_M * (k : N) ^ 2 * r ≤ 1 := by
        have hpos_f : 0 < 4 * ι B_inv * ι C_M := by positivity
        have hle1 : 4 * ι B_inv * ι C_M * (k : N) ^ 2 * r ≤
            4 * ι B_inv * ι C_M * ((k : N) ^ 2 + 1) * r := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpos_f)) (le_of_lt hr_pos)
        exact le_trans hle1 (le_of_lt hr_prod)
      exact (mul_le_mul_of_nonneg_right h2 (le_of_lt hr_pos)).trans (by rw [one_mul])
    -- Triangle inequality: `∑ i, |QN i (u'N)| ≥ ∑ i, |Jdx i| - qmax - ι C_M * (k * r)^2 ≥ 2 * (k + 1) * qmax`!
    have hsum_Qu'_ge : 2 * ((k : N) + 1) * qmax ≤
        ∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)| := by
      have htri : ∑ i : Fin k, |Jdx i| ≤
          (∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)|) + qmax +
            ι C_M * ((k : N) * r) ^ 2 := by
        have hstep : ∑ i : Fin k, |Jdx i| ≤
            (∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)|) + qmax +
            ∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) -
              aeval (expLiftRing (mExp (M := N)) k uN) (QN i) - Jdx i| := by
          dsimp only [qmax]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          set a := aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)
          set b := aeval (expLiftRing (mExp (M := N)) k uN) (QN i)
          have h1 : |Jdx i| = |(a - b) - (a - b - Jdx i)| := by congr 1; ring
          rw [h1]
          calc |(a - b) - (a - b - Jdx i)|
              ≤ |a - b| + |a - b - Jdx i| := abs_sub _ _
            _ ≤ |a| + |b| + |a - b - Jdx i| := by linarith [abs_sub a b]
        linarith [hstep, htay_sum]
      have hJdx_ge : r / ι B_inv ≤ ∑ i : Fin k, |Jdx i| := by
        rw [div_le_iff₀ hB_inv_pos_N, mul_comm]; exact hr_le_Jdx
      have hr_div : r / ι B_inv = 4 * ((k : N) + 1) ^ 2 * qmax := by
        dsimp only [r]; field_simp [ne_of_gt hB_inv_pos_N]
      have hr_div4 : r / (4 * ι B_inv) = ((k : N) + 1) ^ 2 * qmax := by
        dsimp only [r]; field_simp [ne_of_gt hB_inv_pos_N]
      rw [hr_div] at hJdx_ge
      rw [hr_div4] at hquad_small
      have hk_ge1 : (1 : N) ≤ (k : N) := by exact_mod_cast hk_pos
      have hcoef : 2 * ((k : N) + 1) + 1 + ((k : N) + 1) ^ 2 ≤ 4 * ((k : N) + 1) ^ 2 := by
        have : 0 ≤ ((k : N) + 1) * (3 * (k : N) + 1) - 1 := by nlinarith
        linarith
      have hmul_c : (2 * ((k : N) + 1) + 1 + ((k : N) + 1) ^ 2) * qmax ≤
          (4 * ((k : N) + 1) ^ 2) * qmax :=
        mul_le_mul_of_nonneg_right hcoef (le_of_lt hqmax_pos)
      linarith
    -- Now compare `f(u'N)` with `f(uN)` via Cauchy–Schwarz:
    -- `k * f(u'N) ≥ (∑ |QN i (u'N)|)^2 ≥ 4 * (k + 1)^2 * qmax^2 > k * qmax^2 ≥ k * f(uN)`!
    have hcs : (∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)|) ^ 2 ≤
        (k : N) * ∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)) ^ 2 := by
      let a : Fin k → N := fun i => |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)|
      have hnn : (0 : N) ≤ ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 =
          2 * (k : N) * (∑ i : Fin k, (a i) ^ 2) - 2 * (∑ i : Fin k, a i) ^ 2 := by
        have h1 : ∀ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 =
            (k : N) * (a i) ^ 2 - 2 * a i * (∑ j : Fin k, a j) + ∑ j : Fin k, (a j) ^ 2 := fun i => by
          have hsub : ∀ j : Fin k, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 := fun j => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]; ring
      have hsq_eq : ∑ i : Fin k, (a i) ^ 2 =
          ∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => sq_abs _
      rw [hsq_eq] at hexp
      linarith
    have hfu_le : ∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k uN) (QN i)) ^ 2 ≤ qmax ^ 2 := by
      have hsq : ∀ (s : Finset (Fin k)),
          ∑ i ∈ s, |aeval (expLiftRing (mExp (M := N)) k uN) (QN i)| ^ 2 ≤
          (∑ i ∈ s, |aeval (expLiftRing (mExp (M := N)) k uN) (QN i)|) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
            have hnn : 0 ≤ 2 * |aeval (expLiftRing (mExp (M := N)) k uN) (QN a)| *
                ∑ i ∈ s, |aeval (expLiftRing (mExp (M := N)) k uN) (QN i)| :=
              mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
                (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            linarith
      simpa only [sq_abs] using hsq Finset.univ
    have hu_in_B : uN ∈ { x : Fin k → N | ∀ j, lo j ≤ x j ∧ x j ≤ hi j } := fun j => by
      dsimp [lo, hi]; exact ⟨by linarith, by linarith⟩
    have hmin_le := hu'_min uN hu_in_B
    have hk_pos_N : (0 : N) < (k : N) := Nat.cast_pos.mpr hk_pos
    have hsq_ge : (2 * ((k : N) + 1) * qmax) ^ 2 ≤
        (∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_Qu'_ge 2
    have hlt_k : (k : N) < 4 * ((k : N) + 1) ^ 2 := by
      have hsub : 4 * ((k : N) + 1) ^ 2 - (k : N) = 4 * (k : N) ^ 2 + 7 * (k : N) + 4 := by ring
      have hpos : (0 : N) < 4 * (k : N) ^ 2 + 7 * (k : N) + 4 := by positivity
      linarith
    have hstrict : (k : N) * qmax ^ 2 < (2 * ((k : N) + 1) * qmax) ^ 2 := by
      rw [show (2 * ((k : N) + 1) * qmax) ^ 2 = (4 * ((k : N) + 1) ^ 2) * qmax ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hlt_k (sq_pos_of_pos hqmax_pos)
    have hchain : (k : N) * qmax ^ 2 < (k : N) * qmax ^ 2 :=
      calc (k : N) * qmax ^ 2 < (2 * ((k : N) + 1) * qmax) ^ 2 := hstrict
        _ ≤ (∑ i : Fin k, |aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)|) ^ 2 := hsq_ge
        _ ≤ (k : N) * ∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)) ^ 2 := hcs
        _ ≤ (k : N) * ∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k uN) (QN i)) ^ 2 :=
            mul_le_mul_of_nonneg_left hmin_le (le_of_lt hk_pos_N)
        _ ≤ (k : N) * qmax ^ 2 := mul_le_mul_of_nonneg_left hfu_le (le_of_lt hk_pos_N)
    exact lt_irrefl _ hchain
  -- Next: `det J_Q(u'N) ≠ 0` because `u'N - uN ∈ m_V^k` implies `J_Q(u'N) - J_Q(uN) ∈ m_V^{k×k}`!
  have hJ'_det_ne : (expSysJacRing (mExp (M := N)) k QN u'N).det ≠ 0 := by
    let V := convexHullSubring hM hN ι
    let mId := infinitesimalIdeal hM hN ι
    let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk mId
    have hu_V_mem : ∀ j : Fin k, uN j ∈ V := fun j => (u j).2
    have hJ_V : ∀ (x : Fin k → N), (∀ j, |x j| ≤ ι R_box) → ∀ i j : Fin k,
        expSysJacRing (mExp (M := N)) k QN x i j ∈ V := fun x hx i j => by
      dsimp only [expSysJacRing, Matrix.of_apply]
      have hmap : expPDerivRing k j (QN i) = MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing k j (Q i)) := by
        simp only [QN, expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
      rw [hmap]
      obtain ⟨Bij, _, _, _, _, _, hval, _, _⟩ :=
        expPoly_taylor_bound_in_M hM hN ι (expPDerivRing k j (Q i)) R_box hR_box_nn
      exact ⟨Bij, hval x hx⟩
    have huN_box : ∀ j, |uN j| ≤ ι R_box := fun j =>
      (hR_M j).trans (emb_le hM hN ι (by dsimp [R_box]; linarith))
    have hu'N_box : ∀ j, |u'N j| ≤ ι R_box := fun j => by
      have htri : |u'N j| ≤ |u'N j - uN j| + |uN j| := by
        have := abs_add_le (u'N j - uN j) (uN j); rwa [sub_add_cancel] at this
      have hle1 : |u'N j - uN j| ≤ 1 := le_trans (hu'_dist j) (le_trans hr_le_half (by norm_num))
      have hemb : ι R_box = ι R_M + 1 := by
        change embRingHom hM hN ι (R_M + 1) = _; rw [map_add, map_one]; rfl
      linarith [hR_M j]
    let J0_V : Matrix (Fin k) (Fin k) V := Matrix.of fun i j => ⟨J₀ i j, hJ_V uN huN_box i j⟩
    let J'_V : Matrix (Fin k) (Fin k) V :=
      Matrix.of fun i j => ⟨expSysJacRing (mExp (M := N)) k QN u'N i j, hJ_V u'N hu'N_box i j⟩
    have hJ_res_eq : J'_V.map mkV = J0_V.map mkV := by
      ext i j
      simp only [Matrix.map_apply, J'_V, J0_V, Matrix.of_apply]
      apply Ideal.Quotient.eq.mpr
      intro m hm
      change |expSysJacRing (mExp (M := N)) k QN u'N i j - J₀ i j| < ι m
      dsimp only [J₀, expSysJacRing, Matrix.of_apply]
      have hmap : expPDerivRing k j (QN i) = MvPolynomial.map (embRingHom hM hN ι) (expPDerivRing k j (Q i)) := by
        simp only [QN, expPDerivRing, map_add, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]
      rw [hmap]
      obtain ⟨_, Lij, _, _, hLij_nn, _, _, hlip, _⟩ :=
        expPoly_taylor_bound_in_M hM hN ι (expPDerivRing k j (Q i)) R_box hR_box_nn
      have h1 := hlip uN u'N huN_box hu'N_box (fun l => le_trans (hu'_dist l) hr_le_half)
      have hL_pos : (0 : M) < (Lij + 1) * (k : M) := by
        have hkM : (0 : M) < (k : M) := Nat.cast_pos.mpr hk_pos
        positivity
      have hr_lt := hr_inf (m / ((Lij + 1) * (k : M))) (div_pos hm hL_pos)
      have hsum_le : ∑ l : Fin k, |u'N l - uN l| ≤ (k : N) * r := by
        calc _ ≤ ∑ _l : Fin k, r := Finset.sum_le_sum fun l _ => hu'_dist l
          _ = (k : N) * r := by simp
      have hL_le : ι Lij ≤ ι (Lij + 1) := emb_le hM hN ι (by linarith)
      have hL_emb : ι ((Lij + 1) * (k : M)) = ι (Lij + 1) * (k : N) := by
        change embRingHom hM hN ι _ = _; rw [map_mul, map_natCast]; rfl
      have hprod : ι (Lij + 1) * ((k : N) * r) < ι m := by
        have hpos_N : (0 : N) < ι ((Lij + 1) * (k : M)) := by
          rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hL_pos
        have hmul := mul_lt_mul_of_pos_left hr_lt hpos_N
        rw [← emb_mul hM hN ι, mul_div_cancel₀ _ (ne_of_gt hL_pos)] at hmul
        rw [hL_emb, mul_assoc] at hmul
        exact hmul
      calc _ ≤ ι Lij * ∑ l : Fin k, |u'N l - uN l| := h1
        _ ≤ ι (Lij + 1) * ((k : N) * r) :=
            mul_le_mul hL_le hsum_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (by linarith))
        _ < ι m := hprod
    intro hdet0
    have hmk_det' : mkV J'_V.det = 0 := by
      have hsub : V.subtype J'_V.det = (expSysJacRing (mExp (M := N)) k QN u'N).det := by
        rw [RingHom.map_det]; rfl
      have hJ'_zero : J'_V.det = 0 := Subtype.ext (hsub.trans hdet0)
      rw [hJ'_zero, map_zero]
    have hmk_det0 : mkV J0_V.det = 0 := by
      have h1 : mkV J'_V.det = (J'_V.map mkV).det := RingHom.map_det mkV J'_V
      have h2 : mkV J0_V.det = (J0_V.map mkV).det := RingHom.map_det mkV J0_V
      rw [h2, ← hJ_res_eq, ← h1, hmk_det']
    have hmem_m : J0_V.det ∈ mId := Ideal.Quotient.eq_zero_iff_mem.mp hmk_det0
    have hlt := hmem_m c₀ hc₀_pos
    have hval_det0 : J0_V.det.1 = J₀.det := by
      change V.subtype J0_V.det = J₀.det; rw [RingHom.map_det]; rfl
    rw [hval_det0] at hlt
    linarith
  -- Finally, since `u'N` is an interior minimum of `f(x) = ∑ i, (QN i (x))^2`,
  -- all partial derivatives of `f` vanish at `u'N`: `2 * J_Q(u'N)ᵀ *ᵥ QN(u'N) = 0`!
  have hgrad0 : ∀ j : Fin k,
      ∑ i : Fin k, aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) *
        expSysJacRing (mExp (M := N)) k QN u'N i j = 0 := by
    intro j
    by_contra hne
    set g : N := ∑ i : Fin k, aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) *
      expSysJacRing (mExp (M := N)) k QN u'N i j
    have hg_pos : 0 < |g| := abs_pos.mpr hne
    -- Perturb coordinate `j` by `t` with `|t| ≤ δ` small enough to stay in `[lo, hi]` and make `f(u'N + t e_j) < f(u'N)`!
    let margin : N := r - |u'N j - uN j|
    have hmargin_pos : 0 < margin := sub_pos.mpr (hu'_interior j)
    have hu'N_box : ∀ l, |u'N l| ≤ ι R_box := fun l => by
      have htri : |u'N l| ≤ |u'N l - uN l| + |uN l| := by
        have := abs_add_le (u'N l - uN l) (uN l); rwa [sub_add_cancel] at this
      have hle1 : |u'N l - uN l| ≤ 1 := le_trans (hu'_dist l) (le_trans hr_le_half (by norm_num))
      have hemb : ι R_box = ι R_M + 1 := by
        change embRingHom hM hN ι (R_M + 1) = _; rw [map_add, map_one]; rfl
      linarith [hR_M l]
    -- Bound quadratic remainder of `f(u'N + t e_j) - f(u'N) - 2 * g * t` by `K_f * t^2`!
    let K_f : N := ∑ i : Fin k, (2 * ι (Bi i) * ι (Ci i) + (ι (Li i)) ^ 2) + 1
    have hKf_pos : 0 < K_f := by
      have : 0 ≤ ∑ i : Fin k, (2 * ι (Bi i) * ι (Ci i) + (ι (Li i)) ^ 2) :=
        Finset.sum_nonneg fun i _ => add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (hBi i)))
            (by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (hCi i)))
          (sq_nonneg _)
      linarith
    let δ : N := min (min margin (2 : N)⁻¹) (|g| / K_f)
    have hδ_pos : 0 < δ := lt_min (lt_min hmargin_pos (by norm_num)) (div_pos hg_pos hKf_pos)
    let t : N := if 0 < g then -δ else δ
    have ht_abs : |t| = δ := by
      dsimp only [t]; split_ifs
      · rw [abs_neg, abs_of_pos hδ_pos]
      · exact abs_of_pos hδ_pos
    have hgt : g * t = -(|g| * δ) := by
      dsimp only [t]; split_ifs with hg
      · rw [abs_of_pos hg]; ring
      · have hg_neg : g < 0 := lt_of_le_of_ne (not_lt.mp hg) hne
        rw [abs_of_neg hg_neg]; ring
    let y : Fin k → N := Function.update u'N j (u'N j + t)
    have hy_in_B : y ∈ { x : Fin k → N | ∀ l, lo l ≤ x l ∧ x l ≤ hi l } := by
      intro l
      by_cases hlj : l = j
      · subst hlj
        simp only [y, Function.update_self]
        have hδ_le_m : δ ≤ margin := le_trans (min_le_left _ _) (min_le_left _ _)
        have hdist : |u'N l + t - uN l| ≤ r := by
          calc |u'N l + t - uN l| = |(u'N l - uN l) + t| := by ring_nf
            _ ≤ |u'N l - uN l| + |t| := abs_add_le _ _
            _ ≤ |u'N l - uN l| + margin := by rw [ht_abs]; linarith
            _ = r := by dsimp [margin]; ring
        have := abs_le.mp hdist
        exact ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
      · simp only [y, Function.update_of_ne hlj]
        exact hu'_mem l
    have hy_box : ∀ l, |y l| ≤ ι R_box := fun l => by
      have ⟨h1, h2⟩ := hy_in_B l
      have hdist : |y l - uN l| ≤ r := abs_le.mpr ⟨by dsimp [lo] at h1; linarith, by dsimp [hi] at h2; linarith⟩
      have htri : |y l| ≤ |y l - uN l| + |uN l| := by
        have := abs_add_le (y l - uN l) (uN l); rwa [sub_add_cancel] at this
      have hle1 : |y l - uN l| ≤ 1 := le_trans hdist (le_trans hr_le_half (by norm_num))
      have hemb : ι R_box = ι R_M + 1 := by
        change embRingHom hM hN ι (R_M + 1) = _; rw [map_add, map_one]; rfl
      linarith [hR_M l]
    have hdy_sum : ∑ l : Fin k, |y l - u'N l| = δ := by
      rw [Finset.sum_eq_single j]
      · simp [y, ht_abs]
      · intro l _ hlj; simp [y, hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hdy_half : ∀ l : Fin k, |y l - u'N l| ≤ (2 : N)⁻¹ := fun l => by
      by_cases hlj : l = j
      · subst hlj; simp only [y, Function.update_self, add_sub_cancel_left, ht_abs]
        exact le_trans (min_le_left _ _) (min_le_right _ _)
      · simp [y, hlj]
    have hf_diff : (∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k y) (QN i)) ^ 2) -
          (∑ i : Fin k, (aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)) ^ 2) ≤
        2 * g * t + K_f * δ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin k,
          (aeval (expLiftRing (mExp (M := N)) k y) (QN i)) ^ 2 -
          (aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)) ^ 2 ≤
          2 * aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) *
            (expSysJacRing (mExp (M := N)) k QN u'N i j * t) +
          (2 * ι (Bi i) * ι (Ci i) + (ι (Li i)) ^ 2) * δ ^ 2 := fun i => by
        set a := aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)
        set b := aeval (expLiftRing (mExp (M := N)) k y) (QN i)
        set d_ij := expSysJacRing (mExp (M := N)) k QN u'N i j
        have hlin_sum : ∑ l : Fin k, aeval (expLiftRing (mExp (M := N)) k u'N) (expPDerivRing k l (QN i)) *
            (y l - u'N l) = d_ij * t := by
          rw [Finset.sum_eq_single j]
          · simp [y, d_ij, expSysJacRing]
          · intro l _ hlj; simp [y, hlj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have htay_i := hQ_tay i u'N y hu'N_box hy_box hdy_half
        rw [hlin_sum, hdy_sum] at htay_i
        have hlip_i := hQ_lip i u'N y hu'N_box hy_box hdy_half
        rw [hdy_sum] at hlip_i
        have hval_i := hQ_val i u'N hu'N_box
        have hdecomp : b ^ 2 - a ^ 2 - 2 * a * (d_ij * t) =
            2 * a * (b - a - d_ij * t) + (b - a) ^ 2 := by ring
        have h1 : |2 * a * (b - a - d_ij * t)| ≤ 2 * ι (Bi i) * (ι (Ci i) * δ ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : N) < 2)]
          have hBi_N : (0 : N) ≤ ι (Bi i) := by rw [← emb_zero hM hN ι]; exact emb_le hM hN ι (hBi i)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hval_i (by norm_num)) htay_i (abs_nonneg _) (by positivity)
        have h2 : (b - a) ^ 2 ≤ (ι (Li i) * δ) ^ 2 := by
          rw [← sq_abs (b - a)]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip_i 2
        have h3 := (abs_le.mp h1).2
        linarith
      calc _ ≤ ∑ i : Fin k, (2 * aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) *
              (expSysJacRing (mExp (M := N)) k QN u'N i j * t) +
            (2 * ι (Bi i) * ι (Ci i) + (ι (Li i)) ^ 2) * δ ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = 2 * g * t + (∑ i : Fin k, (2 * ι (Bi i) * ι (Ci i) + (ι (Li i)) ^ 2)) * δ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            dsimp only [g]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * g * t + K_f * δ ^ 2 := by
            dsimp only [K_f]; nlinarith [sq_nonneg δ]
    have hmin_y := hu'_min y hy_in_B
    have hδ_le_g : K_f * δ ≤ |g| := by
      have h1 : δ ≤ |g| / K_f := min_le_right _ _
      rwa [le_div_iff₀ hKf_pos, mul_comm] at h1
    have hneg : 2 * g * t + K_f * δ ^ 2 < 0 := by
      rw [mul_assoc, hgt]
      nlinarith [mul_pos hg_pos hδ_pos]
    linarith
  -- Since `J_Q(u'N)ᵀ *ᵥ QN(u'N) = 0` and `(J_Q(u'N)ᵀ).det = (J_Q(u'N)).det ≠ 0`, `QN(u'N) = 0`!
  have hQ'_0 : ∀ i : Fin k, aeval (expLiftRing (mExp (M := N)) k u'N) (QN i) = 0 := by
    let v : Fin k → N := fun i => aeval (expLiftRing (mExp (M := N)) k u'N) (QN i)
    let J' : Matrix (Fin k) (Fin k) N := expSysJacRing (mExp (M := N)) k QN u'N
    have hJT_det : J'ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hJTv : J'ᵀ *ᵥ v = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have := hgrad0 j
      rw [← this]; refine Finset.sum_congr rfl fun i _ => by dsimp only [J', v]; ring
    have hv0 : v = 0 := by
      have h1 := congr_arg (J'ᵀ⁻¹ *ᵥ ·) hJTv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J'ᵀ (isUnit_iff_ne_zero.mpr hJT_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    intro i; exact congr_fun hv0 i
  exact ⟨fun j => ⟨u'N j, hu'_V j⟩, hu'_inf, hQ'_0, hJ'_det_ne⟩

end ResLift

end FODecide.RealExp
