/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpKhovanskiiAxiom
public import NotWrong.Tactics.Procedures.RealExpSard

@[expose] public section

set_option maxHeartbeats 1200000

/-!
# Computable First-Order Sard Regular-Value Axiom Schema (`mwSardAxioms`)

This module extends `mwFullAxioms` to `mwSardAxioms` by adding the computable first-order
Sard regular-value axiom schema `sardSentence n d`: for every `n, d : ℕ`, any `n × n` system
`P : Fin n → MvPolynomial (Fin (n + n)) M` of total degree `≤ d`, any target `y₀ : Fin n → M`,
and any `ε > 0`, there exists `y : Fin n → M` with `|y_i - y₀_i| < ε` for all `i` such that
every `x : Fin n → M` solving `P_i(x, e^x) = y_i` (`∀ i`) satisfies `det J_P(x) ≠ 0`.

Soundness in `(ℝ, Real.exp)` follows unconditionally from `exists_regularValue_near`
in `RealExpSard.lean`.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories Matrix

/-! ## Section 1: Computable `sardSentence` Formula -/

/-- Strict inequality `t₁ < t₂` as `t₁ ≤ t₂ ∧ ¬ (t₁ = t₂)`. -/
def ltForm (t₁ t₂ : RETerm) : REForm :=
  .and (REForm.leForm t₁ t₂) (.not (.eq t₁ t₂))

lemma eval_ltForm_real (fenv : ℕ → ℝ) (benv : List ℝ) (t₁ t₂ : RETerm) :
    letI := ringUnaryStructure ℝ Real.exp
    (ltForm t₁ t₂).eval fenv benv ↔ t₁.eval fenv benv < t₂.eval fenv benv := by
  letI := ringUnaryStructure ℝ Real.exp
  simp only [ltForm, REForm.eval_and, REForm.eval_not, REForm.eval]
  rw [REForm.eval_leForm_real fenv benv t₁ t₂]
  exact lt_iff_le_and_ne.symm

lemma leForm_lcAt {k : ℕ} {t₁ t₂ : RETerm}
    (h1 : t₁.lcAt k = true) (h2 : t₂.lcAt k = true) :
    (REForm.leForm t₁ t₂).lcAt k = true := by
  have hshift : ∀ (t : RETerm) (c : ℕ), t.lcAt c = true → (t.shift 0 1).lcAt (c + 1) = true := by
    intro t
    induction t with
    | bvar j =>
        intro c h
        simp only [RETerm.lcAt, decide_eq_true_eq] at h
        simp only [RETerm.shift, Nat.zero_le, ↓reduceIte, RETerm.lcAt, decide_eq_true_eq]
        omega
    | fvar _ => intro _ _; rfl
    | zero => intro _ _; rfl
    | one => intro _ _; rfl
    | add a b iha ihb =>
        intro c h; simp only [RETerm.lcAt, Bool.and_eq_true] at h
        simp [RETerm.shift, RETerm.lcAt, iha c h.1, ihb c h.2]
    | mul a b iha ihb =>
        intro c h; simp only [RETerm.lcAt, Bool.and_eq_true] at h
        simp [RETerm.shift, RETerm.lcAt, iha c h.1, ihb c h.2]
    | neg a iha => intro c h; exact iha c h
    | exp a iha => intro c h; exact iha c h
  unfold REForm.leForm
  simp [REForm.ex, REForm.not, REForm.lcAt, RETerm.lcAt, hshift t₁ k h1, hshift t₂ k h2]

lemma ltForm_lcAt {k : ℕ} {t₁ t₂ : RETerm}
    (h1 : t₁.lcAt k = true) (h2 : t₂.lcAt k = true) :
    (ltForm t₁ t₂).lcAt k = true := by
  simp [ltForm, REForm.and, REForm.not, REForm.lcAt, leForm_lcAt h1 h2, h1, h2]

private lemma lcAt_andList {k : ℕ} :
    ∀ l : List REForm, (∀ φ ∈ l, φ.lcAt k = true) → (REForm.andList l).lcAt k = true
  | [], _ => rfl
  | φ :: l, h => by
      simp [REForm.andList, REForm.and, REForm.not, REForm.lcAt, h φ (List.mem_cons_self ..),
        lcAt_andList l (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))]

/-- First-order Sard regular-value sentence for `n × n` degree-`≤ d` exponential systems. -/
def sardSentence (n d : ℕ) : REForm :=
  let Mon := (monomialsList (n + n) d).length
  let eqsX : REForm :=
    REForm.andList (List.ofFn fun i : Fin n =>
      .eq (genericExpPolyTerm n d (3 * n + 1) 0 i.1) (.bvar (n + i.1)))
  let detNeZero : REForm :=
    .not (.eq (genericJacDetTerm n d (3 * n + 1) 0) .zero)
  let bodyX : REForm := .imp eqsX detNeZero
  let nearY : REForm :=
    REForm.andList (List.ofFn fun i : Fin n =>
      .and (ltForm (.add (.bvar i.1) (.neg (.bvar (n + 1 + i.1)))) (.bvar n))
           (ltForm (.add (.bvar (n + 1 + i.1)) (.neg (.bvar i.1))) (.bvar n)))
  let bodyY : REForm := .and nearY (REForm.allN n bodyX)
  let bodyEps : REForm := .imp (ltForm .zero (.bvar 0)) (REForm.exN n bodyY)
  REForm.allN (n * Mon) (REForm.allN n (.all bodyEps))

lemma sardSentence_lcAt (n d : ℕ) : (sardSentence n d).lcAt 0 = true := by
  unfold sardSentence
  dsimp only
  set Mon := (monomialsList (n + n) d).length
  refine REForm.lcAt_allN _ _ _ (REForm.lcAt_allN _ _ _ ?_)
  simp only [REForm.lcAt, Bool.and_eq_true]
  refine ⟨ltForm_lcAt rfl (by simp [RETerm.lcAt]), ?_⟩
  refine REForm.lcAt_exN _ _ _ ?_
  simp only [REForm.and, REForm.not, REForm.lcAt, Bool.and_eq_true, Bool.and_true]
  refine ⟨?_, ?_⟩
  · apply lcAt_andList
    intro φ hφ
    rw [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    simp only [REForm.and, REForm.not, REForm.lcAt, Bool.and_eq_true, Bool.and_true]
    have hi := i.2
    exact ⟨ltForm_lcAt (by simp [RETerm.lcAt]; exact ⟨by omega, by omega⟩) (by simp [RETerm.lcAt]),
           ltForm_lcAt (by simp [RETerm.lcAt]; exact ⟨by omega, by omega⟩) (by simp [RETerm.lcAt])⟩
  · refine REForm.lcAt_allN _ _ _ ?_
    simp only [REForm.not, REForm.lcAt, Bool.and_eq_true, Bool.and_true]
    refine ⟨?_, ?_⟩
    · apply lcAt_andList
      intro φ hφ
      rw [List.mem_ofFn] at hφ
      obtain ⟨i, rfl⟩ := hφ
      simp only [REForm.lcAt, Bool.and_eq_true]
      have hi := i.2
      refine ⟨?_, by simp [RETerm.lcAt]; omega⟩
      unfold genericExpPolyTerm
      apply lcAt_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      have hj := j.2
      have hmul : (i.1 + 1) * Mon ≤ n * Mon := Nat.mul_le_mul_right Mon hi
      exact ⟨by nlinarith, lcAt_monomialExpTerm (by omega) _⟩
    · refine ⟨?_, rfl⟩
      unfold genericJacDetTerm
      apply lcAt_detTerm
      intro i col
      unfold genericExpPolyDerivTerm
      apply lcAt_sumTerms
      intro u hu
      rw [List.mem_ofFn] at hu
      obtain ⟨j, rfl⟩ := hu
      simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      have hi := i.2; have hj := j.2
      have hmul : (i.1 + 1) * Mon ≤ n * Mon := Nat.mul_le_mul_right Mon hi
      exact ⟨by nlinarith, lcAt_monomialExpDerivTerm (by omega) _⟩

/-! ## Section 2: Soundness of `sardSentence` in `(ℝ, Real.exp)` -/

/-- Smoothness of `x ↦ aeval (expLiftRing Real.exp n x) P` on `Fin n → ℝ`. -/
private lemma contDiff_expPoly_real {n : ℕ} (P : MvPolynomial (Fin (n + n)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => aeval (expLiftRing Real.exp n x) P) := by
  have hlift : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => expLiftRing Real.exp n x) := by
    rw [contDiff_pi]
    intro k
    dsimp only [expLiftRing]
    split_ifs with h
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, h⟩).contDiff
    · exact Real.contDiff_exp.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1 - n, by have := k.2; omega⟩).contDiff
  exact (contDiff_aeval_real P).comp hlift

/-- Derivative of `x ↦ aeval (expLiftRing Real.exp n x) P` equals the gradient `∑ j, ∂_j P(x) • proj j`. -/
private lemma hasFDerivAt_expPoly_real {n : ℕ} (P : MvPolynomial (Fin (n + n)) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => aeval (expLiftRing Real.exp n y) P)
      (∑ j : Fin n, aeval (expLiftRing Real.exp n x) (expPDerivRing n j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
  let L_lift : (Fin n → ℝ) →L[ℝ] (Fin (n + n) → ℝ) :=
    ContinuousLinearMap.pi fun k =>
      if h : k.1 < n then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, h⟩
      else
        Real.exp (x ⟨k.1 - n, by have := k.2; omega⟩) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1 - n, by have := k.2; omega⟩
  have hlift_deriv : HasFDerivAt (fun y : Fin n → ℝ => expLiftRing Real.exp n y) L_lift x := by
    rw [hasFDerivAt_pi]
    intro k
    dsimp only [expLiftRing, L_lift]
    split_ifs with h
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨k.1, h⟩).hasFDerivAt
    · have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
        ⟨k.1 - n, by have := k.2; omega⟩).hasFDerivAt (x := x)
      exact (Real.hasDerivAt_exp (x ⟨k.1 - n, by have := k.2; omega⟩)).comp_hasFDerivAt x hproj
  have hcomp : HasFDerivAt (fun y : Fin n → ℝ => aeval (expLiftRing Real.exp n y) P)
      ((∑ j : Fin (n + n), aeval (expLiftRing Real.exp n x) (pderiv j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) => ℝ) j).comp L_lift) x :=
    (hasFDerivAt_aeval_real P (expLiftRing Real.exp n x)).comp x hlift_deriv
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.pi_apply, L_lift]
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [expPDerivRing]
  rw [map_add, map_mul, MvPolynomial.aeval_X]
  have h1 : (Fin.castAdd n j).1 < n := j.2
  have h2 : ¬ ((Fin.natAdd n j).1 < n) := by simp
  simp only [dif_pos h1, dif_neg h2, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h3 : expLiftRing Real.exp n x (Fin.natAdd n j) = Real.exp (x j) := by
    simp [expLiftRing]
  have h4 : (⟨(Fin.castAdd n j).1, h1⟩ : Fin n) = j := Fin.ext rfl
  have h5 : (⟨(Fin.natAdd n j).1 - n, by have := (Fin.natAdd n j).2; omega⟩ : Fin n) = j :=
    Fin.ext (by simp)
  rw [h3, h4, h5]
  ring

/-- Soundness of `sardSentence n d` in `(ℝ, Real.exp)`. -/
theorem sardSentence_sound (n d : ℕ) (env : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    (sardSentence n d).eval env [] := by
  letI := ringUnaryStructure ℝ Real.exp
  unfold sardSentence
  dsimp only
  set Mon := (monomialsList (n + n) d).length
  rw [REForm.eval_allN]
  intro cFlat
  rw [REForm.eval_allN]
  intro y0
  intro ε hε_raw
  have hε_pos : (0 : ℝ) < ε := by
    have hlt := (eval_ltForm_real env (ε :: (List.ofFn y0 ++ (List.ofFn cFlat ++ [])))
      .zero (.bvar 0)).mp hε_raw
    exact hlt
  let c : Fin n → Fin Mon → ℝ := fun i j =>
    cFlat ⟨i.1 * Mon + j.1, by
      have h1 : (i.1 + 1) * Mon ≤ n * Mon := Nat.mul_le_mul_right Mon i.2
      nlinarith [j.2]⟩
  let P : Fin n → MvPolynomial (Fin (n + n)) ℝ := fun i => coeffsToMvPoly n d (c i)
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => aeval (expLiftRing Real.exp n x) (P i)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_pi]; intro i; exact contDiff_expPoly_real (P i)
  obtain ⟨y, hy_ball, hy_reg⟩ := exists_regularValue_near f hf_smooth y0 hε_pos
  rw [REForm.eval_exN]
  refine ⟨y, ?_⟩
  rw [REForm.eval_and]
  let benvY := List.ofFn y ++ (ε :: (List.ofFn y0 ++ (List.ofFn cFlat ++ [])))
  constructor
  · rw [REForm.eval_andList]
    intro φ hφ
    rw [List.mem_ofFn] at hφ
    obtain ⟨i, rfl⟩ := hφ
    rw [REForm.eval_and, eval_ltForm_real, eval_ltForm_real]
    have hyi_dist : |y i - y0 i| < ε := by
      have h1 : dist y y0 < ε := Metric.mem_ball.mp hy_ball
      exact lt_of_le_of_lt (dist_le_pi_dist y y0 i) h1
    have hget_y : benvY.getD i.1 0 = y i := by
      simp only [benvY, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.2]; rfl
    have hget_eps : benvY.getD n 0 = ε := by
      simp only [benvY, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self]; rfl
    have hget_y0 : benvY.getD (n + 1 + i.1) 0 = y0 i := by
      simp only [benvY, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
        show n + 1 + i.1 - n = i.1 + 1 from by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.2]; rfl
    have hev1 : (RETerm.add (.bvar i.1) (.neg (.bvar (n + 1 + i.1)))).eval env benvY = y i - y0 i := by
      change benvY.getD i.1 0 + -(benvY.getD (n + 1 + i.1) 0) = _
      rw [hget_y, hget_y0]; ring
    have hev2 : (RETerm.add (.bvar (n + 1 + i.1)) (.neg (.bvar i.1))).eval env benvY = y0 i - y i := by
      change benvY.getD (n + 1 + i.1) 0 + -(benvY.getD i.1 0) = _
      rw [hget_y, hget_y0]; ring
    have hev_eps : (RETerm.bvar n).eval env benvY = ε := hget_eps
    rw [hev1, hev2, hev_eps]
    exact ⟨(abs_lt.mp hyi_dist).2, by linarith [(abs_lt.mp hyi_dist).1]⟩
  · rw [REForm.eval_allN]
    intro x hfx_raw
    let benvX := List.ofFn x ++ benvY
    have hget_x : ∀ k : Fin n, benvX.getD (0 + k.1) 0 = x k := fun k => by
      simp only [benvX, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos k.2]; rfl
    have hget_y : ∀ i : Fin n, benvX.getD (n + i.1) 0 = y i := fun i => by
      simp only [benvX, benvY, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.2]; rfl
    have hget_c : ∀ (i : Fin n) (j : Fin Mon), benvX.getD (3 * n + 1 + i.1 * Mon + j.1) 0 = c i j := fun i j => by
      simp only [benvX, benvY, List.getD_eq_getElem?_getD]
      have hge1 : (List.ofFn x).length ≤ 3 * n + 1 + i.1 * Mon + j.1 := by rw [List.length_ofFn]; omega
      rw [List.getElem?_append_right hge1, List.length_ofFn]
      have hge2 : (List.ofFn y).length ≤ 3 * n + 1 + i.1 * Mon + j.1 - n := by rw [List.length_ofFn]; omega
      rw [List.getElem?_append_right hge2, List.length_ofFn]
      rw [show 3 * n + 1 + i.1 * Mon + j.1 - n - n = (n + i.1 * Mon + j.1) + 1 from by omega,
        List.getElem?_cons_succ]
      have hge3 : (List.ofFn y0).length ≤ n + i.1 * Mon + j.1 := by rw [List.length_ofFn]; omega
      rw [List.getElem?_append_right hge3, List.length_ofFn,
        show n + i.1 * Mon + j.1 - n = i.1 * Mon + j.1 from by omega]
      have hlt : i.1 * Mon + j.1 < n * Mon := by
        have h1 : (i.1 + 1) * Mon ≤ n * Mon := Nat.mul_le_mul_right Mon i.2; nlinarith [j.2]
      rw [List.getElem?_append_left (by simp; exact hlt), List.getElem?_ofFn, dif_pos hlt]; rfl
    have hfx : f x = y := funext fun i => by
      rw [REForm.eval_andList] at hfx_raw
      have hi := hfx_raw _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      change (genericExpPolyTerm n d (3 * n + 1) 0 i.1).eval env benvX =
        (RETerm.bvar (n + i.1)).eval env benvX at hi
      rw [eval_genericExpPolyTerm env benvX n d (3 * n + 1) 0 i c x (hget_c i) hget_x] at hi
      have hyi : (RETerm.bvar (n + i.1)).eval env benvX = y i := hget_y i
      rw [hyi] at hi
      exact hi
    have hsurj : Function.Surjective (fderiv ℝ f x) := hy_reg x hfx
    have hfd_eq : fderiv ℝ f x = ContinuousLinearMap.pi fun i =>
        ∑ j : Fin n, aeval (expLiftRing Real.exp n x) (expPDerivRing n j (P i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j :=
      (hasFDerivAt_pi.mpr fun i => hasFDerivAt_expPoly_real (P i) x).fderiv
    have hmulVec : ∀ v : Fin n → ℝ, (fderiv ℝ f x) v = (expSysJacRing Real.exp n P x).mulVec v := by
      intro v; ext i
      rw [hfd_eq, ContinuousLinearMap.pi_apply]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, expSysJacRing, Matrix.of_apply]
    have hdet_ne : (expSysJacRing Real.exp n P x).det ≠ 0 := by
      intro hdet0
      have hsurj_lin : Function.Surjective (Matrix.mulVecLin (expSysJacRing Real.exp n P x)) := by
        intro w; obtain ⟨v, hv⟩ := hsurj w; exact ⟨v, (hmulVec v).symm.trans hv⟩
      have hinj_lin : Function.Injective (Matrix.mulVecLin (expSysJacRing Real.exp n P x)) :=
        LinearMap.injective_iff_surjective.mpr hsurj_lin
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have h0 : Matrix.mulVecLin (expSysJacRing Real.exp n P x) v =
          Matrix.mulVecLin (expSysJacRing Real.exp n P x) 0 := by
        simpa using hv0
      exact hv_ne (hinj_lin h0)
    rw [REForm.eval_not]
    change (genericJacDetTerm n d (3 * n + 1) 0).eval env benvX ≠ (0 : ℝ)
    rw [eval_genericJacDetTerm env benvX n d (3 * n + 1) 0 c x hget_c hget_x]
    exact hdet_ne

/-! ## Section 3: `mwSardAxioms` Enumeration & Soundness -/

/-- Computable axiom enumeration extending `mwFullAxioms` with `sardSentence n d`. -/
def mwSardAxioms (idx : ℕ) : Option REForm :=
  if idx % 2 = 0 then
    mwFullAxioms (idx / 2)
  else
    let (n, d) := Nat.unpair (idx / 2)
    some (sardSentence n d)

lemma mwSardAxioms_lc (idx : ℕ) (φ : REForm) (h : mwSardAxioms idx = some φ) :
    φ.lcAt 0 = true := by
  unfold mwSardAxioms at h
  split_ifs at h with heven
  · exact mwFullAxioms_lc (idx / 2) φ h
  · dsimp only at h
    injection h with hφ
    subst hφ
    exact sardSentence_lcAt _ _

lemma mwFullAxioms_subset_mwSardAxioms (idx : ℕ) (φ : REForm) (h : mwFullAxioms idx = some φ) :
    mwSardAxioms (2 * idx) = some φ := by
  unfold mwSardAxioms
  have hev : (2 * idx) % 2 = 0 := by omega
  have hdiv : (2 * idx) / 2 = idx := by omega
  rw [if_pos hev, hdiv]
  exact h

lemma sardSentence_mem_mwSardAxioms (n d : ℕ) :
    mwSardAxioms (2 * Nat.pair n d + 1) = some (sardSentence n d) := by
  unfold mwSardAxioms
  have hodd : (2 * Nat.pair n d + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * Nat.pair n d + 1) / 2 = Nat.pair n d := by omega
  rw [if_neg hodd, hdiv, Nat.unpair_pair]

/-- Unconditional soundness of `mwSardAxioms` in `(ℝ, Real.exp)`. -/
theorem mwSardAxioms_sound (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ idx ψ, mwSardAxioms idx = some ψ → ψ.eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  intro idx ψ h
  unfold mwSardAxioms at h
  split_ifs at h with heven
  · exact mwFullAxioms_sound fenv (idx / 2) ψ h
  · dsimp only at h
    injection h with hψ
    subst hψ
    exact sardSentence_sound _ _ fenv

end FODecide.RealExp
