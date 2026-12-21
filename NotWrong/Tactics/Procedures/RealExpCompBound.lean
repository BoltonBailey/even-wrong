/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpCharbonnel
public import NotWrong.Tactics.Procedures.RealExpSardAxiom

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Sard Regular-Value Extraction and Uniform Clopen Component Bound in `mwSardAxioms`

This module extracts the model-theoretic consequence of `mwSardAxioms` and combines it with
`mwFull_khovanskii_nondeg_zeros` (`RealExpKhovanskiiAxiom.lean`) and
`expPoly_clopen_partition_critical_points` (`RealExpCharbonnel.lean`):
1. **`mwSard_exists_regularValue`**: In any model `M ⊨ mwSardAxioms`, every `n × n` `ExpPoly`
   map `P` of degree `≤ d` has regular values arbitrarily close to any `y₀ : Fin n → M`.
2. **`expPoly_perturbed_clopen_bound`**: In any model `M ⊨ mwSardAxioms`, for any `n ≥ 1`,
   any `P : MvPolynomial (Fin (n + n)) M` of total degree `≤ d`, and any `ε > 0`, there exists
   a small linear perturbation `y : Fin n → M` (`∀ i, |y i| < ε`) such that every clopen
   definable partition `C_0, ..., C_{r-1}` of `{ x ∈ [-B, B]^n | P_y(x) = 0 } ⊆ (-B, B)^n`
   satisfies `r ≤ khovanskiiBound' n n (d + 1)`.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories Matrix

section CompBound

variable {M : Type*} [ringUnaryLang.Structure M]

private lemma ringUnaryStructure_eq_self (hM : ModelsMW M) :
    letI := mwField hM
    (inferInstance : ringUnaryLang.Structure M) = ringUnaryStructure M (mExp (M := M)) := by
  letI := mwField hM
  ext a g v
  · cases g with
    | zero =>
        have hv : v = ![] := Subsingleton.elim _ _; subst hv; rfl
    | one =>
        have hv : v = ![] := Subsingleton.elim _ _; subst hv; rfl
    | neg =>
        have hv : v = ![v 0] := by ext i; fin_cases i; rfl
        rw [hv]; rfl
    | add =>
        have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
        rw [hv]; rfl
    | mul =>
        have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
        rw [hv]; rfl
    | f =>
        have hv : v = ![v 0] := by ext i; fin_cases i; rfl
        rw [hv]; rfl
  · cases g

/-- Helper: `REForm.eval` of `REForm.leForm` in any model `M ⊨ mwAxioms` (using `ringUnaryStructure`). -/
private lemma eval_leForm_ringStruct (hM : ModelsMW M) (env : ℕ → M) (benv : List M) (t₁ t₂ : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    @REForm.eval M (ringUnaryStructure M (mExp (M := M))) env benv (REForm.leForm t₁ t₂) ↔
      @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) env benv t₁ ≤
        @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) env benv t₂ := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  letI := ringUnaryStructure M (mExp (M := M))
  unfold REForm.leForm
  rw [REForm.eval_ex]
  have hsh : ∀ (t : RETerm) (z : M),
      (t.shift 0 1).eval env (z :: benv) = t.eval env benv := fun t z => by
    induction t with
    | bvar j => simp [RETerm.shift, RETerm.eval]
    | fvar _ => rfl
    | zero => rfl
    | one => rfl
    | add a b iha ihb => simp [RETerm.shift, RETerm.eval, iha, ihb]
    | mul a b iha ihb => simp [RETerm.shift, RETerm.eval, iha, ihb]
    | neg a iha => simp [RETerm.shift, RETerm.eval, iha]
    | exp a iha => simp [RETerm.shift, RETerm.eval, iha]
  constructor
  · rintro ⟨z, hz⟩
    change (t₂.shift 0 1).eval env (z :: benv) = (t₁.shift 0 1).eval env (z :: benv) + z * z at hz
    rw [hsh t₁ z, hsh t₂ z] at hz
    have hsq : (0 : M) ≤ z * z := mul_self_nonneg z
    linarith
  · intro hle
    obtain ⟨z, hz⟩ : ∃ z : M, t₂.eval env benv = t₁.eval env benv + z * z := hle
    refine ⟨z, ?_⟩
    change (t₂.shift 0 1).eval env (z :: benv) = (t₁.shift 0 1).eval env (z :: benv) + z * z
    rw [hsh t₁ z, hsh t₂ z, hz]

private lemma eval_ltForm_ringStruct (hM : ModelsMW M) (env : ℕ → M) (benv : List M) (t₁ t₂ : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    @REForm.eval M (ringUnaryStructure M (mExp (M := M))) env benv (ltForm t₁ t₂) ↔
      @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) env benv t₁ <
        @RETerm.eval M (ringUnaryStructure M (mExp (M := M))) env benv t₂ := by
  letI := mwField hM; letI := mwLinearOrder hM
  have hle := eval_leForm_ringStruct hM env benv t₁ t₂
  letI := ringUnaryStructure M (mExp (M := M))
  simp only [ltForm, REForm.eval_and, REForm.eval_not, REForm.eval]
  rw [hle]
  exact lt_iff_le_and_ne.symm

/-- **Sard Regular-Value Extraction in Any Model `M ⊨ mwSardAxioms`**:
For any `n, d : ℕ`, any `P : Fin n → MvPolynomial (Fin (n + n)) M` of total degree `≤ d`,
any `y₀ : Fin n → M`, and any `ε > 0`, there exists `y : Fin n → M` with `∀ i, |y i - y₀ i| < ε`
such that every `x : Fin n → M` solving `P_i(x, e^x) = y_i` (`∀ i`) satisfies `det J_P(x) ≠ 0`. -/
theorem mwSard_exists_regularValue
    (hM : ∀ idx φ, mwSardAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv []) :
    let hMW : ModelsMW M := fun idx φ h =>
      hM (2 * (2 * idx)) φ (mwFullAxioms_subset_mwSardAxioms _ _ (mwAxioms_subset_mwFullAxioms idx φ h))
    letI := mwField hMW; letI := mwLinearOrder hMW
    ∀ {n d : ℕ}
      (P : Fin n → MvPolynomial (Fin (n + n)) M)
      (_hdeg : ∀ i, (P i).totalDegree ≤ d)
      (y0 : Fin n → M) (ε : M), 0 < ε →
      ∃ y : Fin n → M,
        (∀ i : Fin n, |y i - y0 i| < ε) ∧
        ∀ x : Fin n → M,
          (∀ i : Fin n, aeval (expLiftRing (mExp (M := M)) n x) (P i) = y i) →
          (expSysJacRing (mExp (M := M)) n P x).det ≠ 0 := by
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  haveI := mwIsStrictOrderedRing hMW
  intro n d P hdeg y0 ε hε_pos
  have hstruct : (inferInstance : ringUnaryLang.Structure M) =
      ringUnaryStructure M (mExp (M := M)) := ringUnaryStructure_eq_self hMW
  set Mon := (monomialsList (n + n) d).length
  let c : Fin n → Fin Mon → M := fun i j =>
    (P i).coeff (listToMonomial n ((monomialsList (n + n) d).get j))
  have hP_eq : ∀ i : Fin n, coeffsToMvPoly n d (c i) = P i := by
    intro i
    ext m
    unfold coeffsToMvPoly
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ (P i).support
    · have hmsum : (∑ k : Fin (n + n), m k) ≤ d := by
        have h1 : m.sum (fun _ e => e) ≤ (P i).totalDegree :=
          Finset.le_sup (f := fun s : Fin (n + n) →₀ ℕ => s.sum fun _ e => e) hm
        have h2 : (∑ k : Fin (n + n), m k) = m.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        have h3 := hdeg i
        omega
      have hmem : List.ofFn (fun k : Fin (n + n) => m k) ∈ monomialsList (n + n) d :=
        ofFn_mem_monomialsList (n + n) d (fun k => m k) hmsum
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      have hmj : listToMonomial n ((monomialsList (n + n) d).get j) = m := by
        ext k
        change ((monomialsList (n + n) d).get j).getD k.1 0 = m k
        rw [hj, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.2, Option.getD_some]
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_monomial, if_pos hmj]; simp only [c, hmj]
      · intro j' _ hjne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hjne
        have he_eq : (monomialsList (n + n) d).get j' = (monomialsList (n + n) d).get j := by
          apply List.ext_getElem
          · rw [length_mem_monomialsList (n + n) d (List.get_mem _ j'),
                length_mem_monomialsList (n + n) d (List.get_mem _ j)]
          · intro k hk1 hk2
            have hk_lt : k < n + n := by
              rw [length_mem_monomialsList (n + n) d (List.get_mem _ j')] at hk1; exact hk1
            have hfk := congr_arg (fun f : Fin (n + n) →₀ ℕ => f ⟨k, hk_lt⟩) (heq.trans hmj.symm)
            change ((monomialsList (n + n) d).get j').getD k 0 =
              ((monomialsList (n + n) d).get j).getD k 0 at hfk
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hfk
            exact hfk
        exact (List.nodup_iff_injective_get.mp (nodup_monomialsList (n + n) d)) he_eq
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hc0 : (P i).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [hc0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; exact hc0
      · rfl
  have hax_raw := hM (2 * Nat.pair n d + 1) (sardSentence n d)
    (sardSentence_mem_mwSardAxioms n d) (fun _ => 0)
  have hlt_eps := (eval_ltForm_ringStruct hMW (fun _ => 0)
    (ε :: (List.ofFn y0 ++ (List.ofFn (fun idx : Fin (n * Mon) =>
      if hM0 : Mon = 0 then (0 : M)
      else c ⟨idx.1 / Mon, Nat.div_lt_of_lt_mul (mul_comm n Mon ▸ idx.2)⟩
        ⟨idx.1 % Mon, Nat.mod_lt _ (Nat.pos_of_ne_zero hM0)⟩) ++ []))) .zero (.bvar 0)).mpr hε_pos
  have hlt_iff := fun (benv : List M) (t₁ t₂ : RETerm) =>
    eval_ltForm_ringStruct hMW (fun _ => 0) benv t₁ t₂
  have hax : @REForm.eval M (ringUnaryStructure M (mExp (M := M)))
      (fun _ => 0) [] (sardSentence n d) := by
    rwa [← hstruct]
  letI := ringUnaryStructure M (mExp (M := M))
  unfold sardSentence at hax
  dsimp only at hax
  rw [REForm.eval_allN] at hax
  let cFlat : Fin (n * Mon) → M := fun idx =>
    if hM0 : Mon = 0 then 0
    else c ⟨idx.1 / Mon, Nat.div_lt_of_lt_mul (mul_comm n Mon ▸ idx.2)⟩
      ⟨idx.1 % Mon, Nat.mod_lt _ (Nat.pos_of_ne_zero hM0)⟩
  have hax1 := hax cFlat
  rw [REForm.eval_allN] at hax1
  have hax2 := hax1 y0 ε hlt_eps
  rw [REForm.eval_exN] at hax2
  obtain ⟨y, hy_eval⟩ := hax2
  rw [REForm.eval_and] at hy_eval
  obtain ⟨hnear_raw, hreg_raw⟩ := hy_eval
  let benvY := List.ofFn y ++ (ε :: (List.ofFn y0 ++ (List.ofFn cFlat ++ [])))
  refine ⟨y, ?_, ?_⟩
  · intro i
    rw [REForm.eval_andList] at hnear_raw
    have hi := hnear_raw _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [REForm.eval_and, hlt_iff, hlt_iff] at hi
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
    have hev1 : (RETerm.add (.bvar i.1) (.neg (.bvar (n + 1 + i.1)))).eval (fun _ => 0) benvY = y i - y0 i := by
      change benvY.getD i.1 0 + -(benvY.getD (n + 1 + i.1) 0) = _
      rw [hget_y, hget_y0]; ring
    have hev2 : (RETerm.add (.bvar (n + 1 + i.1)) (.neg (.bvar i.1))).eval (fun _ => 0) benvY = y0 i - y i := by
      change benvY.getD (n + 1 + i.1) 0 + -(benvY.getD i.1 0) = _
      rw [hget_y, hget_y0]; ring
    have hev_eps : (RETerm.bvar n).eval (fun _ => 0) benvY = ε := hget_eps
    rw [hev1, hev2, hev_eps] at hi
    exact abs_lt.mpr ⟨by linarith [hi.2], hi.1⟩
  · intro x hfx
    rw [REForm.eval_allN] at hreg_raw
    let benvX := List.ofFn x ++ benvY
    have hget_x : ∀ k : Fin n, benvX.getD (0 + k.1) 0 = x k := fun k => by
      simp only [benvX, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos k.2]; rfl
    have hget_y : ∀ i : Fin n, benvX.getD (n + i.1) 0 = y i := fun i => by
      simp only [benvX, benvY, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos i.2]; rfl
    have hget_c : ∀ (i : Fin n) (j : Fin Mon), benvX.getD (3 * n + 1 + i.1 * Mon + j.1) 0 = c i j := fun i j => by
      have hM0 : Mon ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.2)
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
      rw [List.getElem?_append_left (by simp only [List.length_ofFn]; exact hlt),
        List.getElem?_ofFn, dif_pos hlt]
      simp only [Option.getD_some, cFlat, dif_neg hM0]
      have hdiv : (i.1 * Mon + j.1) / Mon = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hM0), Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (i.1 * Mon + j.1) % Mon = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
    have hreg_x := hreg_raw x (by
      rw [REForm.eval_andList]
      intro φ hφ
      rw [List.mem_ofFn] at hφ
      obtain ⟨i, rfl⟩ := hφ
      change (genericExpPolyTerm n d (3 * n + 1) 0 i.1).eval (fun _ => 0) benvX =
        (RETerm.bvar (n + i.1)).eval (fun _ => 0) benvX
      rw [eval_genericExpPolyTerm (fun _ => 0) benvX n d (3 * n + 1) 0 i c x (hget_c i) hget_x,
        hP_eq i]
      exact (hfx i).trans (hget_y i).symm)
    rw [REForm.eval_not] at hreg_x
    change (genericJacDetTerm n d (3 * n + 1) 0).eval (fun _ => 0) benvX ≠ 0 at hreg_x
    rw [eval_genericJacDetTerm (fun _ => 0) benvX n d (3 * n + 1) 0 c x hget_c hget_x] at hreg_x
    have hPfun : (fun i => coeffsToMvPoly n d (c i)) = P := funext hP_eq
    rwa [hPfun] at hreg_x

/-- Degree bound for `pderiv`: `(pderiv k P).totalDegree ≤ P.totalDegree`. -/
private lemma totalDegree_pderiv_le' {K : Type*} [CommRing K] {σ : Type*} (k : σ)
    (P : MvPolynomial σ K) :
    (pderiv k P).totalDegree ≤ P.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun s hs => ?_
  have hne : (pderiv k P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hPne : P.coeff (s + Finsupp.single k 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hmem : s + Finsupp.single k 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
  have hle : (s + Finsupp.single k 1).sum (fun _ e => e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  change s.sum (fun _ e => e) ≤ P.totalDegree
  omega

/-- Degree bound for `expPDerivRing`: `(expPDerivRing n j P).totalDegree ≤ P.totalDegree + 1`. -/
lemma totalDegree_expPDerivRing_le {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} (j : Fin n)
    (P : MvPolynomial (Fin (n + n)) K) :
    (expPDerivRing n j P).totalDegree ≤ P.totalDegree + 1 := by
  dsimp only [expPDerivRing]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pderiv_le' _ _).trans (Nat.le_succ _)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X (Fin.natAdd n j) : MvPolynomial (Fin (n + n)) K).totalDegree ≤ 1 :=
      le_of_eq (MvPolynomial.totalDegree_X _)
    have hp := totalDegree_pderiv_le' (Fin.natAdd n j) P
    omega

private lemma expPDerivRing_sub {K : Type*} [CommRing K] {n : ℕ} (j : Fin n)
    (P Q : MvPolynomial (Fin (n + n)) K) :
    expPDerivRing n j (P - Q) = expPDerivRing n j P - expPDerivRing n j Q := by
  dsimp only [expPDerivRing]; rw [map_sub, map_sub]; ring

private lemma expPDerivRing_C {K : Type*} [CommRing K] {n : ℕ} (j : Fin n) (c : K) :
    expPDerivRing n j (MvPolynomial.C c) = 0 := by
  dsimp only [expPDerivRing]; simp [pderiv_C]

private lemma expPDerivRing_sum {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}
    (j : Fin n) (s : Finset ι) (f : ι → MvPolynomial (Fin (n + n)) K) :
    expPDerivRing n j (∑ k ∈ s, f k) = ∑ k ∈ s, expPDerivRing n j (f k) := by
  dsimp only [expPDerivRing]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma expPDerivRing_mul {K : Type*} [CommRing K] {n : ℕ} (j : Fin n)
    (P Q : MvPolynomial (Fin (n + n)) K) :
    expPDerivRing n j (P * Q) = expPDerivRing n j P * Q + P * expPDerivRing n j Q := by
  dsimp only [expPDerivRing]
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma expPDerivRing_coord_self {K : Type*} [CommRing K] {n : ℕ} (j : Fin n) :
    expPDerivRing n j (MvPolynomial.X (Fin.castAdd n j) : MvPolynomial (Fin (n + n)) K) = 1 := by
  dsimp only [expPDerivRing]
  have hne : Fin.castAdd n j ≠ Fin.natAdd n j := fun h => by
    have := congr_arg Fin.val h; simp at this; omega
  rw [pderiv_X_self, pderiv_X_of_ne hne, mul_zero, add_zero]

private lemma expPDerivRing_coord_ne {K : Type*} [CommRing K] {n : ℕ} {j k : Fin n} (hkj : k ≠ j) :
    expPDerivRing n j (MvPolynomial.X (Fin.castAdd n k) : MvPolynomial (Fin (n + n)) K) = 0 := by
  dsimp only [expPDerivRing]
  have hne1 : Fin.castAdd n k ≠ Fin.castAdd n j := fun h =>
    hkj (Fin.ext (by simpa using congr_arg Fin.val h))
  have hne2 : Fin.castAdd n k ≠ Fin.natAdd n j := fun h => by
    have := congr_arg Fin.val h; simp at this; omega
  rw [pderiv_X_of_ne hne1, pderiv_X_of_ne hne2, mul_zero, add_zero]

private lemma totalDegree_finset_sum_le' {K : Type*} [CommRing K] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (D : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- **Uniform Clopen-Partition Bound for Perturbed Bounded `ExpPoly` Zero Sets**:
In any model `M ⊨ mwSardAxioms`, for any `n ≥ 1`, any `P : MvPolynomial (Fin (n + n)) M` of total
degree `≤ d`, any `B > 0`, and any `ε > 0`, there exists a linear perturbation `a : Fin n → M`
with `∀ i, |a i| < ε` such that for
`P_a := P - C (a 0) - ∑ j ∈ Finset.univ.erase 0, C (a j) * X (Fin.castAdd n j)`,
if `{ x ∈ [-B, B]^n | P_a(x, e^x) = 0 } ⊆ (-B, B)^n`, then any `r` pairwise disjoint nonempty
definable closed subsets partitioning `{ x ∈ [-B, B]^n | P_a(x, e^x) = 0 }` satisfy
`r ≤ khovanskiiBound' n n (d + 2)`. -/
theorem expPoly_perturbed_clopen_bound
    (hM : ∀ idx φ, mwSardAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv []) :
    let hMW : ModelsMW M := fun idx φ h =>
      hM (2 * (2 * idx)) φ (mwFullAxioms_subset_mwSardAxioms _ _ (mwAxioms_subset_mwFullAxioms idx φ h))
    letI := mwField hMW; letI := mwLinearOrder hMW
    ∀ {n d : ℕ} (hn : 0 < n)
      (P : MvPolynomial (Fin (n + n)) M)
      (_hdeg : P.totalDegree ≤ d)
      (y0 : Fin n → M) (B ε : M), 0 < B → 0 < ε →
      ∃ a : Fin n → M,
        (∀ i : Fin n, |a i - y0 i| < ε) ∧
        let i0 : Fin n := ⟨0, hn⟩
        let Pa : MvPolynomial (Fin (n + n)) M :=
          P - MvPolynomial.C (a i0) -
            ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i0,
              (MvPolynomial.C (a j) : MvPolynomial (Fin (n + n)) M) * MvPolynomial.X (Fin.castAdd n j)
        ∀ {r : ℕ} (C : Fin r → (Fin n → M) → Prop),
          (∀ t, DefPred M n (C t)) →
          (∀ t, IsDefClosed hMW (C t)) →
          (∀ t, ∃ x, C t x) →
          (∀ t₁ t₂, t₁ ≠ t₂ → ∀ x, ¬ (C t₁ x ∧ C t₂ x)) →
          (∀ t x, C t x → (∀ k, |x k| < B) ∧ aeval (expLiftRing (mExp (M := M)) n x) Pa = 0) →
          (∀ x, (∀ k, |x k| ≤ B) → aeval (expLiftRing (mExp (M := M)) n x) Pa = 0 → ∃ t, C t x) →
          r ≤ khovanskiiBound' n n (d + 2) := by
  classical
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  haveI := mwIsStrictOrderedRing hMW
  have hM_full : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv [] :=
    fun idx φ h => hM (2 * idx) φ (mwFullAxioms_subset_mwSardAxioms idx φ h)
  intro n d hn P hdeg y0 B ε hB_pos hε_pos
  let i0 : Fin n := ⟨0, hn⟩
  let H : Fin n → MvPolynomial (Fin (n + n)) M := fun i =>
    if i = i0 then
      P - ∑ j ∈ Finset.univ.erase i0, MvPolynomial.X (Fin.castAdd n j) * expPDerivRing n j P
    else
      expPDerivRing n i P
  have hH_deg : ∀ i : Fin n, (H i).totalDegree ≤ d + 2 := by
    intro i
    dsimp only [H]
    split_ifs with hi
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) ?_)
      refine totalDegree_finset_sum_le' _ _ (d + 2) fun j _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X (Fin.castAdd n j) : MvPolynomial (Fin (n + n)) M).totalDegree ≤ 1 :=
        le_of_eq (MvPolynomial.totalDegree_X _)
      have hp := totalDegree_expPDerivRing_le j P
      omega
    · exact (totalDegree_expPDerivRing_le i P).trans (by omega)
  obtain ⟨a, ha_near, ha_reg⟩ := mwSard_exists_regularValue hM H hH_deg y0 ε hε_pos
  refine ⟨a, ha_near, ?_⟩
  dsimp only
  intro r C hC_def hC_cl hC_ne hC_disj hC_sub hC_cov
  let Pa : MvPolynomial (Fin (n + n)) M :=
    P - MvPolynomial.C (a i0) -
      ∑ j ∈ Finset.univ.erase i0, MvPolynomial.C (a j) * MvPolynomial.X (Fin.castAdd n j)
  obtain ⟨p, hp_inj, hp_spec⟩ :=
    expPoly_clopen_partition_critical_points hMW Pa B i0 C hC_def hC_cl hC_ne hC_disj hC_sub hC_cov
  -- Compute `expPDerivRing n j Pa` for `j ≠ i0`: it equals `expPDerivRing n j P - C (a j)`!
  have hPa_deriv : ∀ j : Fin n, j ≠ i0 →
      expPDerivRing n j Pa = expPDerivRing n j P - MvPolynomial.C (a j) := by
    intro j hj
    dsimp only [Pa]
    rw [expPDerivRing_sub, expPDerivRing_sub, expPDerivRing_C, sub_zero]
    have hsum : expPDerivRing n j
        (∑ k ∈ Finset.univ.erase i0, MvPolynomial.C (a k) * MvPolynomial.X (Fin.castAdd n k)) =
        MvPolynomial.C (a j) := by
      rw [expPDerivRing_sum]
      rw [Finset.sum_eq_single j]
      · rw [expPDerivRing_mul, expPDerivRing_C, zero_mul, zero_add, expPDerivRing_coord_self, mul_one]
      · intro k _ hkj
        rw [expPDerivRing_mul, expPDerivRing_C, zero_mul, zero_add, expPDerivRing_coord_ne hkj, mul_zero]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hnot
    rw [hsum]
  -- Every critical point `p t` solves `H i (p t) = a i` for all `i : Fin n`!
  have hp_H : ∀ (t : Fin r) (i : Fin n),
      aeval (expLiftRing (mExp (M := M)) n (p t)) (H i) = a i := by
    intro t i
    have hpt_Pa : aeval (expLiftRing (mExp (M := M)) n (p t)) Pa = 0 := (hp_spec t).2.1
    have hpt_dPa : ∀ j : Fin n, j ≠ i0 →
        aeval (expLiftRing (mExp (M := M)) n (p t)) (expPDerivRing n j P) = a j := fun j hj => by
      have h0 := (hp_spec t).2.2 j hj
      rw [hPa_deriv j hj, map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h0
      exact h0
    dsimp only [H]
    split_ifs with hi
    · subst hi
      rw [map_sub, map_sum]
      have hsum_eq : ∑ j ∈ Finset.univ.erase i0,
            aeval (expLiftRing (mExp (M := M)) n (p t))
              (MvPolynomial.X (Fin.castAdd n j) * expPDerivRing n j P) =
          ∑ j ∈ Finset.univ.erase i0,
            aeval (expLiftRing (mExp (M := M)) n (p t))
              (MvPolynomial.C (a j) * MvPolynomial.X (Fin.castAdd n j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        rw [map_mul, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          hpt_dPa j hjne, mul_comm]
      rw [hsum_eq]
      dsimp only [Pa] at hpt_Pa
      rw [map_sub, map_sub, map_sum, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hpt_Pa
      linarith
    · exact hpt_dPa i hi
  -- Apply `mwFull_khovanskii_nondeg_zeros` to `fun i => H i - C (a i)` on `S = Finset.univ.image p`!
  let Ha : Fin n → MvPolynomial (Fin (n + n)) M := fun i => H i - MvPolynomial.C (a i)
  have hHa_deg : ∀ i : Fin n, (Ha i).totalDegree ≤ d + 2 := fun i =>
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hH_deg i) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
  have hHa_jac : ∀ x : Fin n → M,
      expSysJacRing (mExp (M := M)) n Ha x = expSysJacRing (mExp (M := M)) n H x := fun x => by
    ext i j
    change aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n j (H i - MvPolynomial.C (a i))) =
      aeval (expLiftRing (mExp (M := M)) n x) (expPDerivRing n j (H i))
    rw [expPDerivRing_sub, expPDerivRing_C, sub_zero]
  let S : Finset (Fin n → M) := Finset.univ.image p
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hzeros_Ha : ∀ x ∈ S, ∀ i : Fin n,
      aeval (expLiftRing (mExp (M := M)) n x) (Ha i) = 0 := by
    intro x hx i
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [Ha]
    rw [map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hp_H t i, sub_self]
  have hnondeg_Ha : ∀ x ∈ S, (expSysJacRing (mExp (M := M)) n Ha x).det ≠ 0 := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hHa_jac (p t)]
    exact ha_reg (p t) (hp_H t)
  have hbound := mwFull_khovanskii_nondeg_zeros hM_full Ha hHa_deg S hzeros_Ha hnondeg_Ha
  omega

end CompBound

end FODecide.RealExp
