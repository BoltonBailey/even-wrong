/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeActionProof
public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeTrivProof

/-!
# Free Existential Elimination — Nontrivial Cover Setup (`FinFieldsTowerElimFreeNontrivSetup`)

Helper lemmas for `elimExFree_nontriv_main_spec`:
1. `evalRatFuncReduced_spec`: evaluating reduced Galois rational-function coefficients at a regular
   base point `a₀`.
2. `adjoinRootLocSubring` / `adjoinRootLocHom`: localizing `R'[α₀] ⊆ AdjoinRoot m` at
   `{y | ψ(y) ≠ 0}` so that every element with nonzero specialization has its inverse in `R_L`.
3. `fmonK_scale_and_degD`: scaling relation `(FmonK.map polyToRF).comp (C D * X) = C (D^df) * f`
   and `deg D ≤ dFmon`.
4. `cGal_divisibility`, `maxGalNum_bound`, `buildPgal_over_K`: lifting Galois elements `γ ∈ galElems`
   cleared by `cGal` into bivariate polynomials `P_g ∈ K[X][W]` satisfying `hasWtLe dG (P_g) W_G`
   and the exact rational-action formula for `function_field_chebotarev_curves_constField`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: `evalRatFuncReduced_spec` -/

private lemma polyDeg_eq_natDegree' {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    polyDeg K_c p = (M.polyToF p).natDegree := by
  have hlen := polyTrim_length_eq_natDegree_add_one_gen M hp hp_nz
  dsimp only [polyDeg]
  have hne : polyTrim K_c p ≠ [] := fun h => by rw [h] at hlen; simp at hlen
  cases h : polyTrim K_c p with
  | nil => exact absurd h hne
  | cons a tl =>
      rw [h] at hlen
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen ⊢
      omega

private lemma polyDeg_le_of_valid {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) :
    (M.polyToF p).natDegree ≤ polyDeg K_c p := by
  by_cases h0 : M.polyToF p = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · rw [polyDeg_eq_natDegree' M hp h0]

private lemma bivToF_coeff_getD' {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) (P : Poly (Poly α)) (j : ℕ) :
    (M.bivToF P).coeff j = M.polyToF (P.getD j []) := by
  induction P generalizing j with
  | nil => simp [CompFieldModel.bivToF, CompFieldModel.polyToF]
  | cons p tl ih =>
      cases j with
      | zero =>
          simp [CompFieldModel.bivToF]
      | succ k =>
          simp only [CompFieldModel.bivToF, List.getD_cons_succ, Polynomial.coeff_add,
            Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
          exact ih k

/-- Evaluating a single reduced rational function `rf.num / rf.den` at `a₀ ∈ L₀` agrees with
any regular representation `p / q` with `q(a₀) ≠ 0`. -/
lemma evalRatFuncReduced_spec {α : Type} {K' : CompField α} {F' : Type} [Field F']
    (M' : CompFieldModel K' F') {m : Poly α} (hm_v : M'.PolyValid m)
    [hFactM : Fact (Irreducible (M'.polyToF m))] (hm_mon : (M'.polyToF m).Monic)
    {a₀ : Poly α} (ha₀_v : (M'.extFieldModel m hm_v).valid a₀)
    (rf : RatFuncPoly α) (hrf_v : (ratFuncModel M').valid rf)
    {p q : Polynomial (AdjoinRoot (M'.polyToF m))}
    (hq_a₀ : q.eval ((M'.extFieldModel m hm_v).toF a₀) ≠ 0)
    (hrf_eq : ratFuncMapRingHom (AdjoinRoot.of (M'.polyToF m)) ((ratFuncModel M').toF rf) =
      polyToRF _ p / polyToRF _ q) :
    let L0 := extField K' m
    let ML0 := M'.extFieldModel m hm_v
    let g := polyGcd K' rf.num rf.den
    let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
    let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
    let nv := polyEval L0 (num'.map (polyC K')) a₀
    let dv := polyEval L0 (den'.map (polyC K')) a₀
    ML0.valid (L0.mul nv (L0.inv dv)) ∧
    ML0.toF (L0.mul nv (L0.inv dv)) = p.eval (ML0.toF a₀) / q.eval (ML0.toF a₀) := by
  classical
  let L0 := extField K' m
  let ML0 := M'.extFieldModel m hm_v
  let i₀ : F' →+* AdjoinRoot (M'.polyToF m) := AdjoinRoot.of (M'.polyToF m)
  let g := polyGcd K' rf.num rf.den
  let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
  let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
  let nv := polyEval L0 (num'.map (polyC K')) a₀
  let dv := polyEval L0 (den'.map (polyC K')) a₀
  have hnum_v : M'.PolyValid rf.num := hrf_v.1
  have hden_v : M'.PolyValid rf.den := hrf_v.2.1
  have hden_ne : M'.polyToF rf.den ≠ 0 := hrf_v.2.2
  have ⟨hg_v, hg_dvd_num, hg_dvd_den, hg_max, _⟩ := M'.polyGcd_spec hnum_v hden_v
  have hg_ne : M'.polyToF g ≠ 0 := fun h0 => hden_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd_den))
  have hm_deg_pos : 0 < (M'.polyToF m).natDegree := by
    by_contra h0
    have h0' : (M'.polyToF m).natDegree = 0 := by omega
    exact hFactM.out.not_isUnit
      (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
  have hlift_poly : ∀ (r : Poly α), M'.PolyValid r →
      ML0.PolyValid (r.map (polyC K')) ∧
      ML0.polyToF (r.map (polyC K')) = (M'.polyToF r).map i₀ := by
    intro r hr
    induction r with
    | nil => exact ⟨fun _ h => by simp at h, by simp [CompFieldModel.polyToF]⟩
    | cons c tl ih =>
        have hc := hr c (List.mem_cons_self ..)
        obtain ⟨htl_v, htl_eq⟩ := ih (fun c' hc' => hr c' (List.mem_cons_of_mem _ hc'))
        have hcL : ML0.valid (polyC K' c) :=
          ⟨M'.polyValid_C hc, Or.inr (by rw [M'.polyToF_C hc, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
        have hcEq : ML0.toF (polyC K' c) = i₀ (M'.toF c) := by
          change AdjoinRoot.mk (M'.polyToF m) (M'.polyToF (polyC K' c)) = AdjoinRoot.of _ _
          rw [M'.polyToF_C hc, AdjoinRoot.mk_C]
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hcL
          · exact htl_v x hx'
        · simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_mul, Polynomial.map_X, hcEq, htl_eq]
  have hred : M'.PolyValid num' ∧ M'.PolyValid den' ∧ M'.polyToF den' ≠ 0 ∧
      IsCoprime (M'.polyToF num') (M'.polyToF den') ∧
      M'.polyToF rf.num * M'.polyToF den' = M'.polyToF num' * M'.polyToF rf.den := by
    have hcop_g : ∀ u v : Polynomial F', M'.polyToF rf.num = M'.polyToF g * u →
        M'.polyToF rf.den = M'.polyToF g * v → IsCoprime u v := by
      intro u v hu hv
      have hd_unit : ∀ d : Polynomial F', d ∣ u → d ∣ v → IsUnit d := by
        intro d hdu hdv
        have hd1 : M'.polyToF g * d ∣ M'.polyToF rf.num := by rw [hu]; exact mul_dvd_mul_left _ hdu
        have hd2 : M'.polyToF g * d ∣ M'.polyToF rf.den := by rw [hv]; exact mul_dvd_mul_left _ hdv
        obtain ⟨k, hk⟩ := hg_max _ hd1 hd2
        have hk1 : d * k = 1 := mul_left_cancel₀ hg_ne (by linear_combination -hk)
        exact isUnit_iff_exists_inv.mpr ⟨k, hk1⟩
      have hgcd_u : IsUnit (EuclideanDomain.gcd u v) :=
        hd_unit _ (EuclideanDomain.gcd_dvd_left u v) (EuclideanDomain.gcd_dvd_right u v)
      obtain ⟨c, hc⟩ := hgcd_u
      have hab := EuclideanDomain.gcd_eq_gcd_ab u v
      refine ⟨↑c⁻¹ * EuclideanDomain.gcdA u v, ↑c⁻¹ * EuclideanDomain.gcdB u v, ?_⟩
      have h1 : (↑c⁻¹ : Polynomial F') * (EuclideanDomain.gcd u v) = 1 := by
        rw [← hc, Units.inv_mul]
      linear_combination h1 - ↑c⁻¹ * hab
    by_cases hdeg0 : (polyDeg K' g == 0) = true
    · have hnum'_eq : num' = rf.num := if_pos hdeg0
      have hden'_eq : den' = rf.den := if_pos hdeg0
      rw [hnum'_eq, hden'_eq]
      have hg_deg0 : (M'.polyToF g).natDegree = 0 := by
        have h1 := polyDeg_eq_natDegree' M' hg_v hg_ne
        have h0 : polyDeg K' g = 0 := beq_iff_eq.mp hdeg0
        exact h1.symm.trans h0
      have hg_unit : IsUnit (M'.polyToF g) := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
        rw [hC]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hg_ne (by rw [hC, h0, map_zero])))
      obtain ⟨c, hc⟩ := hg_unit
      have hu : M'.polyToF rf.num = M'.polyToF g * (↑c⁻¹ * M'.polyToF rf.num) := by
        rw [← hc, ← mul_assoc, Units.mul_inv, one_mul]
      have hv : M'.polyToF rf.den = M'.polyToF g * (↑c⁻¹ * M'.polyToF rf.den) := by
        rw [← hc, ← mul_assoc, Units.mul_inv, one_mul]
      have hcop0 := hcop_g _ _ hu hv
      refine ⟨hnum_v, hden_v, hden_ne, ?_, rfl⟩
      obtain ⟨a, b, hab⟩ := hcop0
      exact ⟨a * ↑c⁻¹, b * ↑c⁻¹, by linear_combination hab⟩
    · have hnum'_eq : num' = polyDiv K' rf.num g := if_neg hdeg0
      have hden'_eq : den' = polyDiv K' rf.den g := if_neg hdeg0
      rw [hnum'_eq, hden'_eq]
      have hdm_num := M'.polyDivMod_spec hnum_v hg_v hg_ne
      have hdm_den := M'.polyDivMod_spec hden_v hg_v hg_ne
      rcases h1 : polyDivMod K' rf.num g with ⟨q_n, r_n⟩
      rcases h2 : polyDivMod K' rf.den g with ⟨q_d, r_d⟩
      rw [h1] at hdm_num
      rw [h2] at hdm_den
      obtain ⟨hnu_v, _, hnu_eq, hnu_rem⟩ := hdm_num
      obtain ⟨hde_v, _, hde_eq, hde_rem⟩ := hdm_den
      have hnu_r0 : M'.polyToF r_n = 0 := by
        obtain ⟨u, hu⟩ := hg_dvd_num
        have hdvd_r : M'.polyToF g ∣ M'.polyToF r_n :=
          ⟨u - M'.polyToF q_n, by linear_combination hnu_eq + hu⟩
        rcases hnu_rem with h0 | hlt
        · exact h0
        · by_contra hr_ne
          exact absurd (Polynomial.natDegree_le_of_dvd hdvd_r hr_ne) (not_le_of_gt hlt)
      have hde_r0 : M'.polyToF r_d = 0 := by
        obtain ⟨v, hv⟩ := hg_dvd_den
        have hdvd_r : M'.polyToF g ∣ M'.polyToF r_d :=
          ⟨v - M'.polyToF q_d, by linear_combination hde_eq + hv⟩
        rcases hde_rem with h0 | hlt
        · exact h0
        · by_contra hr_ne
          exact absurd (Polynomial.natDegree_le_of_dvd hdvd_r hr_ne) (not_le_of_gt hlt)
      have hnu_mul : M'.polyToF rf.num = M'.polyToF g * M'.polyToF (polyDiv K' rf.num g) := by
        unfold polyDiv; rw [h1]; linear_combination -hnu_eq + hnu_r0
      have hde_mul : M'.polyToF rf.den = M'.polyToF g * M'.polyToF (polyDiv K' rf.den g) := by
        unfold polyDiv; rw [h2]; linear_combination -hde_eq + hde_r0
      have hde_ne : M'.polyToF (polyDiv K' rf.den g) ≠ 0 :=
        fun h0 => hden_ne (by rw [hde_mul, h0, mul_zero])
      have hnu_v' : M'.PolyValid (polyDiv K' rf.num g) := by unfold polyDiv; rw [h1]; exact hnu_v
      have hde_v' : M'.PolyValid (polyDiv K' rf.den g) := by unfold polyDiv; rw [h2]; exact hde_v
      refine ⟨hnu_v', hde_v', hde_ne, hcop_g _ _ hnu_mul hde_mul, ?_⟩
      rw [hnu_mul, hde_mul]; ring
  obtain ⟨hnum'_v, hden'_v, hden'_ne, hcop', hcross⟩ := hred
  obtain ⟨hnum'L_v, hnum'L_eq⟩ := hlift_poly num' hnum'_v
  obtain ⟨hden'L_v, hden'L_eq⟩ := hlift_poly den' hden'_v
  have ⟨hnv_eq, hnv_v⟩ := ML0.polyToF_eval hnum'L_v ha₀_v
  have ⟨hdv_eq, hdv_v⟩ := ML0.polyToF_eval hden'L_v ha₀_v
  have hres_v : ML0.valid (L0.mul nv (L0.inv dv)) := ML0.valid_mul hnv_v (ML0.valid_inv hdv_v)
  refine ⟨hres_v, ?_⟩
  have hden_rf_ne : polyToRF F' (M'.polyToF rf.den) ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hden_ne
  have hden'_rf_ne : polyToRF F' (M'.polyToF den') ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hden'_ne
  have hrf_red : (ratFuncModel M').toF rf =
      polyToRF F' (M'.polyToF num') / polyToRF F' (M'.polyToF den') := by
    change polyToRF F' (M'.polyToF rf.num) / polyToRF F' (M'.polyToF rf.den) = _
    rw [div_eq_div_iff hden_rf_ne hden'_rf_ne, ← map_mul, ← map_mul, hcross]
  have hq_ne : q ≠ 0 := fun h0 => hq_a₀ (by rw [h0, Polynomial.eval_zero])
  have hq_rf_ne : polyToRF _ q ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hq_ne
  have hden'L_ne : (M'.polyToF den').map i₀ ≠ 0 :=
    fun h0 => hden'_ne (Polynomial.map_injective i₀ i₀.injective (h0.trans (Polynomial.map_zero _).symm))
  have hden'L_rf_ne : polyToRF _ ((M'.polyToF den').map i₀) ≠ 0 :=
    mt (polyToRF_eq_zero_iff _).mp hden'L_ne
  have hcross_L : (M'.polyToF num').map i₀ * q = p * (M'.polyToF den').map i₀ := by
    have h1 := hrf_eq
    rw [hrf_red, map_div₀, ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF,
        div_eq_div_iff hden'L_rf_ne hq_rf_ne, ← map_mul, ← map_mul] at h1
    exact polyToRF_injective h1
  have hcop_L : IsCoprime ((M'.polyToF num').map i₀) ((M'.polyToF den').map i₀) :=
    hcop'.map (Polynomial.mapRingHom i₀)
  have hdvd_q : (M'.polyToF den').map i₀ ∣ q := by
    have hd1 : (M'.polyToF den').map i₀ ∣ (M'.polyToF num').map i₀ * q :=
      ⟨p, by linear_combination hcross_L⟩
    exact hcop_L.symm.dvd_of_dvd_mul_left hd1
  have hden'L_a₀_ne : ((M'.polyToF den').map i₀).eval (ML0.toF a₀) ≠ 0 := by
    obtain ⟨k, hk⟩ := hdvd_q
    intro h0
    apply hq_a₀
    rw [hk, Polynomial.eval_mul, h0, zero_mul]
  rw [ML0.toF_mul hnv_v (ML0.valid_inv hdv_v), ML0.toF_inv hdv_v, ← div_eq_mul_inv,
      hnv_eq, hdv_eq, hnum'L_eq, hden'L_eq]
  rw [div_eq_div_iff hden'L_a₀_ne hq_a₀]
  have hev := congrArg (Polynomial.eval (ML0.toF a₀)) hcross_L
  simpa only [Polynomial.eval_mul] using hev

/-! ## Section 2: Localized Specialization Subring `adjoinRootLocSubring` -/

/-- Lift a polynomial `p ∈ F'[X]` whose coefficients lie in `R'` to `R'[X]`. -/
private noncomputable def liftPolyToSubring {F' : Type*} [Field F'] {R' : Subring F'}
    (p : Polynomial F') (hp_R : ∀ j, p.coeff j ∈ R') : Polynomial R' :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j ⟨p.coeff j, hp_R j⟩

private lemma liftPolyToSubring_map {F' : Type*} [Field F'] {R' : Subring F'}
    (p : Polynomial F') (hp_R : ∀ j, p.coeff j ∈ R') :
    (liftPolyToSubring p hp_R).map R'.subtype = p := by
  ext j
  dsimp only [liftPolyToSubring]
  rw [Polynomial.map_sum]
  change Polynomial.lcoeff F' j _ = _
  rw [map_sum]
  by_cases hj : j < p.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · change ((Polynomial.monomial j (⟨p.coeff j, hp_R j⟩ : R')).map R'.subtype).coeff j = _
      rw [Polynomial.map_monomial, Polynomial.coeff_monomial_same]; rfl
    · intro k _ hkj
      change ((Polynomial.monomial k (⟨p.coeff k, hp_R k⟩ : R')).map R'.subtype).coeff j = 0
      rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [hkj]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero (fun k hk => by
        have := Finset.mem_range.mp hk
        change ((Polynomial.monomial k (⟨p.coeff k, hp_R k⟩ : R')).map R'.subtype).coeff j = 0
        rw [Polynomial.map_monomial, Polynomial.coeff_monomial]; simp [show k ≠ j by omega])]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma liftPolyToSubring_eval₂ {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) (p : Polynomial F') (hp_R : ∀ j, p.coeff j ∈ R') (α_Ω : Ω) :
    (liftPolyToSubring p hp_R).eval₂ φ' α_Ω = (polyMapSubring φ' p hp_R).eval α_Ω := by
  rw [Polynomial.eval₂_eq_eval_map]
  congr 1; ext j
  rw [Polynomial.coeff_map, polyMapSubring_coeff]
  congr 1; apply Subtype.ext
  have h2 := congrArg (fun q : Polynomial F' => q.coeff j) (liftPolyToSubring_map p hp_R)
  rwa [Polynomial.coeff_map] at h2

private lemma adjoinRootRaw_eval_eq {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'} (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0)
    {p₁ p₂ : Polynomial R'}
    (heq : AdjoinRoot.mk m (p₁.map R'.subtype) = AdjoinRoot.mk m (p₂.map R'.subtype)) :
    p₁.eval₂ φ' α_Ω = p₂.eval₂ φ' α_Ω := by
  let mR := liftPolyToSubring m hm_R
  have hmR_map : mR.map R'.subtype = m := liftPolyToSubring_map m hm_R
  have hmR_deg : mR.natDegree = m.natDegree := by
    rw [← hmR_map]
    exact (Polynomial.natDegree_map_eq_of_injective (R'.subtype_injective) mR).symm
  have hmR_mon : mR.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hmR_deg]
    apply Subtype.ext
    have h2 := congrArg (fun p : Polynomial F' => p.coeff m.natDegree) hmR_map
    rw [Polynomial.coeff_map] at h2
    exact h2.trans hm_mon.leadingCoeff
  have hmR_eval : mR.eval₂ φ' α_Ω = 0 := (liftPolyToSubring_eval₂ φ' m hm_R α_Ω).trans hα
  have h0 : AdjoinRoot.mk m ((p₁ - p₂).map R'.subtype) = 0 := by
    rw [Polynomial.map_sub, map_sub, sub_eq_zero]; exact heq
  have hdvd_F : m ∣ (p₁ - p₂).map R'.subtype := (AdjoinRoot.mk_eq_zero).mp h0
  set qR := (p₁ - p₂) /ₘ mR
  set rR := (p₁ - p₂) %ₘ mR
  have hdiv_R : p₁ - p₂ = mR * qR + rR :=
    (Polynomial.modByMonic_add_div (p₁ - p₂) mR).symm.trans (add_comm _ _)
  have hr_zero : rR = 0 := by
    by_contra hr_ne
    have hlt : rR.natDegree < mR.natDegree := by
      haveI : Nontrivial R' := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
      have hdeg_lt : rR.degree < mR.degree := Polynomial.degree_modByMonic_lt (p₁ - p₂) hmR_mon
      exact Polynomial.natDegree_lt_natDegree hr_ne hdeg_lt
    have hmap_div : (p₁ - p₂).map R'.subtype = m * (qR.map R'.subtype) + rR.map R'.subtype := by
      have := congrArg (Polynomial.map R'.subtype) hdiv_R
      simpa only [Polynomial.map_add, Polynomial.map_mul, hmR_map] using this
    have hdvd_r : m ∣ rR.map R'.subtype := by
      obtain ⟨u, hu⟩ := hdvd_F
      exact ⟨u - qR.map R'.subtype, by linear_combination hu - hmap_div⟩
    have hr_map_ne : rR.map R'.subtype ≠ 0 := fun h0 =>
      hr_ne (Polynomial.map_injective R'.subtype R'.subtype_injective
        (h0.trans (Polynomial.map_zero _).symm))
    have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_map_ne
    rw [Polynomial.natDegree_map_eq_of_injective R'.subtype_injective] at hle
    omega
  have hev_sub : (p₁ - p₂).eval₂ φ' α_Ω = 0 := by
    rw [hdiv_R, hr_zero, add_zero, Polynomial.eval₂_mul, hmR_eval, zero_mul]
  rw [Polynomial.eval₂_sub, sub_eq_zero] at hev_sub
  exact hev_sub

/-- Raw subring `R'[α₀] ⊆ AdjoinRoot m` consisting of images of `R'[X]` under `AdjoinRoot.mk m`. -/
noncomputable def adjoinRootRawSubring {F' : Type*} [Field F'] (R' : Subring F')
    (m : Polynomial F') : Subring (AdjoinRoot m) :=
  ((AdjoinRoot.mk m).comp (Polynomial.mapRingHom R'.subtype)).range

/-- Well-defined ring hom `R'[α₀] →+* Ω` sending `AdjoinRoot.mk m (p.map R'.subtype)` to
`p.eval₂ φ' α_Ω`, when `m` is monic with coefficients in `R'` and `m^φ'(α_Ω) = 0`. -/
noncomputable def adjoinRootRawHom {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'} (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0) :
    adjoinRootRawSubring R' m →+* Ω where
  toFun x := (x.2.choose).eval₂ φ' α_Ω
  map_one' := by
    have hsp : AdjoinRoot.mk m (((1 : adjoinRootRawSubring R' m).2.choose).map R'.subtype) = 1 :=
      (1 : adjoinRootRawSubring R' m).2.choose_spec
    have h1 := adjoinRootRaw_eval_eq φ' hm_mon hm_R hα (p₁ := (1 : adjoinRootRawSubring R' m).2.choose) (p₂ := 1) (by
      rw [hsp, Polynomial.map_one, map_one])
    simpa using h1
  map_zero' := by
    have hsp : AdjoinRoot.mk m (((0 : adjoinRootRawSubring R' m).2.choose).map R'.subtype) = 0 :=
      (0 : adjoinRootRawSubring R' m).2.choose_spec
    have h0 := adjoinRootRaw_eval_eq φ' hm_mon hm_R hα (p₁ := (0 : adjoinRootRawSubring R' m).2.choose) (p₂ := 0) (by
      rw [hsp, Polynomial.map_zero, map_zero])
    simpa using h0
  map_mul' x y := by
    have hxy : AdjoinRoot.mk m (((x * y).2.choose).map R'.subtype) = x.1 * y.1 := (x * y).2.choose_spec
    have hx : AdjoinRoot.mk m (x.2.choose.map R'.subtype) = x.1 := x.2.choose_spec
    have hy : AdjoinRoot.mk m (y.2.choose.map R'.subtype) = y.1 := y.2.choose_spec
    have hm := adjoinRootRaw_eval_eq φ' hm_mon hm_R hα
      (p₁ := (x * y).2.choose) (p₂ := x.2.choose * y.2.choose) (by
      rw [hxy, Polynomial.map_mul, map_mul, hx, hy])
    simpa only [Polynomial.eval₂_mul] using hm
  map_add' x y := by
    have hxy : AdjoinRoot.mk m (((x + y).2.choose).map R'.subtype) = x.1 + y.1 := (x + y).2.choose_spec
    have hx : AdjoinRoot.mk m (x.2.choose.map R'.subtype) = x.1 := x.2.choose_spec
    have hy : AdjoinRoot.mk m (y.2.choose.map R'.subtype) = y.1 := y.2.choose_spec
    have ha := adjoinRootRaw_eval_eq φ' hm_mon hm_R hα
      (p₁ := (x + y).2.choose) (p₂ := x.2.choose + y.2.choose) (by
      rw [hxy, Polynomial.map_add, map_add, hx, hy])
    simpa only [Polynomial.eval₂_add] using ha

lemma adjoinRootRawHom_mk {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'} (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0)
    (p : Polynomial R') :
    adjoinRootRawHom φ' hm_mon hm_R hα
      ⟨AdjoinRoot.mk m (p.map R'.subtype), ⟨p, rfl⟩⟩ = p.eval₂ φ' α_Ω := by
  let x : adjoinRootRawSubring R' m := ⟨AdjoinRoot.mk m (p.map R'.subtype), ⟨p, rfl⟩⟩
  exact adjoinRootRaw_eval_eq φ' hm_mon hm_R hα x.2.choose_spec

/-- Localized subring `R_L ⊆ AdjoinRoot m`: fractions `a / b` with `a, b ∈ R'[α₀]` and `ψ_raw(b) ≠ 0`. -/
noncomputable def adjoinRootLocSubring {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'}
    (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0) :
    Subring (AdjoinRoot m) where
  carrier := {z : AdjoinRoot m | ∃ a b : adjoinRootRawSubring R' m,
    adjoinRootRawHom φ' hm_mon hm_R hα b ≠ 0 ∧ z * b.1 = a.1}
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  mul_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
      change (x * y) * (b₁.1 * b₂.1) = a₁.1 * a₂.1; linear_combination x * b₁.1 * h₂ + a₂.1 * h₁⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, by
      change (x + y) * (b₁.1 * b₂.1) = a₁.1 * b₂.1 + a₂.1 * b₁.1
      linear_combination b₂.1 * h₁ + b₁.1 * h₂⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by change (-x) * b.1 = -a.1; linear_combination -h⟩

/-- Specialization ring hom `ψ : adjoinRootLocSubring ... →+* Ω`. -/
noncomputable def adjoinRootLocHom {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'}
    (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0) :
    adjoinRootLocSubring φ' hm_mon hm_R hα →+* Ω := by
  classical
  let rawHom := adjoinRootRawHom φ' hm_mon hm_R hα
  have hwd : ∀ (z : AdjoinRoot m) (a₁ b₁ a₂ b₂ : adjoinRootRawSubring R' m),
      rawHom b₁ ≠ 0 → z * b₁.1 = a₁.1 →
      rawHom b₂ ≠ 0 → z * b₂.1 = a₂.1 →
      rawHom a₁ / rawHom b₁ = rawHom a₂ / rawHom b₂ := by
    intro z a₁ b₁ a₂ b₂ hb₁ h₁ hb₂ h₂
    rw [div_eq_div_iff hb₁ hb₂, ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext
    change a₁.1 * b₂.1 = a₂.1 * b₁.1
    linear_combination -b₂.1 * h₁ + b₁.1 * h₂
  refine
    { toFun := fun z => rawHom z.2.choose / rawHom z.2.choose_spec.choose
      map_one' := by
        have h := hwd 1 _ _ 1 1
          (1 : adjoinRootLocSubring φ' hm_mon hm_R hα).2.choose_spec.choose_spec.1
          (1 : adjoinRootLocSubring φ' hm_mon hm_R hα).2.choose_spec.choose_spec.2
          (by rw [map_one]; exact one_ne_zero) (by simp)
        simpa using h
      map_zero' := by
        have h := hwd 0 _ _ 0 1
          (0 : adjoinRootLocSubring φ' hm_mon hm_R hα).2.choose_spec.choose_spec.1
          (0 : adjoinRootLocSubring φ' hm_mon hm_R hα).2.choose_spec.choose_spec.2
          (by rw [map_one]; exact one_ne_zero) (by simp)
        simpa using h
      map_mul' := fun x y => by
        let ax := x.2.choose; let bx := x.2.choose_spec.choose
        let hbx := x.2.choose_spec.choose_spec.1; let hxe := x.2.choose_spec.choose_spec.2
        let ay := y.2.choose; let by_ := y.2.choose_spec.choose
        let hby := y.2.choose_spec.choose_spec.1; let hye := y.2.choose_spec.choose_spec.2
        have h := hwd (x.1 * y.1) _ _ (ax * ay) (bx * by_)
          (x * y).2.choose_spec.choose_spec.1 (x * y).2.choose_spec.choose_spec.2
          (by rw [map_mul]; exact mul_ne_zero hbx hby)
          (by change (x.1 * y.1) * (bx.1 * by_.1) = ax.1 * ay.1; linear_combination x.1 * bx.1 * hye + ay.1 * hxe)
        simpa only [map_mul, mul_div_mul_comm] using h
      map_add' := fun x y => by
        let ax := x.2.choose; let bx := x.2.choose_spec.choose
        let hbx := x.2.choose_spec.choose_spec.1; let hxe := x.2.choose_spec.choose_spec.2
        let ay := y.2.choose; let by_ := y.2.choose_spec.choose
        let hby := y.2.choose_spec.choose_spec.1; let hye := y.2.choose_spec.choose_spec.2
        have h := hwd (x.1 + y.1) _ _ (ax * by_ + ay * bx) (bx * by_)
          (x + y).2.choose_spec.choose_spec.1 (x + y).2.choose_spec.choose_spec.2
          (by rw [map_mul]; exact mul_ne_zero hbx hby)
          (by change (x.1 + y.1) * (bx.1 * by_.1) = ax.1 * by_.1 + ay.1 * bx.1
              linear_combination by_.1 * hxe + bx.1 * hye)
        rw [h, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hbx hby]
        ring }

lemma adjoinRootLocHom_of_raw {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'}
    (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0)
    (a : adjoinRootRawSubring R' m) :
    ∃ ha : a.1 ∈ adjoinRootLocSubring φ' hm_mon hm_R hα,
      adjoinRootLocHom φ' hm_mon hm_R hα ⟨a.1, ha⟩ =
        adjoinRootRawHom φ' hm_mon hm_R hα a := by
  have ha : a.1 ∈ adjoinRootLocSubring φ' hm_mon hm_R hα :=
    ⟨a, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  refine ⟨ha, ?_⟩
  let z : adjoinRootLocSubring φ' hm_mon hm_R hα := ⟨a.1, ha⟩
  change adjoinRootRawHom φ' hm_mon hm_R hα z.2.choose /
    adjoinRootRawHom φ' hm_mon hm_R hα z.2.choose_spec.choose =
    adjoinRootRawHom φ' hm_mon hm_R hα a
  have hbz := z.2.choose_spec.choose_spec.1
  have hze := z.2.choose_spec.choose_spec.2
  rw [div_eq_iff hbz, ← map_mul]
  congr 1; apply Subtype.ext
  exact hze.symm

lemma adjoinRootLocHom_mk_poly {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'}
    (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0)
    (p : Polynomial F') (hp_R : ∀ j, p.coeff j ∈ R') :
    ∃ hp : AdjoinRoot.mk m p ∈ adjoinRootLocSubring φ' hm_mon hm_R hα,
      adjoinRootLocHom φ' hm_mon hm_R hα ⟨AdjoinRoot.mk m p, hp⟩ =
        (polyMapSubring φ' p hp_R).eval α_Ω := by
  let pR := liftPolyToSubring p hp_R
  have hpR_map : pR.map R'.subtype = p := liftPolyToSubring_map p hp_R
  have hpR_eval : pR.eval₂ φ' α_Ω = (polyMapSubring φ' p hp_R).eval α_Ω :=
    liftPolyToSubring_eval₂ φ' p hp_R α_Ω
  obtain ⟨ha, ha_eq⟩ := adjoinRootLocHom_of_raw φ' hm_mon hm_R hα
    ⟨AdjoinRoot.mk m (pR.map R'.subtype), ⟨pR, rfl⟩⟩
  have hmk := adjoinRootRawHom_mk φ' hm_mon hm_R hα pR
  have htotal : adjoinRootLocHom φ' hm_mon hm_R hα ⟨AdjoinRoot.mk m (pR.map R'.subtype), ha⟩ =
      (polyMapSubring φ' p hp_R).eval α_Ω := ha_eq.trans (hmk.trans hpR_eval)
  refine ⟨hpR_map ▸ ha, ?_⟩
  convert htotal using 2
  exact Subtype.ext (congrArg (AdjoinRoot.mk m) hpR_map.symm)

lemma adjoinRootLocHom_of_base {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'}
    (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0)
    (c : F') (hc : c ∈ R') :
    ∃ hcL : AdjoinRoot.of m c ∈ adjoinRootLocSubring φ' hm_mon hm_R hα,
      adjoinRootLocHom φ' hm_mon hm_R hα ⟨AdjoinRoot.of m c, hcL⟩ = φ' ⟨c, hc⟩ := by
  have hp_R : ∀ j, (Polynomial.C c).coeff j ∈ R' := by
    intro j; by_cases hj : j = 0
    · subst hj; simpa using hc
    · rw [Polynomial.coeff_C_ne_zero hj]; exact R'.zero_mem
  obtain ⟨hp, hp_eq⟩ := adjoinRootLocHom_mk_poly φ' hm_mon hm_R hα (Polynomial.C c) hp_R
  have hmkC : AdjoinRoot.mk m (Polynomial.C c) = AdjoinRoot.of m c := AdjoinRoot.mk_C c
  refine ⟨hmkC ▸ hp, ?_⟩
  have hC : polyMapSubring φ' (Polynomial.C c) hp_R = Polynomial.C (φ' ⟨c, hc⟩) := by
    ext j; rw [polyMapSubring_coeff]
    by_cases hj : j = 0
    · subst hj; simp
    · have h0 : (⟨(Polynomial.C c).coeff j, hp_R j⟩ : R') = 0 := Subtype.ext (Polynomial.coeff_C_ne_zero hj)
      rw [h0, map_zero, Polynomial.coeff_C_ne_zero hj]
  have h1 : adjoinRootLocHom φ' hm_mon hm_R hα ⟨AdjoinRoot.of m c, hmkC ▸ hp⟩ =
      adjoinRootLocHom φ' hm_mon hm_R hα ⟨AdjoinRoot.mk m (Polynomial.C c), hp⟩ := by
    congr 1
  rw [h1, hp_eq, hC, Polynomial.eval_C]

lemma adjoinRootLocHom_inv_mem {F' Ω : Type*} [Field F'] [Field Ω] {R' : Subring F'}
    (φ' : R' →+* Ω) {m : Polynomial F'} [Fact (Irreducible m)]
    (hm_mon : m.Monic) (hm_R : ∀ j, m.coeff j ∈ R')
    {α_Ω : Ω} (hα : (polyMapSubring φ' m hm_R).eval α_Ω = 0)
    {z : AdjoinRoot m} (hz : z ∈ adjoinRootLocSubring φ' hm_mon hm_R hα)
    (hψ_ne : adjoinRootLocHom φ' hm_mon hm_R hα ⟨z, hz⟩ ≠ 0) :
    ∃ hz' : z⁻¹ ∈ adjoinRootLocSubring φ' hm_mon hm_R hα,
      adjoinRootLocHom φ' hm_mon hm_R hα ⟨z⁻¹, hz'⟩ =
        (adjoinRootLocHom φ' hm_mon hm_R hα ⟨z, hz⟩)⁻¹ := by
  let a := hz.choose
  let b := hz.choose_spec.choose
  have hb_ne : adjoinRootRawHom φ' hm_mon hm_R hα b ≠ 0 := hz.choose_spec.choose_spec.1
  have hz_eq : z * b.1 = a.1 := hz.choose_spec.choose_spec.2
  have ha_ne : adjoinRootRawHom φ' hm_mon hm_R hα a ≠ 0 := by
    intro h0
    apply hψ_ne
    change adjoinRootRawHom φ' hm_mon hm_R hα a / adjoinRootRawHom φ' hm_mon hm_R hα b = 0
    rw [h0, zero_div]
  have hz_ne : z ≠ 0 := by
    intro h0; apply hψ_ne
    have hsub : (⟨z, hz⟩ : adjoinRootLocSubring φ' hm_mon hm_R hα) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  have hz'_mem : z⁻¹ ∈ adjoinRootLocSubring φ' hm_mon hm_R hα :=
    ⟨b, a, ha_ne, by rw [← hz_eq, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]⟩
  refine ⟨hz'_mem, ?_⟩
  have h1 : adjoinRootLocHom φ' hm_mon hm_R hα ⟨z, hz⟩ *
      adjoinRootLocHom φ' hm_mon hm_R hα ⟨z⁻¹, hz'_mem⟩ = 1 := by
    rw [← map_mul]
    have hsub : (⟨z, hz⟩ : adjoinRootLocSubring φ' hm_mon hm_R hα) * ⟨z⁻¹, hz'_mem⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ hz_ne)
    rw [hsub, map_one]
  exact eq_inv_of_mul_eq_one_right h1

/-! ## Section 3: `FmonK` Scaling & `deg D ≤ dFmon` -/

/-- Exact scaling relation for `FmonK` built from `Fbiv = rfClearDenom K' covTrim`:
`(FmonK.map (polyToRF F')).comp (C (polyToRF F' D) * X) = C ((polyToRF F' D)^df) * f`,
and `deg(D) ≤ dFmon` when `f` is irreducible of degree `≥ 2`. -/
lemma fmonK_scale_and_degD {α : Type} {K' : CompField α} {F' : Type} [Field F']
    (M' : CompFieldModel K' F') {coverPoly : Poly (RatFuncPoly α)}
    (hcov_v : (ratFuncModel M').PolyValid coverPoly)
    (hcov_mon : ((ratFuncModel M').polyToF coverPoly).Monic)
    (hcov_irred : Irreducible ((ratFuncModel M').polyToF coverPoly))
    (hcov_deg2 : 2 ≤ ((ratFuncModel M').polyToF coverPoly).natDegree) :
    let covTrim := polyTrim (ratFuncField K') coverPoly
    let df := polyDeg (ratFuncField K') covTrim
    let Fbiv := rfClearDenom K' covTrim
    let D := Fbiv.getLastD (polyOne K')
    let FmonK : Poly (Poly α) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
    let dFmon := FmonK.foldl (fun acc c => max acc (polyDeg K' c)) 1
    df = ((ratFuncModel M').polyToF coverPoly).natDegree ∧
    M'.BivValid Fbiv ∧
    M'.PolyValid D ∧ M'.polyToF D ≠ 0 ∧
    M'.BivValid FmonK ∧ (M'.bivToF FmonK).Monic ∧ (M'.bivToF FmonK).natDegree = df ∧
    ((M'.bivToF FmonK).map (polyToRF F')).comp (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X) =
      Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * (ratFuncModel M').polyToF coverPoly ∧
    (M'.polyToF D).natDegree ≤ dFmon ∧
    (∀ j, ((M'.bivToF FmonK).coeff j).natDegree ≤ dFmon) := by
  let RF := ratFuncField K'
  let MF := ratFuncModel M'
  let covTrim := polyTrim RF coverPoly
  let df := polyDeg RF covTrim
  let Fbiv := rfClearDenom K' covTrim
  let D := Fbiv.getLastD (polyOne K')
  let FmonK : Poly (Poly α) :=
    (Fbiv.zipIdx).map fun (c, j) =>
      if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
  let dFmon := FmonK.foldl (fun acc c => max acc (polyDeg K' c)) 1
  have htrim_v : MF.PolyValid covTrim := MF.polyValid_trim hcov_v
  have htrim_eq : MF.polyToF covTrim = MF.polyToF coverPoly := MF.polyToF_trim hcov_v
  have htrim_ne : MF.polyToF covTrim ≠ 0 := htrim_eq.symm ▸ hcov_mon.ne_zero
  have hdf_eq : df = (MF.polyToF coverPoly).natDegree := by
    rw [← htrim_eq]
    exact polyDeg_eq_natDegree' MF htrim_v htrim_ne
  have htrim_len : covTrim.length = df + 1 := by
    have h1 := polyTrim_length_eq_natDegree_add_one_gen MF hcov_v hcov_mon.ne_zero
    rw [← hdf_eq] at h1; exact h1
  obtain ⟨hFbiv_v, hFbiv_len_eq, D_clear, hD_clear_ne, hFbiv_map⟩ := rfClearDenom_spec M' htrim_v
  have hFbiv_len : Fbiv.length = df + 1 := by rw [hFbiv_len_eq, htrim_len]
  have hD_clear_rf_ne : polyToRF F' D_clear ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_clear_ne
  have hFbiv_deg : (M'.bivToF Fbiv).natDegree = df := by
    have h1 : ((M'.bivToF Fbiv).map (polyToRF F')).natDegree = df := by
      rw [hFbiv_map, Polynomial.natDegree_C_mul hD_clear_rf_ne, htrim_eq, ← hdf_eq]
    rwa [Polynomial.natDegree_map_eq_of_injective polyToRF_injective] at h1
  have hFbiv_ne : Fbiv ≠ [] := by intro h; rw [h] at hFbiv_len; simp at hFbiv_len
  have hD_eq_getLast : D = Fbiv.getLast hFbiv_ne := by
    have haux : ∀ (tl : Poly (Poly α)) (a : Poly α),
        (a :: tl).getLastD (polyOne K') = (a :: tl).getLast (List.cons_ne_nil a tl) := by
      intro tl
      induction tl with
      | nil => intro a; rfl
      | cons b tl' ih => intro a; exact ih b
    change Fbiv.getLastD (polyOne K') = Fbiv.getLast hFbiv_ne
    match h : Fbiv, hFbiv_ne with
    | a :: tl, _ => exact haux tl a
  have hD_v : M'.PolyValid D := by
    rw [hD_eq_getLast]; exact hFbiv_v _ (List.getLast_mem hFbiv_ne)
  have hD_eq_Dclear : M'.polyToF D = D_clear := by
    have hD_lc : M'.polyToF D = (M'.bivToF Fbiv).coeff df := by
      rw [bivToF_coeff_getD' M' Fbiv df, hD_eq_getLast, List.getLast_eq_getElem]
      have hlt : df < Fbiv.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      congr 2; omega
    have hlc_rf := congrArg (fun p : Polynomial (RatFunc F') => p.coeff df) hFbiv_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, htrim_eq] at hlc_rf
    have hmon_c : (MF.polyToF coverPoly).coeff df = 1 := by
      rw [hdf_eq]; exact hcov_mon.leadingCoeff
    rw [hmon_c, mul_one, ← hD_lc] at hlc_rf
    exact polyToRF_injective hlc_rf
  have hD_ne : M'.polyToF D ≠ 0 := hD_eq_Dclear.symm ▸ hD_clear_ne
  have hdf1 : 1 ≤ df := by
    rw [hdf_eq]
    exact le_trans (by decide : 1 ≤ 2) hcov_deg2
  obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_coeff⟩ :=
    buildFmonK_rf_spec M' hFbiv_v hdf1 hFbiv_len rfl
  have hscale : ((M'.bivToF FmonK).map (polyToRF F')).comp
      (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X) =
      Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ df) * MF.polyToF coverPoly := by
    ext j
    rw [Polynomial.coeff_C_mul]
    have hcomp_coeff : ∀ (P : Polynomial (RatFunc F')) (c : RatFunc F') (k : ℕ),
        (P.comp (Polynomial.C c * Polynomial.X)).coeff k = P.coeff k * c ^ k := by
      intro P c k
      rw [Polynomial.comp_eq_sum_left]
      simp only [Polynomial.sum_def, mul_pow, ← Polynomial.C_pow]
      change Polynomial.lcoeff (RatFunc F') k _ = _
      rw [map_sum]
      by_cases hk : k ∈ P.support
      · rw [Finset.sum_eq_single k]
        · change (Polynomial.C (P.coeff k) * (Polynomial.C (c ^ k) * Polynomial.X ^ k)).coeff k = _
          rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
          simp
        · intro l _ hlk
          change (Polynomial.C (P.coeff l) * (Polynomial.C (c ^ l) * Polynomial.X ^ l)).coeff k = 0
          rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
          simp [Ne.symm hlk]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero (fun l hl => by
            have hlk : l ≠ k := fun h => hk (h ▸ hl)
            change (Polynomial.C (P.coeff l) * (Polynomial.C (c ^ l) * Polynomial.X ^ l)).coeff k = 0
            rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
            simp [Ne.symm hlk])]
        rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
    rw [hcomp_coeff, Polynomial.coeff_map]
    by_cases hj_lt : j < df
    · have hcj := hFmonK_coeff j
      simp only [show j ≠ df by omega, ↓reduceIte, hj_lt] at hcj
      rw [hcj]
      have h1 := congrArg (fun p : Polynomial (RatFunc F') => p.coeff j) hFbiv_map
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, htrim_eq, ← hD_eq_Dclear] at h1
      rw [map_mul, map_pow, h1]
      have hexp : df - 1 - j + j + 1 = df := by omega
      calc polyToRF F' (M'.polyToF D) * (MF.polyToF coverPoly).coeff j *
            polyToRF F' (M'.polyToF D) ^ (df - 1 - j) * polyToRF F' (M'.polyToF D) ^ j
          = polyToRF F' (M'.polyToF D) ^ (df - 1 - j + j + 1) * (MF.polyToF coverPoly).coeff j := by ring
        _ = polyToRF F' (M'.polyToF D) ^ df * (MF.polyToF coverPoly).coeff j := by rw [hexp]
    · by_cases hj_eq : j = df
      · subst hj_eq
        have hlc_fmon : (M'.bivToF FmonK).coeff df = 1 := by
          rw [← hFmonK_deg]; exact hFmonK_mon.leadingCoeff
        have hlc_cov : (MF.polyToF coverPoly).coeff df = 1 := by
          rw [hdf_eq]; exact hcov_mon.leadingCoeff
        rw [hlc_fmon, hlc_cov, map_one, one_mul, mul_one]
      · have hj_gt : df < j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hFmonK_deg]; exact hj_gt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← hdf_eq]; exact hj_gt),
            map_zero, zero_mul, mul_zero]
  have hdFmon_coeff : ∀ j, ((M'.bivToF FmonK).coeff j).natDegree ≤ dFmon := by
    have hfold : ∀ (ls : List (Poly α)) (init : ℕ),
        init ≤ ls.foldl (fun acc c => max acc (polyDeg K' c)) init ∧
        ∀ c ∈ ls, polyDeg K' c ≤ ls.foldl (fun acc c => max acc (polyDeg K' c)) init := by
      intro ls
      induction ls with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a tl ih =>
          intro init
          obtain ⟨h1, h2⟩ := ih (max init (polyDeg K' a))
          refine ⟨le_trans (le_max_left _ _) h1, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact le_trans (le_max_right _ _) h1
          · exact h2 c hc'
    intro j
    by_cases hj : j < FmonK.length
    · rw [bivToF_coeff_getD' M' FmonK j]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hmem : FmonK[j] ∈ FmonK := List.getElem_mem hj
      exact le_trans (polyDeg_le_of_valid M' (hFmonK_v _ hmem)) ((hfold FmonK 1).2 _ hmem)
    · rw [bivToF_coeff_getD' M' FmonK j]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none,
        CompFieldModel.polyToF, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hdegD_le : (M'.polyToF D).natDegree ≤ dFmon := by
    have hc0_ne : (MF.polyToF coverPoly).coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : Polynomial.X ∣ MF.polyToF coverPoly := Polynomial.X_dvd_iff.mpr h0
      rcases hcov_irred.dvd_iff.mp hX_dvd with hunit | hassoc
      · exact Polynomial.not_isUnit_X hunit
      · obtain ⟨u, hu⟩ := hassoc
        have hu_ne : (u : Polynomial (RatFunc F')) ≠ 0 := u.ne_zero
        have hdeg1 := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hcov_mon.ne_zero hu_ne, Polynomial.natDegree_X,
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at hdeg1
        have h2 : 2 ≤ (MF.polyToF coverPoly).natDegree := hcov_deg2
        rw [hdeg1] at h2
        omega
    have hFbiv0_ne : (M'.bivToF Fbiv).coeff 0 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial (RatFunc F') => p.coeff 0) hFbiv_map
      rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul, htrim_eq] at h1
      exact mul_ne_zero hD_clear_rf_ne hc0_ne h1.symm
    have h0_eq : (M'.bivToF FmonK).coeff 0 = (M'.bivToF Fbiv).coeff 0 * (M'.polyToF D) ^ (df - 1) := by
      have h0 := hFmonK_coeff 0
      simp only [show (0 : ℕ) ≠ df by omega, show (0 : ℕ) < df by omega, ↓reduceIte, Nat.sub_zero] at h0
      exact h0
    have hdeg0 : ((M'.bivToF FmonK).coeff 0).natDegree =
        ((M'.bivToF Fbiv).coeff 0).natDegree + (df - 1) * (M'.polyToF D).natDegree := by
      rw [h0_eq, Polynomial.natDegree_mul hFbiv0_ne (pow_ne_zero _ hD_ne), Polynomial.natDegree_pow]
    have hle := hdFmon_coeff 0
    have hdf2' : 2 ≤ df := by rw [hdf_eq]; exact hcov_deg2
    have h1 : (M'.polyToF D).natDegree ≤ (df - 1) * (M'.polyToF D).natDegree :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact ⟨hdf_eq, hFbiv_v, hD_v, hD_ne, hFmonK_v, hFmonK_mon, hFmonK_deg, hscale, hdegD_le, hdFmon_coeff⟩

/-! ## Section 4: `cGal` Clearing and `hasWtLe` for Chebotarev -/

/-- Foldl product helper for `cGal`: `D ^ df` divides `cGal`, and for every `rf ∈ γ ∈ galElems`,
`D ^ df * rf.den` divides `cGal`. -/
lemma cGal_divisibility {α : Type} {K' : CompField α} {F' : Type} [Field F']
    (M' : CompFieldModel K' F') (D : Poly α) (df : ℕ) (hD_v : M'.PolyValid D) (hD_ne : M'.polyToF D ≠ 0)
    (galElems : List (Poly (RatFuncPoly α)))
    (hgal_v : ∀ γ ∈ galElems, (ratFuncModel M').PolyValid γ) :
    let cGal : Poly α :=
      galElems.foldl (fun acc γ =>
        γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
    M'.PolyValid cGal ∧ M'.polyToF cGal ≠ 0 ∧
    (M'.polyToF D) ^ df ∣ M'.polyToF cGal ∧
    ∀ γ ∈ galElems, ∀ rf ∈ γ, (M'.polyToF D) ^ df * M'.polyToF rf.den ∣ M'.polyToF cGal := by
  have hinner : ∀ (γ : Poly (RatFuncPoly α)) (acc : Poly α),
      (ratFuncModel M').PolyValid γ → M'.PolyValid acc → M'.polyToF acc ≠ 0 →
      (M'.polyToF D) ^ df ∣ M'.polyToF acc →
      let res := γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc
      M'.PolyValid res ∧ M'.polyToF res ≠ 0 ∧ M'.polyToF acc ∣ M'.polyToF res ∧
      ∀ rf ∈ γ, (M'.polyToF D) ^ df * M'.polyToF rf.den ∣ M'.polyToF res := by
    intro γ
    induction γ with
    | nil =>
        intro acc _ hacc_v hacc_ne _
        exact ⟨hacc_v, hacc_ne, dvd_refl _, fun _ h => by simp at h⟩
    | cons rf tl ih =>
        intro acc hγ_v hacc_v hacc_ne hD_acc
        have hrf_v := hγ_v rf (List.mem_cons_self ..)
        have hmul_v := M'.polyValid_mul hacc_v hrf_v.2.1
        have hmul_eq := M'.polyToF_mul hacc_v hrf_v.2.1
        have hmul_ne : M'.polyToF (polyMul K' acc rf.den) ≠ 0 := by
          rw [hmul_eq]; exact mul_ne_zero hacc_ne hrf_v.2.2
        have hD_mul : (M'.polyToF D) ^ df ∣ M'.polyToF (polyMul K' acc rf.den) := by
          rw [hmul_eq]; exact dvd_mul_of_dvd_left hD_acc _
        obtain ⟨hr_v, hr_ne, hr_dvd, hr_all⟩ :=
          ih (polyMul K' acc rf.den) (fun x hx => hγ_v x (List.mem_cons_of_mem _ hx)) hmul_v hmul_ne hD_mul
        refine ⟨hr_v, hr_ne, dvd_trans ⟨M'.polyToF rf.den, hmul_eq⟩ hr_dvd, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · have h1 : (M'.polyToF D) ^ df * M'.polyToF x.den ∣ M'.polyToF (polyMul K' acc x.den) := by
            rw [hmul_eq]; exact mul_dvd_mul_right hD_acc _
          exact dvd_trans h1 hr_dvd
        · exact hr_all x hx'
  have houter : ∀ (gs : List (Poly (RatFuncPoly α))) (acc : Poly α),
      (∀ γ ∈ gs, (ratFuncModel M').PolyValid γ) → M'.PolyValid acc → M'.polyToF acc ≠ 0 →
      (M'.polyToF D) ^ df ∣ M'.polyToF acc →
      let res := gs.foldl (fun acc γ => γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) acc
      M'.PolyValid res ∧ M'.polyToF res ≠ 0 ∧ M'.polyToF acc ∣ M'.polyToF res ∧
      ∀ γ ∈ gs, ∀ rf ∈ γ, (M'.polyToF D) ^ df * M'.polyToF rf.den ∣ M'.polyToF res := by
    intro gs
    induction gs with
    | nil =>
        intro acc _ hacc_v hacc_ne _
        exact ⟨hacc_v, hacc_ne, dvd_refl _, fun _ h => by simp at h⟩
    | cons γ tl ih =>
        intro acc hgs_v hacc_v hacc_ne hD_acc
        have hγ_v := hgs_v γ (List.mem_cons_self ..)
        obtain ⟨h1_v, h1_ne, h1_dvd, h1_all⟩ := hinner γ acc hγ_v hacc_v hacc_ne hD_acc
        obtain ⟨h2_v, h2_ne, h2_dvd, h2_all⟩ :=
          ih _ (fun g hg => hgs_v g (List.mem_cons_of_mem _ hg)) h1_v h1_ne (dvd_trans hD_acc h1_dvd)
        refine ⟨h2_v, h2_ne, dvd_trans h1_dvd h2_dvd, fun g hg rf hrf => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact dvd_trans (h1_all rf hrf) h2_dvd
        · exact h2_all g hg' rf hrf
  obtain ⟨hpow_v, hpow_eq⟩ := polyPow_spec M' hD_v df
  have hpow_ne : M'.polyToF (polyPow K' D df) ≠ 0 := by rw [hpow_eq]; exact pow_ne_zero df hD_ne
  obtain ⟨hc_v, hc_ne, hc_dvd, hc_all⟩ :=
    houter galElems (polyPow K' D df) hgal_v hpow_v hpow_ne (hpow_eq ▸ dvd_refl _)
  exact ⟨hc_v, hc_ne, hpow_eq ▸ hc_dvd, hc_all⟩

/-- Degree bound for `maxGalNum`: every `rf.num` in every `γ ∈ galElems` has
`(M'.polyToF rf.num).natDegree ≤ maxGalNum`. -/
lemma maxGalNum_bound {α : Type} {K' : CompField α} {F' : Type} [Field F']
    (M' : CompFieldModel K' F') (galElems : List (Poly (RatFuncPoly α)))
    (hgal_v : ∀ γ ∈ galElems, (ratFuncModel M').PolyValid γ) :
    let maxGalNum := galElems.foldl (fun acc γ =>
      max acc (γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) 0
    ∀ γ ∈ galElems, ∀ rf ∈ γ, (M'.polyToF rf.num).natDegree ≤ maxGalNum := by
  have hinner : ∀ (γ : Poly (RatFuncPoly α)) (init : ℕ),
      init ≤ γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) init ∧
      ∀ rf ∈ γ, polyDeg K' rf.num ≤ γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) init := by
    intro γ
    induction γ with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons rf tl ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (max init (polyDeg K' rf.num))
        refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 x hx'
  have houter : ∀ (gs : List (Poly (RatFuncPoly α))) (init : ℕ),
      init ≤ gs.foldl (fun acc γ => max acc (γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) init ∧
      ∀ γ ∈ gs, ∀ rf ∈ γ,
        polyDeg K' rf.num ≤
          gs.foldl (fun acc γ => max acc (γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0)) init := by
    intro gs
    induction gs with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons γ tl ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (max init (γ.foldl (fun a2 rf => max a2 (polyDeg K' rf.num)) 0))
        refine ⟨le_trans (le_max_left _ _) h1, fun g hg rf hrf => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact le_trans ((hinner g 0).2 rf hrf) (le_trans (le_max_right _ _) h1)
        · exact h2 g hg' rf hrf
  dsimp only
  intro γ hγ rf hrf
  exact le_trans (polyDeg_le_of_valid M' ((hgal_v γ hγ rf hrf).1)) ((houter galElems 0).2 γ hγ rf hrf)

/-- Given a Galois element `γ` over `K` (represented as a list of `(num_K, den_K)` pairs with
`D_K ^ df * den_K ∣ cGal_K`, `deg(D_K) ≤ dG`, `deg(num_K) ≤ maxGalNum`, `γ.length ≤ df`),
constructs the bivariate polynomial `P ∈ K[X][W]` with:
1. `hasWtLe dG P (cGal_K.natDegree + maxGalNum + df * dG + 1)`
2. For all `a : K` with `cGal_K.eval a ≠ 0` and `D_K.eval a ≠ 0`, and all `w : K̄`,
   `evalXY P (iK a) w / iK (cGal_K.eval a) =
     iK (D_K.eval a) * ∑ j < γ.length, (iK (num_j.eval a) / iK (den_j.eval a)) * (w / iK (D_K.eval a))^j`. -/
lemma buildPgal_over_K {K : Type*} [Field K]
    (D_K cGal_K : Polynomial K) (df dG maxGalNum : ℕ)
    (hD_ne : D_K ≠ 0) (hcGal_ne : cGal_K ≠ 0)
    (hdG_D : D_K.natDegree ≤ dG)
    (γ_K : List (Polynomial K × Polynomial K))
    (hγ_len : γ_K.length ≤ df)
    (hγ_dvd : ∀ p ∈ γ_K, D_K ^ df * p.2 ∣ cGal_K)
    (hγ_num_deg : ∀ p ∈ γ_K, p.1.natDegree ≤ maxGalNum) :
    ∃ P : Polynomial (Polynomial K),
      hasWtLe dG P (cGal_K.natDegree + maxGalNum + df * dG + 1) ∧
      ∀ (a : K) (w : AlgebraicClosure K),
        cGal_K.eval a ≠ 0 → D_K.eval a ≠ 0 →
        let iK : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
        evalXY P (iK a) w / iK (cGal_K.eval a) =
          iK (D_K.eval a) *
            ∑ j ∈ Finset.range γ_K.length,
              (iK ((γ_K.getD j (0, 1)).1.eval a) / iK ((γ_K.getD j (0, 1)).2.eval a)) *
                (w / iK (D_K.eval a)) ^ j := by
  classical
  let coeffP (j : ℕ) : Polynomial K :=
    if hj : j < γ_K.length then
      let p := γ_K[j]
      let r := (hγ_dvd p (List.getElem_mem hj)).choose
      p.1 * r * D_K ^ (df + 1 - j)
    else 0
  let P : Polynomial (Polynomial K) :=
    ∑ j ∈ Finset.range γ_K.length, Polynomial.monomial j (coeffP j)
  have hP_coeff : ∀ j, P.coeff j = coeffP j := by
    intro j
    dsimp only [P]
    change Polynomial.lcoeff (Polynomial K) j _ = _
    rw [map_sum]
    by_cases hj : j < γ_K.length
    · rw [Finset.sum_eq_single j]
      · change (Polynomial.monomial j (coeffP j)).coeff j = coeffP j
        rw [Polynomial.coeff_monomial_same]
      · intro k _ hkj
        change (Polynomial.monomial k (coeffP k)).coeff j = 0
        simp [Polynomial.coeff_monomial, hkj]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero (fun k hk => by
          have := Finset.mem_range.mp hk
          change (Polynomial.monomial k (coeffP k)).coeff j = 0
          simp [Polynomial.coeff_monomial, show k ≠ j by omega])]
      simp [coeffP, hj]
  refine ⟨P, ?_, ?_⟩
  · intro j hj_ne
    rw [hP_coeff j] at hj_ne ⊢
    by_cases hj : j < γ_K.length
    · simp only [coeffP, hj, ↓reduceDIte] at hj_ne ⊢
      let p := γ_K[j]
      let r := (hγ_dvd p (List.getElem_mem hj)).choose
      have hr_eq : cGal_K = D_K ^ df * p.2 * r := (hγ_dvd p (List.getElem_mem hj)).choose_spec
      have hr_ne : r ≠ 0 := fun h0 => hcGal_ne (by rw [hr_eq, h0, mul_zero])
      have hp2_ne : p.2 ≠ 0 := fun h0 => hcGal_ne (by rw [hr_eq, h0, mul_zero, zero_mul])
      have hdeg_cGal : cGal_K.natDegree = df * D_K.natDegree + p.2.natDegree + r.natDegree := by
        rw [hr_eq, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero df hD_ne) hp2_ne) hr_ne,
            Polynomial.natDegree_mul (pow_ne_zero df hD_ne) hp2_ne, Polynomial.natDegree_pow]
      have hdeg_num : p.1.natDegree ≤ maxGalNum := hγ_num_deg p (List.getElem_mem hj)
      have hdeg_P : (p.1 * r * D_K ^ (df + 1 - j)).natDegree ≤
          p.1.natDegree + r.natDegree + (df + 1 - j) * D_K.natDegree := by
        calc (p.1 * r * D_K ^ (df + 1 - j)).natDegree
            ≤ (p.1 * r).natDegree + (D_K ^ (df + 1 - j)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (p.1.natDegree + r.natDegree) + (df + 1 - j) * D_K.natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      have hmul_le : (df + 1 - j) * D_K.natDegree + j * dG ≤ df * D_K.natDegree + df * dG := by
        have h1 : (df + 1 - j) * D_K.natDegree + j * D_K.natDegree = (df + 1) * D_K.natDegree := by
          rw [← Nat.add_mul]; congr 1; omega
        have h2 : j * D_K.natDegree ≤ j * dG := Nat.mul_le_mul_left j hdG_D
        have h3 : (j + 1) * dG ≤ df * dG := Nat.mul_le_mul_right dG (by omega)
        have h4 : (df + 1) * D_K.natDegree = df * D_K.natDegree + D_K.natDegree := by ring
        have h5 : (j + 1) * dG = j * dG + dG := by ring
        omega
      change (p.1 * r * D_K ^ (df + 1 - j)).natDegree + j * dG ≤ _
      omega
    · simp only [coeffP, hj, ↓reduceDIte] at hj_ne
      exact absurd rfl hj_ne
  · intro a w hcGal_a hD_a
    let iK : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    have hcGal_iK : iK (cGal_K.eval a) ≠ 0 := mt (fun h => iK.injective (h.trans (map_zero iK).symm)) hcGal_a
    have hD_iK : iK (D_K.eval a) ≠ 0 := mt (fun h => iK.injective (h.trans (map_zero iK).symm)) hD_a
    dsimp only [P, evalXY]
    change (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom iK (iK a)) w)
      (∑ j ∈ Finset.range γ_K.length, Polynomial.monomial j (coeffP j)) / iK (cGal_K.eval a) = _
    rw [map_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj_mem
    have hj : j < γ_K.length := Finset.mem_range.mp hj_mem
    change Polynomial.eval₂ (Polynomial.eval₂RingHom iK (iK a)) w (Polynomial.monomial j (coeffP j)) / _ = _
    rw [Polynomial.eval₂_monomial]
    simp only [coeffP, hj, ↓reduceDIte]
    let p := γ_K[j]
    let r := (hγ_dvd p (List.getElem_mem hj)).choose
    have hr_eq : cGal_K = D_K ^ df * p.2 * r := (hγ_dvd p (List.getElem_mem hj)).choose_spec
    have hgetD : γ_K.getD j (0, 1) = p := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; rfl
    rw [hgetD]
    have hev_cGal : cGal_K.eval a = D_K.eval a ^ df * p.2.eval a * r.eval a := by
      have := congrArg (Polynomial.eval a) hr_eq
      simpa only [Polynomial.eval_mul, Polynomial.eval_pow] using this
    have hp2_a : p.2.eval a ≠ 0 := fun h0 => hcGal_a (by rw [hev_cGal, h0, mul_zero, zero_mul])
    have hr_a : r.eval a ≠ 0 := fun h0 => hcGal_a (by rw [hev_cGal, h0, mul_zero])
    have hp2_iK : iK (p.2.eval a) ≠ 0 := mt (fun h => iK.injective (h.trans (map_zero iK).symm)) hp2_a
    have hr_iK : iK (r.eval a) ≠ 0 := mt (fun h => iK.injective (h.trans (map_zero iK).symm)) hr_a
    have hev_eval2 : ∀ q : Polynomial K,
        Polynomial.eval₂RingHom iK (iK a) q = iK (q.eval a) := by
      intro q
      change Polynomial.eval₂ iK (iK a) q = iK (q.eval a)
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add, ih₁, ih₂]
      | monomial k c => simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    rw [hev_eval2, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        map_mul, map_mul, map_pow, hev_cGal, map_mul, map_mul, map_pow, div_pow]
    have hpow_eq : iK (D_K.eval a) ^ (df + 1 - j) * iK (D_K.eval a) ^ j =
        iK (D_K.eval a) * iK (D_K.eval a) ^ df := by
      rw [← pow_add, show df + 1 - j + j = df + 1 by omega, pow_succ']
    have hD_pow : iK (D_K.eval a) ^ j ≠ 0 := pow_ne_zero j hD_iK
    have hD_df : iK (D_K.eval a) ^ df ≠ 0 := pow_ne_zero df hD_iK
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hD_df hp2_iK) hr_iK)]
    calc iK (p.1.eval a) * iK (r.eval a) * iK (D_K.eval a) ^ (df + 1 - j) * w ^ j
        = iK (p.1.eval a) * iK (r.eval a) * w ^ j *
            (iK (D_K.eval a) ^ (df + 1 - j) * iK (D_K.eval a) ^ j) / iK (D_K.eval a) ^ j := by
          field_simp [hD_pow]
      _ = iK (p.1.eval a) * iK (r.eval a) * w ^ j *
            (iK (D_K.eval a) * iK (D_K.eval a) ^ df) / iK (D_K.eval a) ^ j := by
          rw [hpow_eq]
      _ = iK (D_K.eval a) * (iK (p.1.eval a) / iK (p.2.eval a) * (w ^ j / iK (D_K.eval a) ^ j)) *
            (iK (D_K.eval a) ^ df * iK (p.2.eval a) * iK (r.eval a)) := by
          field_simp [hD_iK, hD_pow, hD_df, hp2_iK, hr_iK]

end FODecide.FinFields
