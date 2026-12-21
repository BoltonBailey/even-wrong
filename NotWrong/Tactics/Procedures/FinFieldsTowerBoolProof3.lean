/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerBoolProof2

/-!
# Boolean Stratification Correctness (Part 3): `combineSameTowerFuel`, `intersectTowerStrata`, `and`/`or`

Proves:
1. `polyLcm_sep_dvd`: separable lcm of two separable polynomials is valid, nonzero, separable, and
   divisible by both.
2. `combineSameTowerFuel_spec`: combining two strata `st₁, st₂` on a common sub-tower `B`.
3. `intersectTowerStrata_spec` & `combineTowerStrat_modelsCov` (`towerAndStrat_modelsCov`,
   `towerOrStrat_modelsCov`).
-/

@[expose] public section

namespace FODecide.FinFields

private lemma foldl_max_le {α : Type} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => by simp at h⟩
  | cons a rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'

private lemma concatWithH_height_le {α : Type} (xs : List (ℕ × List α)) :
    ∀ x ∈ xs, x.1 ≤ (concatWithH xs).1 := by
  simpa [concatWithH] using (foldl_max_le (Prod.fst : ℕ × List α → ℕ) xs 1).2

/-! ## Section 1: Separable LCM and Cover Pullback Helpers -/

/-- The separable lcm `f₁ * (f₂ / gcd(f₁, f₂))` of two nonzero separable polynomials is valid,
nonzero, separable, and divisible by both `f₁` and `f₂`. -/
lemma polyLcm_sep_dvd {α : Type} {K : CompField α} {F : Type} [Field F]
    (M : CompFieldModel K F) {f₁ f₂ : Poly α}
    (hf₁_v : M.PolyValid f₁) (hf₂_v : M.PolyValid f₂)
    (hf₁_ne : M.polyToF f₁ ≠ 0) (hf₂_ne : M.polyToF f₂ ≠ 0)
    (hf₁_sep : (M.polyToF f₁).Separable) (hf₂_sep : (M.polyToF f₂).Separable) :
    let prodF := polyMul K f₁ (polyDiv K f₂ (polyGcd K f₁ f₂))
    M.PolyValid prodF ∧ M.polyToF prodF ≠ 0 ∧ (M.polyToF prodF).Separable ∧
    M.polyToF f₁ ∣ M.polyToF prodF ∧ M.polyToF f₂ ∣ M.polyToF prodF := by
  intro prodF
  let g := polyGcd K f₁ f₂
  obtain ⟨hg_v, hg_dvd1, hg_dvd2, hg_univ, _⟩ := M.polyGcd_spec hf₁_v hf₂_v
  have hg_ne : M.polyToF g ≠ 0 := fun h0 => hf₁_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd1))
  let q := polyDiv K f₂ g
  obtain ⟨hq_v, hr_v, hdiv_eq, hr_deg⟩ := M.polyDivMod_spec hf₂_v hg_v hg_ne
  change M.polyToF q * M.polyToF g + M.polyToF (polyMod K f₂ g) = M.polyToF f₂ at hdiv_eq
  change M.polyToF (polyMod K f₂ g) = 0 ∨ (M.polyToF (polyMod K f₂ g)).natDegree < (M.polyToF g).natDegree at hr_deg
  have hr_zero : M.polyToF (polyMod K f₂ g) = 0 := by
    rcases hr_deg with h0 | hlt
    · exact h0
    · obtain ⟨k, hk⟩ := hg_dvd2
      have hdvd_r : M.polyToF g ∣ M.polyToF (polyMod K f₂ g) := by
        change M.polyToF f₂ = M.polyToF g * k at hk
        refine ⟨k - M.polyToF q, ?_⟩
        rw [mul_sub, ← hk, ← hdiv_eq]; ring
      by_contra hr_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_ne
      omega
  have hfq : M.polyToF f₂ = M.polyToF q * M.polyToF g := by
    rw [← hdiv_eq, hr_zero, add_zero]
  have hq_ne : M.polyToF q ≠ 0 := fun h0 => hf₂_ne (by rw [hfq, h0, zero_mul])
  have hprod_v : M.PolyValid prodF := M.polyValid_mul hf₁_v hq_v
  have hprod_eq : M.polyToF prodF = M.polyToF f₁ * M.polyToF q := M.polyToF_mul hf₁_v hq_v
  have hprod_ne : M.polyToF prodF ≠ 0 := by rw [hprod_eq]; exact mul_ne_zero hf₁_ne hq_ne
  have hdvd1 : M.polyToF f₁ ∣ M.polyToF prodF := ⟨M.polyToF q, hprod_eq⟩
  have hdvd2 : M.polyToF f₂ ∣ M.polyToF prodF := by
    obtain ⟨c, hc⟩ := hg_dvd1
    refine ⟨c, ?_⟩
    rw [hprod_eq, hc, hfq]; ring
  have hq_sep : (M.polyToF q).Separable :=
    hf₂_sep.of_dvd ⟨M.polyToF g, hfq⟩
  have hcop_gq : IsCoprime (M.polyToF q) (M.polyToF g) := by
    rw [← isRelPrime_iff_isCoprime]
    intro d hdq hdg
    exact hf₂_sep.squarefree d (hfq ▸ mul_dvd_mul hdq hdg)
  have hcop_f1q : IsCoprime (M.polyToF f₁) (M.polyToF q) := by
    rw [← isRelPrime_iff_isCoprime]
    intro d hd1 hdq
    have hd2 : d ∣ M.polyToF f₂ := dvd_trans hdq ⟨M.polyToF g, hfq⟩
    have hdg : d ∣ M.polyToF g := hg_univ d hd1 hd2
    exact (isRelPrime_iff_isCoprime.mpr hcop_gq) hdq hdg
  have hprod_sep : (M.polyToF prodF).Separable := by
    rw [hprod_eq]
    exact hf₁_sep.mul hq_sep hcop_f1q
  exact ⟨hprod_v, hprod_ne, hprod_sep, hdvd1, hdvd2⟩

/-- Generic specialization of an evaluated cover polynomial `covD` yields monicity, `1 ≤ natDegree`,
and (when its discriminant is nonzero) separability over `F_dst`. -/
lemma evalCov_monic_deg_sep {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {st : TowerStratum α₀ n} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src)
    {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀))}
    (hanc_wf : AncestorsWF M₀ ancestors)
    {ancD ancDens : List (s_dst.Elem α₀)}
    (hanc_ev : evalAncestorsNZ eng B_dst ancestors = some (ancD, ancDens))
    (hancD_ne : ∀ u ∈ ancD, M_dst.toF u ≠ 0)
    (hsubGen : ∀ {Ω : Type} [Field Ω]
      (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
      {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω},
      TowerGenSpec eng.charP ι₀ hB_dst a R_dst φ_dst →
      (∀ anc ∈ ancestors,
        ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
          {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
          TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
          ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
      ∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
        TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src)
    {covD : Poly (s_dst.Elem α₀)} {den2 : List (s_dst.Elem α₀)}
    (hcov_ev : evalPolyInTower eng.K₀ B_dst (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.coverPoly =
      some (covD, den2))
    {galsD : List (Poly (s_dst.Elem α₀))} {den3 : List (s_dst.Elem α₀)}
    (hgal_ev : evalPolyListInTower eng.K₀ B_dst (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.galElems =
      some (galsD, den3)) :
    let Ω_dst := AlgebraicClosure F_dst
    let ι_dst : F_dst →+* Ω_dst := algebraMap F_dst Ω_dst
    (M_dst.polyToF covD).Monic ∧ 1 ≤ (M_dst.polyToF covD).natDegree ∧
    ∃ (R_sh_g : Subring F_src) (φ_sh_g : R_sh_g →+* Ω_dst)
      (hcov_R_g : ∀ j, (M_src.polyToF st.coverPoly).coeff j ∈ R_sh_g),
      polyMapSubring φ_sh_g (M_src.polyToF st.coverPoly) hcov_R_g = (M_dst.polyToF covD).map ι_dst ∧
      ∃ (hgalsD_len : galsD.length = st.galElems.length)
        (hgals_R_g : ∀ i : Fin st.galElems.length, ∀ j, (M_src.polyToF st.galElems[i]).coeff j ∈ R_sh_g),
        ∀ i : Fin st.galElems.length,
          polyMapSubring φ_sh_g (M_src.polyToF st.galElems[i]) (hgals_R_g i) =
            (M_dst.polyToF (galsD[i.val]'(hgalsD_len.symm ▸ i.isLt))).map ι_dst := by
  intro Ω_dst ι_dst
  have hvars_v := varsForSrc_valid eng.charP st.tower hB_dst
  have hvars_len : (st.tower.varsForSrc eng.K₀ eng.charP B_dst).length = n := by
    unfold BaseTower.varsForSrc
    by_cases hp0 : eng.charP = 0
    · simp [hp0]
    · simp [beq_false_of_ne hp0, B_dst.frobPows_length, st.tower.frobPows_length]
  have hancD_wf := evalAncestorsNZ_valid_wf (eng := eng) hB_dst hanc_wf hanc_ev
  have hcovD_wf := evalPolyInTower_valid_wf hB_dst hwf.towerWF hvars_v hwf.cover_valid hcov_ev
  have hgalD_wf := evalPolyListInTower_valid_wf hB_dst hwf.towerWF ⟨hvars_len, hvars_v⟩
    st.galElems (fun g hg => (hwf.gal_valid g hg).1) hgal_ev
  have hcharΩ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω_dst eng.charP) := by
    rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp, hcp, _⟩
    · exact Or.inl h0
    · right; refine ⟨hp, ?_⟩
      obtain ⟨hι0, _, _, _, _, _, _, _⟩ :=
        towerGenSpec_self (p := 0) hB_dst Ω_dst (Or.inl rfl) ι_dst
      exact (RingHom.charP_iff_charP hι0 eng.charP).mp hcp
  obtain ⟨ι₀_g, a_g, R_g, φ_g, _, hsp_g, _, hφ_g_all⟩ :=
    towerGenSpec_self (p := eng.charP) hB_dst Ω_dst hcharΩ ι_dst
  have hanc_g_nz := evalAncestorsNZ_genSound hF₀_frob hB_dst hcharΩ hsp_g
    ancestors ancD ancDens hanc_wf hanc_ev
    (fun u hu => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF u); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hancD_ne u hu)⟩)
    (fun d hd => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF d); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hancD_wf.2 d hd).2⟩)
  obtain ⟨R_src_g, φ_src_g, hsp_src_g⟩ := hsubGen hcharΩ hsp_g hanc_g_nz
  obtain ⟨R_sh_g, φ_sh_g, hsp_sh_g, _, _⟩ :=
    hsp_src_g.comp_frobPowK hcharΩ hF₀_frob (if eng.charP == 0 then 0 else B_dst.maxFrobPow)
  obtain ⟨hlen_vg, hval_vg, hvars_g⟩ := varsForSrc_genSpec st.tower hsp_g
  obtain ⟨hcov_R_g, hcovD_R_g, hcov_eq_g⟩ := evalPolyInTower_genSound hsp_g hsp_sh_g
    _ hlen_vg hval_vg hvars_g st.coverPoly covD den2 hwf.cover_valid hcov_ev
    (fun d hd => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF d); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hcovD_wf.2 d hd).2⟩)
  have hcovD_map_g : polyMapSubring φ_sh_g (M_src.polyToF st.coverPoly) hcov_R_g =
      (M_dst.polyToF covD).map ι_dst := by
    rw [hcov_eq_g]; ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
    exact (hφ_g_all ((M_dst.polyToF covD).coeff j)).choose_spec
  obtain ⟨hm1, hdeg_sh⟩ := polyMapSubring_monic φ_sh_g hcov_R_g hwf.cover_monic
  have hcovD_mon : (M_dst.polyToF covD).Monic := by
    have hm1' : ((M_dst.polyToF covD).map ι_dst).Monic := by rw [← hcovD_map_g]; exact hm1
    rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply ι_dst.injective
    rw [map_one, ← Polynomial.coeff_map, ← Polynomial.natDegree_map_eq_of_injective ι_dst.injective]
    exact hm1'.leadingCoeff
  have hcovD_deg : 1 ≤ (M_dst.polyToF covD).natDegree := by
    have hnd1 : (M_dst.polyToF covD).natDegree = (M_src.polyToF st.coverPoly).natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective ι_dst.injective, ← hcovD_map_g]; exact hdeg_sh
    rw [hnd1]; exact hwf.cover_irred.natDegree_pos
  obtain ⟨hgalsD_len, hgals_eq_g⟩ := evalPolyListInTower_genSound hsp_g hsp_sh_g
    _ hlen_vg hval_vg hvars_g st.galElems (fun g hg => (hwf.gal_valid g hg).1) hgal_ev
    (fun d hd => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF d); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hgalD_wf.2.2 d hd).2⟩)
  have hgals_R_g : ∀ i : Fin st.galElems.length, ∀ j, (M_src.polyToF st.galElems[i]).coeff j ∈ R_sh_g :=
    fun i => (hgals_eq_g i).choose
  refine ⟨hcovD_mon, hcovD_deg, R_sh_g, φ_sh_g, hcov_R_g, hcovD_map_g, hgalsD_len, hgals_R_g, fun i => ?_⟩
  obtain ⟨_, h2⟩ := (hgals_eq_g i).choose_spec
  rw [h2]; ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
  exact (hφ_g_all ((M_dst.polyToF (galsD[i.val]'(hgalsD_len.symm ▸ i.isLt))).coeff j)).choose_spec

/-- Helper: if `covD` has `polyDeg covD == 0 || K.isZero disc` then no point `a` can lie on both
`B_dst` and `st`. -/
lemma evalCov_bad_deg_or_disc_false {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {st : TowerStratum α₀ n} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src)
    {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst)
    (hst_pt : st.PointOn engM hK a)
    {covD : Poly (s_dst.Elem α₀)} {den2 : List (s_dst.Elem α₀)}
    (hcov_ev : evalPolyInTower eng.K₀ B_dst (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.coverPoly =
      some (covD, den2))
    (hcovD_mon : (M_dst.polyToF covD).Monic) (hcovD_deg : 1 ≤ (M_dst.polyToF covD).natDegree)
    (hbad : (polyDeg (B_dst.field eng.K₀) covD == 0 ||
      (B_dst.field eng.K₀).isZero (polyResultant (B_dst.field eng.K₀) covD
        (polyDeriv (B_dst.field eng.K₀) covD))) = true) : False := by
  have hvars_v := varsForSrc_valid eng.charP st.tower hB_dst
  have hcovD_wf := evalPolyInTower_valid_wf hB_dst hwf.towerWF hvars_v hwf.cover_valid hcov_ev
  obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, _, hcov_pt, _, hcov_R2, hcov_sep2⟩ := hst_pt
  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2; cases hinst; cases hM
  let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
  have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
  obtain ⟨covD', den2', hsome, hden2_nz⟩ := evalPolyInTower_defined_some hsp_dst M_exp hM0 hsp2
    hlen_v hvars_sp st.coverPoly hwf.cover_valid hcov_pt
  rw [hcov_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
  have hcs := evalPolyInTower_sound hsp_dst M_exp hM0 hsp2 hlen_v hvars_sp
    st.coverPoly hwf.cover_valid covD den2 hcov_ev
  obtain ⟨hcovD_R, hcov_R', hcov_mapK⟩ := hcs.2.2.2 hden2_nz hcov_pt
  have hcovD_sepK : (polyMapSubring φ_dst (M_dst.polyToF covD) hcovD_R).Separable := by
    rw [hcov_mapK, polyMapSubring_proof_irrel _ _ hcov_R' hcov_R2]
    have h1 : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ2)
        (M_src.polyToF st.coverPoly) hcov_R2 =
        (polyMapSubring φ2 (M_src.polyToF st.coverPoly) hcov_R2).map
          (frobPowHom (engM.charP_K hK) M_exp) := by
      unfold polyMapSubring; rw [Polynomial.map_map]
    rw [h1]; exact hcov_sep2.map
  rcases Bool.or_eq_true_iff.mp hbad with hdeg0 | hdisc0
  · have h0 : polyDeg (B_dst.field eng.K₀) covD = 0 := by simpa using hdeg0
    have hnd := M_dst.polyToF_natDegree hcovD_wf.1; omega
  · have hdisc_v : M_dst.valid (polyResultant (B_dst.field eng.K₀) covD (polyDeriv (B_dst.field eng.K₀) covD)) :=
      (M_dst.polyResultant_spec (algebraMap F_dst (AlgebraicClosure F_dst)) hcovD_wf.1 (M_dst.polyValid_deriv hcovD_wf.1)).1
    have hd0 : M_dst.toF (polyResultant (B_dst.field eng.K₀) covD (polyDeriv (B_dst.field eng.K₀) covD)) = 0 :=
      (M_dst.isZero_iff hdisc_v).mp hdisc0
    obtain ⟨_, hdisc_R, hdisc_iff⟩ :=
      polyResultant_deriv_sep_iff φ_dst hcovD_wf.1 hcovD_mon hcovD_deg hcovD_R
    exact (hdisc_iff.mpr hcovD_sepK)
      (by rw [show (⟨M_dst.toF _, hdisc_R⟩ : R_dst) = 0 from Subtype.ext hd0, map_zero])

private lemma separable_of_splits_nodup_3 {F : Type} [Field F] {m : Polynomial F}
    [Fact (Irreducible m)] {rs : List (AdjoinRoot m)}
    (hsplits : m.map (AdjoinRoot.of m) =
      (rs.map fun r => (Polynomial.X : Polynomial (AdjoinRoot m)) - Polynomial.C r).prod)
    (hnd : rs.Nodup) : m.Separable := by
  rw [← Polynomial.separable_map (AdjoinRoot.of m), hsplits]
  clear hsplits
  induction rs with
  | nil => simp [Polynomial.separable_one]
  | cons r rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons]
      refine Polynomial.separable_X_sub_C.mul (ih hnd.2) ?_
      rw [(Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_list_prod]
      intro h0
      obtain ⟨p, hp, hp0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
      exact hnd.1 (hp0 ▸ hx)

/-- Helper: given a `TowerSpec` on `B` and `st` where `den2, den3, disc` are nonzero,
produces `st.PointOn` and the Frobenius-shifted `covD`/`galsD` maps for `galCover_pullback_holds`. -/
private lemma pullback_pt_setup {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {st : TowerStratum α₀ n} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src) (hcov_def : CoverDefinedOfNZ engM st)
    (hst_h : towerStratumHeight eng.elemHeight st ≤ bound)
    {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M)
    {a : Fin n → K} {R : Subring F} {φ : R →+* K} (hsp : TowerSpec engM hK hB a R φ)
    {R_src : Subring F_src} {φ_src : R_src →+* K} (hsp_src : TowerSpec engM hK hwf.towerWF a R_src φ_src)
    (hnz_src : ∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
      ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0)
    {covD : Poly (s.Elem α₀)} {den2 : List (s.Elem α₀)}
    (hcov_ev : evalPolyInTower eng.K₀ B (st.tower.varsForSrc eng.K₀ eng.charP B) st.coverPoly = some (covD, den2))
    (hcovD_mon : (M.polyToF covD).Monic) (hcovD_deg : 1 ≤ (M.polyToF covD).natDegree)
    {galsD : List (Poly (s.Elem α₀))} {den3 : List (s.Elem α₀)}
    (hgal_ev : evalPolyListInTower eng.K₀ B (st.tower.varsForSrc eng.K₀ eng.charP B) st.galElems = some (galsD, den3))
    (hden2_pt : ∀ d ∈ den2, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0)
    (hden3_pt : ∀ d ∈ den3, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0)
    (hdisc_pt : ∃ hd : M.toF (polyResultant (B.field eng.K₀) covD (polyDeriv (B.field eng.K₀) covD)) ∈ R,
      φ ⟨M.toF (polyResultant (B.field eng.K₀) covD (polyDeriv (B.field eng.K₀) covD)), hd⟩ ≠ 0) :
    let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
    st.PointOn engM hK a ∧
    (∀ c ∈ st.coverPoly, ElemDefinedAt engM hK st.tower a c) ∧
    (∀ g ∈ st.galElems, ∀ c ∈ g, ElemDefinedAt engM hK st.tower a c) ∧
    ∃ (hcovD_R : ∀ j, (M.polyToF covD).coeff j ∈ R)
      (hcov_R : ∀ j, (M_src.polyToF st.coverPoly).coeff j ∈ R_src),
      polyMapSubring φ (M.polyToF covD) hcovD_R =
        (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).map (frobPowKHom K (engM.charP_K hK) M_exp) ∧
      (polyMapSubring φ (M.polyToF covD) hcovD_R).Separable ∧
      ∃ (hgalsD_len : galsD.length = st.galElems.length)
        (hgalsD_R : ∀ r : Fin st.galElems.length, ∀ j, (M.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).coeff j ∈ R)
        (hgals_R : ∀ r : Fin st.galElems.length, ∀ j, (M_src.polyToF st.galElems[r]).coeff j ∈ R_src),
        ∀ r : Fin st.galElems.length,
          polyMapSubring φ (M.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))) (hgalsD_R r) =
            (polyMapSubring φ_src (M_src.polyToF st.galElems[r]) (hgals_R r)).map
              (frobPowKHom K (engM.charP_K hK) M_exp) := by
  intro M_exp
  have hvars_v := varsForSrc_valid eng.charP st.tower hB
  have hcovD_wf := evalPolyInTower_valid_wf hB hwf.towerWF hvars_v hwf.cover_valid hcov_ev
  obtain ⟨hcov_src_def, hgal_src_def⟩ := hcov_def K bound hK hst_h a hsp_src hnz_src
  have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp
  have hcs := evalPolyInTower_sound hsp M_exp hM0 hsp_src hlen_v hvars_sp
    st.coverPoly hwf.cover_valid covD den2 hcov_ev
  obtain ⟨hcovD_R, hcov_R, hcov_mapK⟩ := hcs.2.2.2 hden2_pt hcov_src_def
  have hcov_frob : polyMapSubring φ (M.polyToF covD) hcovD_R =
      (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).map (frobPowKHom K (engM.charP_K hK) M_exp) := by
    rw [hcov_mapK]; unfold polyMapSubring; rw [Polynomial.map_map]
    ext j; simp [Polynomial.coeff_map, frobPowHom_apply, frobPowKHom]
  obtain ⟨_, hdisc_R, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ hcovD_wf.1 hcovD_mon hcovD_deg hcovD_R
  have hcovD_sepK : (polyMapSubring φ (M.polyToF covD) hcovD_R).Separable :=
    hdisc_iff.mp hdisc_pt.choose_spec
  have hcov_src_sepK : (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).Separable := by
    rwa [hcov_frob, Polynomial.separable_map (frobPowKHom K (engM.charP_K hK) M_exp)] at hcovD_sepK
  obtain ⟨hlen_gals, hgals_s⟩ := evalPolyListInTower_sound hsp M_exp hM0 hsp_src
    hlen_v hvars_sp st.galElems (fun g hg => (hwf.gal_valid g hg).1) galsD den3 hgal_ev
  have hgals_eq := hgals_s hden3_pt hgal_src_def
  refine ⟨⟨F_src, inferInstance, M_src, hwf.towerWF, R_src, φ_src, hsp_src,
      hnz_src, hcov_src_def, hgal_src_def, hcov_R, hcov_src_sepK⟩,
    hcov_src_def, hgal_src_def, hcovD_R, hcov_R, hcov_frob, hcovD_sepK,
    hlen_gals, fun r => (hgals_eq r).choose, fun r => (hgals_eq r).choose_spec.choose, fun r => ?_⟩
  have h1 := (hgals_eq r).choose_spec.choose_spec
  rw [h1]; ext j; simp [Polynomial.coeff_map, frobPowHom_apply, frobPowKHom]

/-- Helper: given `hsp` on `B`, `sd.minpoly` monic/irred, `hm_R2` & `hm_sep2`, extracts a root
`β : AlgebraicClosure K` of `sd.minpoly^{φ}` and the Frobenius index `i_sd` with `holds_iff_at_root`. -/
private lemma exists_frob_root_main {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {stMain : TowerStratum α₀ n} {F : Type} [Field F]
    {M : CompFieldModel (stMain.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ stMain F M)
    {a : Fin n → K} {R : Subring F} {φ : R →+* K} (hsp : TowerSpec engM hK hwf.towerWF a R φ)
    (hnz : ∀ u ∈ stMain.nonzeros, ElemDefinedAt engM hK stMain.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0)
    (hcov : ∀ c ∈ stMain.coverPoly, ElemDefinedAt engM hK stMain.tower a c)
    (hgal : ∀ g ∈ stMain.galElems, ∀ c ∈ g, ElemDefinedAt engM hK stMain.tower a c)
    (hm_R : ∀ j, (M.polyToF stMain.coverPoly).coeff j ∈ R)
    (hm_sep : (polyMapSubring φ (M.polyToF stMain.coverPoly) hm_R).Separable) :
    ∃ (β : AlgebraicClosure K)
      (hβ_root : ((polyMapSubring φ (M.polyToF stMain.coverPoly) hm_R).map
        (algebraMap K (AlgebraicClosure K))).eval β = 0)
      (i_sd : Fin stMain.galElems.length)
      (hsd_gal_R : ∀ idx : Fin stMain.galElems.length, ∀ j, (M.polyToF stMain.galElems[idx]).coeff j ∈ R),
      β ^ Fintype.card K =
        ((polyMapSubring φ (M.polyToF stMain.galElems[i_sd]) (hsd_gal_R i_sd)).map
          (algebraMap K (AlgebraicClosure K))).eval β ∧
      (stMain.Holds engM hK a ↔ stMain.con.getD i_sd.val false = true) := by
  have hm_deg_Ω : ((polyMapSubring φ (M.polyToF stMain.coverPoly) hm_R).map
      (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
    intro h0
    have h0_nat := Polynomial.natDegree_eq_of_degree_eq_some h0
    obtain ⟨_, hnd_eq⟩ := polyMapSubring_monic φ hm_R hwf.cover_monic
    rw [hnd_eq] at h0_nat; exact hwf.cover_irred.natDegree_pos.ne' h0_nat
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hm_deg_Ω
  obtain ⟨i_sd, hi_R, hβ_frob, _, hmain_iff⟩ :=
    TowerStratum.holds_iff_at_root hwf hsp hnz hcov hgal hm_R hm_sep β hβ_root
  let hsd_gal_R : ∀ idx : Fin stMain.galElems.length, ∀ j, (M.polyToF stMain.galElems[idx]).coeff j ∈ R :=
    fun idx => poly_mem_subring_of_defined hsp (hgal _ (List.getElem_mem idx.isLt))
  have hβ_frob' : β ^ Fintype.card K =
      ((polyMapSubring φ (M.polyToF stMain.galElems[i_sd]) (hsd_gal_R i_sd)).map
        (algebraMap K (AlgebraicClosure K))).eval β := by
    rwa [polyMapSubring_proof_irrel φ _ (hsd_gal_R i_sd) hi_R]
  exact ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩

/-! ## Section 2: `combineSameTowerFuel_spec`, `intersectTowerStrata_spec`, `combineTowerStrat_modelsCov` -/

set_option maxHeartbeats 2800000 in
/-- `combineSameTowerFuel` combines two strata `st₁, st₂` on a common sub-tower `(B, ancestors)`. -/
lemma combineSameTowerFuel_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (isAnd : Bool) {n : ℕ}
    (st₁ st₂ : TowerStratum α₀ n)
    {F₁ F₂ : Type} [Field F₁] [Field F₂]
    {M₁ : CompFieldModel (st₁.tower.field eng.K₀) F₁}
    {M₂ : CompFieldModel (st₂.tower.field eng.K₀) F₂}
    (hwf₁ : TowerStratumWFAt M₀ st₁ F₁ M₁) (hcov₁ : CoverDefinedOfNZ engM st₁)
    (hwf₂ : TowerStratumWFAt M₀ st₂ F₂ M₂) (hcov₂ : CoverDefinedOfNZ engM st₂) :
    ∀ (dimFuel : ℕ) {s : TowerShape n} (B : BaseTower α₀ s)
      {F : Type} [Field F] {M : CompFieldModel (B.field eng.K₀) F}
      (hB : TowerWF M₀ B F M)
      (ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)))
      (hanc_wf : AncestorsWF M₀ ancestors)
      (hdim : s.dim < dimFuel) (bound0 : ℕ)
      (hsubGen₁ : ∀ {Ω : Type} [Field Ω]
        (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω},
        TowerGenSpec eng.charP ι₀ hB a R φ →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R₁ : Subring F₁) (φ₁ : R₁ →+* Ω), TowerGenSpec eng.charP ι₀ hwf₁.towerWF a R₁ φ₁)
      (hsubGen₂ : ∀ {Ω : Type} [Field Ω]
        (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω},
        TowerGenSpec eng.charP ι₀ hB a R φ →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        (∀ {R₁ : Subring F₁} {φ₁ : R₁ →+* Ω},
          TowerGenSpec eng.charP ι₀ hwf₁.towerWF a R₁ φ₁ →
          ∀ u ∈ st₁.nonzeros, ∃ hu : M₁.toF u ∈ R₁, φ₁ ⟨M₁.toF u, hu⟩ ≠ 0) →
        ∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* Ω), TowerGenSpec eng.charP ι₀ hwf₂.towerWF a R₂ φ₂)
      (hsubPt₁ : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        bound0 ≤ bound → ∀ {a : Fin n → K} {R : Subring F} {φ : R →+* K},
        TowerSpec engM hK hB a R φ →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
            TowerSpec engM hK hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R₁ : Subring F₁) (φ₁ : R₁ →+* K), TowerSpec engM hK hwf₁.towerWF a R₁ φ₁)
      (hsubPt₂ : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        bound0 ≤ bound → ∀ {a : Fin n → K} {R : Subring F} {φ : R →+* K},
        TowerSpec engM hK hB a R φ →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
            TowerSpec engM hK hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        st₁.PointOn engM hK a →
        ∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* K), TowerSpec engM hK hwf₂.towerWF a R₂ φ₂),
      let res := combineSameTowerFuel eng isAnd dimFuel st₁ st₂ B ancestors
      (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
        towerStratumHeight eng.elemHeight st' ≤ res.1) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max bound0 res.1 ≤ bound →
        ∀ (a : Fin n → K),
          (∀ st' ∈ res.2, st'.PointOn engM hK a →
            st₁.PointOn engM hK a ∧ st₂.PointOn engM hK a ∧
            (st'.Holds engM hK a ↔
              if isAnd then st₁.Holds engM hK a ∧ st₂.Holds engM hK a
              else st₁.Holds engM hK a ∨ st₂.Holds engM hK a)) ∧
          ((∃ (R : Subring F) (φ : R →+* K), TowerSpec engM hK hB a R φ ∧ TowerDefinedAt engM hK B a) →
            (∀ anc ∈ ancestors,
              ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                TowerSpec engM hK hB_a a R_a φ_a ∧
                ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                  ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
            st₁.PointOn engM hK a → st₂.PointOn engM hK a →
            ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ _ _ _ _ _ hdim; omega
  | succ df ih =>
      intro s B F _ M hB ancestors hanc_wf hdim bound0 hsubGen₁ hsubGen₂ hsubPt₁ hsubPt₂
      dsimp only [combineSameTowerFuel]
      let K_c := B.field eng.K₀
      let op : Bool → Bool → Bool := if isAnd then (· && ·) else (· || ·)
      let hAnc := ancestors.foldl (fun acc anc => max acc (listHeightTower eng.elemHeight anc.2.2)) 1
      let hBase := max (max (towerHeight eng.elemHeight B) hAnc)
        (max (towerStratumHeight eng.elemHeight st₁) (towerStratumHeight eng.elemHeight st₂))
      let vars₁ := st₁.tower.varsForSrc eng.K₀ eng.charP B
      let vars₂ := st₂.tower.varsForSrc eng.K₀ eng.charP B
      have hvars₁_v := varsForSrc_valid eng.charP st₁.tower hB
      have hvars₂_v := varsForSrc_valid eng.charP st₂.tower hB
      have hanc_h_base : ∀ anc ∈ ancestors, listHeightTower eng.elemHeight anc.2.2 ≤ hBase :=
        fun anc hanc => le_trans
          ((foldl_max_le (fun a => listHeightTower eng.elemHeight a.2.2) ancestors 1).2 anc hanc)
          (le_trans (le_max_right _ _) (le_max_left _ _))
      have hst₁_h_base : towerStratumHeight eng.elemHeight st₁ ≤ hBase :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hst₂_h_base : towerStratumHeight eng.elemHeight st₂ ≤ hBase :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hop_iff : ∀ (b₁ b₂ : Bool) (P₁ P₂ : Prop),
          (P₁ ↔ b₁ = true) → (P₂ ↔ b₂ = true) →
          (op b₁ b₂ = true ↔ if isAnd then P₁ ∧ P₂ else P₁ ∨ P₂) := by
        intro b₁ b₂ P₁ P₂ h1 h2
        cases isAnd <;> simp [op, h1, h2]
      -- Recursive bad-locus helper:
      have hbad_rec : ∀ (b : s.Elem α₀), M.valid b → M.toF b ≠ 0 →
          let recPair := restrictBaseTowerZero eng B b
          let subPair := concatWithH <| recPair.2.map fun ⟨s'', B'', nz''⟩ =>
            combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
          let totalH := max recPair.1 subPair.1
          (∀ st' ∈ subPair.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
            towerStratumHeight eng.elemHeight st' ≤ totalH) ∧
          (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
            max bound0 totalH ≤ bound → ∀ (a : Fin n → K),
              (∀ st' ∈ subPair.2, st'.PointOn engM hK a →
                st₁.PointOn engM hK a ∧ st₂.PointOn engM hK a ∧
                (st'.Holds engM hK a ↔
                  if isAnd then st₁.Holds engM hK a ∧ st₂.Holds engM hK a
                  else st₁.Holds engM hK a ∨ st₂.Holds engM hK a)) ∧
              ((∃ (R : Subring F) (φ : R →+* K), TowerSpec engM hK hB a R φ ∧
                  TowerDefinedAt engM hK B a ∧ ElemDefinedAt engM hK B a b ∧
                  ∃ hb_R : M.toF b ∈ R, φ ⟨M.toF b, hb_R⟩ = 0) →
                (∀ anc ∈ ancestors,
                  ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                    (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                    TowerSpec engM hK hB_a a R_a φ_a ∧
                    ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                      ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                st₁.PointOn engM hK a → st₂.PointOn engM hK a →
                ∃ st' ∈ subPair.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
        intro b hb_v hb_ne
        have hrec_sp := restrictBaseTowerZero_spec engM n B hB b hb_v
        have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n B hB b hb_v
        let recPair := restrictBaseTowerZero eng B b
        have hbr_ih : ∀ rec_br ∈ recPair.2,
            let subRes := combineSameTowerFuel eng isAnd df st₁ st₂ rec_br.2.1 (rec_br :: ancestors)
            (∀ st' ∈ subRes.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
              towerStratumHeight eng.elemHeight st' ≤ subRes.1) ∧
            (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
              max (max bound0 recPair.1) subRes.1 ≤ bound → ∀ (a : Fin n → K),
                (∀ st' ∈ subRes.2, st'.PointOn engM hK a →
                  st₁.PointOn engM hK a ∧ st₂.PointOn engM hK a ∧
                  (st'.Holds engM hK a ↔
                    if isAnd then st₁.Holds engM hK a ∧ st₂.Holds engM hK a
                    else st₁.Holds engM hK a ∨ st₂.Holds engM hK a)) ∧
                (∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (rec_br.2.1.field eng.K₀) F''}
                  (hB'' : TowerWF M₀ rec_br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                  TowerSpec engM hK hB'' a R'' φ'' → TowerDefinedAt engM hK rec_br.2.1 a →
                  (∀ u ∈ rec_br.2.2, ElemDefinedAt engM hK rec_br.2.1 a u ∧
                    ∃ hu : M''.toF u ∈ R'', φ'' ⟨M''.toF u, hu⟩ ≠ 0) →
                  (∀ anc ∈ ancestors,
                    ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                      (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                      TowerSpec engM hK hB_a a R_a φ_a ∧
                      ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                        ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                  st₁.PointOn engM hK a → st₂.PointOn engM hK a →
                  ∃ st' ∈ subRes.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
          intro rec_br hrec_mem
          obtain ⟨_, hdim_lt, F'', instF'', M'', hB'', hnz''_wf⟩ := hrec_sp.1 rec_br hrec_mem
          have hdim'' : rec_br.1.dim < df := by have := hdim_lt hb_ne; omega
          have hanc_wf' : AncestorsWF M₀ (rec_br :: ancestors) := fun x hx =>
            (List.mem_cons.mp hx).elim
              (fun h => h ▸ ⟨F'', instF'', M'', hB'', fun u hu => (hnz''_wf u hu).1⟩) (hanc_wf x)
          have hih := ih rec_br.2.1 hB'' (rec_br :: ancestors) hanc_wf' hdim'' (max bound0 recPair.1)
            (by
              intro Ω _ hchar ι₀ a R'' φ'' hsp'' hanc_nz''
              obtain ⟨R', φ', hsp', _⟩ := hrec_gen rec_br hrec_mem hB'' hchar hsp''
                (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'')
              exact hsubGen₁ hchar hsp' (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc)))
            (by
              intro Ω _ hchar ι₀ a R'' φ'' hsp'' hanc_nz'' hst1_nz
              obtain ⟨R', φ', hsp', _⟩ := hrec_gen rec_br hrec_mem hB'' hchar hsp''
                (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'')
              exact hsubGen₂ hchar hsp' (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc)) hst1_nz)
            (by
              intro K _ _ bound hK hb a R'' φ'' hsp'' hanc_nz''
              obtain ⟨R', φ', hsp', _⟩ := (hrec_sp.2 K bound hK (le_trans (le_max_right _ _) hb) a).1
                rec_br hrec_mem hsp'' (fun u hu => (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'' u hu).2)
              exact hsubPt₁ hK (le_trans (le_max_left _ _) hb) hsp'
                (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc)))
            (by
              intro K _ _ bound hK hb a R'' φ'' hsp'' hanc_nz'' hpt1
              obtain ⟨R', φ', hsp', _⟩ := (hrec_sp.2 K bound hK (le_trans (le_max_right _ _) hb) a).1
                rec_br hrec_mem hsp'' (fun u hu => (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'' u hu).2)
              exact hsubPt₂ hK (le_trans (le_max_left _ _) hb) hsp'
                (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc)) hpt1)
          refine ⟨hih.1, fun K _ _ bound hK hb a => ⟨(hih.2 K hK hb a).1, ?_⟩⟩
          intro F2 _ M2 hB2 R2 φ2 hsp2 hdef2 hnz2 hanc_pt hpt1 hpt2
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB'' hB2; cases hinst; cases hM
          refine (hih.2 K hK hb a).2 ⟨R2, φ2, hsp2, hdef2⟩ (fun anc hanc => ?_) hpt1 hpt2
          rcases List.mem_cons.mp hanc with rfl | htl
          · exact ⟨F'', instF'', M'', hB'', R2, φ2, hsp2, hnz2⟩
          · exact hanc_pt anc htl
        constructor
        · intro st' hst'
          rw [concatWithH_mem] at hst'
          obtain ⟨p, hp_mem, hst'_in⟩ := hst'
          obtain ⟨rec_br, hrec_mem, rfl⟩ := List.mem_map.mp hp_mem
          obtain ⟨hwf', hcov', hh'⟩ := (hbr_ih rec_br hrec_mem).1 st' hst'_in
          exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _))⟩
        · intro K _ _ bound hK hb a
          constructor
          · intro st' hst' hpt'
            rw [concatWithH_mem] at hst'
            obtain ⟨p, hp_mem, hst'_in⟩ := hst'
            obtain ⟨rec_br, hrec_mem, rfl⟩ := List.mem_map.mp hp_mem
            have hb' : max (max bound0 recPair.1) _ ≤ bound :=
              max_le (max_le (le_trans (le_max_left _ _) hb)
                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)))
                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
            exact ((hbr_ih rec_br hrec_mem).2 K hK hb' a).1 st' hst'_in hpt'
          · intro ⟨R', φ', hsp', hdef', hb_def, hb_R, hb_0⟩ hanc_pt hpt1 hpt2
            have hrec_le : recPair.1 ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
            obtain ⟨rec_br, hrec_mem, F'', instF'', M'', hB'', R'', φ'', hsp'', hdef'', hnz''_pt⟩ :=
              (hrec_sp.2 K bound hK hrec_le a).2 hsp' hdef' hb_def ⟨hb_R, hb_0⟩
            let fRec : (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)) → ℕ × List (TowerStratum α₀ n) :=
              fun x => combineSameTowerFuel eng isAnd df st₁ st₂ x.2.1 (x :: ancestors)
            have hp_mem : fRec rec_br ∈ recPair.2.map fRec := List.mem_map.mpr ⟨rec_br, hrec_mem, rfl⟩
            have hb' : max (max bound0 recPair.1) (fRec rec_br).1 ≤ bound :=
              max_le (max_le (le_trans (le_max_left _ _) hb) hrec_le)
                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
            obtain ⟨st', hst'_in, hpt', hdef_st'⟩ :=
              ((hbr_ih rec_br hrec_mem).2 K hK hb' a).2 hB'' R'' φ'' hsp'' hdef'' hnz''_pt hanc_pt hpt1 hpt2
            exact ⟨st', concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩, hpt', hdef_st'⟩
      -- Match on `evalAncestorsNZ`, `evalListInTower` for `st₁.nonzeros` and `st₂.nonzeros`:
      cases hanc_ev : evalAncestorsNZ eng B ancestors with
      | none =>
          refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
          intro ⟨R, φ, hsp, _⟩ hanc_pt _ _
          obtain ⟨_, _, hsome, _⟩ := evalAncestorsNZ_defined_some hsp ancestors hanc_wf hanc_pt
          rw [hsome] at hanc_ev; cases hanc_ev
      | some panc =>
          rcases panc with ⟨ancD, ancDens⟩
          cases hnz1_ev : evalListInTower eng.K₀ B vars₁ st₁.nonzeros with
          | none =>
              refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
              intro ⟨R, φ, hsp, _⟩ _ hpt1 _
              obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', hnz1', _⟩ := hpt1
              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
              let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
              obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
              obtain ⟨_, _, hsome, _⟩ := evalListInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                hsp1' hlen_v hvars_sp st₁.nonzeros hwf₁.nonzeros_valid (fun u hu => (hnz1' u hu).1)
              rw [hsome] at hnz1_ev; cases hnz1_ev
          | some pnz1 =>
              rcases pnz1 with ⟨nz1D, dnz1⟩
              cases hnz2_ev : evalListInTower eng.K₀ B vars₂ st₂.nonzeros with
              | none =>
                  refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                  intro ⟨R, φ, hsp, _⟩ _ _ hpt2
                  obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', hnz2', _⟩ := hpt2
                  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                  let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                  obtain ⟨_, _, hsome, _⟩ := evalListInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                    hsp2' hlen_v hvars_sp st₂.nonzeros hwf₂.nonzeros_valid (fun u hu => (hnz2' u hu).1)
                  rw [hsome] at hnz2_ev; cases hnz2_ev
              | some pnz2 =>
                  rcases pnz2 with ⟨nz2D, dnz2⟩
                  have hancD_wf := evalAncestorsNZ_valid_wf (eng := eng) hB hanc_wf hanc_ev
                  have hnz1D_wf := evalListInTower_valid_wf hB hwf₁.towerWF hvars₁_v hwf₁.nonzeros_valid hnz1_ev
                  have hnz2D_wf := evalListInTower_valid_wf hB hwf₂.towerWF hvars₂_v hwf₂.nonzeros_valid hnz2_ev
                  by_cases hany_z : (ancD.any (B.field eng.K₀).isZero ||
                      nz1D.any (B.field eng.K₀).isZero || nz2D.any (B.field eng.K₀).isZero) = true
                  · simp only [hany_z, ↓reduceIte]
                    refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                    intro ⟨R, φ, hsp, _⟩ hanc_pt hpt1 hpt2
                    exfalso
                    rcases Bool.or_eq_true_iff.mp hany_z with h12 | h3
                    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                      · obtain ⟨y, hy_mem, hy_z⟩ := List.any_eq_true.mp h1
                        obtain ⟨_, _, hsome, hancD_nz, _⟩ := evalAncestorsNZ_defined_some hsp ancestors hanc_wf hanc_pt
                        rw [hanc_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                        have hy0 : M.toF y = 0 := (M.isZero_iff (hancD_wf.1 y hy_mem)).mp hy_z
                        obtain ⟨hy_R, hy_ne⟩ := hancD_nz y hy_mem
                        exact hy_ne (by rw [show (⟨M.toF y, hy_R⟩ : R) = 0 from Subtype.ext hy0, map_zero])
                      · obtain ⟨y, hy_mem, hy_z⟩ := List.any_eq_true.mp h2
                        obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', hnz1', _⟩ := hpt1
                        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
                        let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                        have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                        obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
                        obtain ⟨_, _, hsome, hd_nz⟩ := evalListInTower_defined_some hsp M_exp hM0 hsp1'
                          hlen_v hvars_sp st₁.nonzeros hwf₁.nonzeros_valid (fun u hu => (hnz1' u hu).1)
                        rw [hnz1_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                        obtain ⟨hlen_nz, hnz_eq⟩ := (evalListInTower_sound hsp M_exp hM0 hsp1' hlen_v hvars_sp
                          st₁.nonzeros hwf₁.nonzeros_valid nz1D dnz1 hnz1_ev).2.2
                        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy_mem
                        have hidx' : idx < st₁.nonzeros.length := hlen_nz ▸ hidx
                        obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hd_nz (fun u hu => (hnz1' u hu).1) idx hidx'
                        have hy0 : M.toF nz1D[idx] = 0 := (M.isZero_iff (hnz1D_wf.1 _ (List.getElem_mem hidx))).mp hy_z
                        have hφy0 : φ ⟨M.toF (nz1D[idx]'(hlen_nz ▸ hidx')), hy_R⟩ = 0 := by
                          rw [show (⟨M.toF (nz1D[idx]'(hlen_nz ▸ hidx')), hy_R⟩ : R) = 0 from Subtype.ext hy0, map_zero]
                        rw [hφy0] at heq
                        exact (hnz1' _ (List.getElem_mem hidx')).2.choose_spec
                          ((frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm)
                    · obtain ⟨y, hy_mem, hy_z⟩ := List.any_eq_true.mp h3
                      obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', hnz2', _⟩ := hpt2
                      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                      let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                      have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                      obtain ⟨_, _, hsome, hd_nz⟩ := evalListInTower_defined_some hsp M_exp hM0 hsp2'
                        hlen_v hvars_sp st₂.nonzeros hwf₂.nonzeros_valid (fun u hu => (hnz2' u hu).1)
                      rw [hnz2_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                      obtain ⟨hlen_nz, hnz_eq⟩ := (evalListInTower_sound hsp M_exp hM0 hsp2' hlen_v hvars_sp
                        st₂.nonzeros hwf₂.nonzeros_valid nz2D dnz2 hnz2_ev).2.2
                      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy_mem
                      have hidx' : idx < st₂.nonzeros.length := hlen_nz ▸ hidx
                      obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hd_nz (fun u hu => (hnz2' u hu).1) idx hidx'
                      have hy0 : M.toF nz2D[idx] = 0 := (M.isZero_iff (hnz2D_wf.1 _ (List.getElem_mem hidx))).mp hy_z
                      have hφy0 : φ ⟨M.toF (nz2D[idx]'(hlen_nz ▸ hidx')), hy_R⟩ = 0 := by
                        rw [show (⟨M.toF (nz2D[idx]'(hlen_nz ▸ hidx')), hy_R⟩ : R) = 0 from Subtype.ext hy0, map_zero]
                      rw [hφy0] at heq
                      exact (hnz2' _ (List.getElem_mem hidx')).2.choose_spec
                        ((frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm)
                  · simp only [hany_z, Bool.false_eq_true, ↓reduceIte]
                    have hancD_ne : ∀ u ∈ ancD, M.toF u ≠ 0 := fun u hu h0 =>
                      hany_z (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
                        (Or.inl (List.any_eq_true.mpr ⟨u, hu, (M.isZero_iff (hancD_wf.1 u hu)).mpr h0⟩)))))
                    have hnz1D_ne : ∀ u ∈ nz1D, M.toF u ≠ 0 := fun u hu h0 =>
                      hany_z (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
                        (Or.inr (List.any_eq_true.mpr ⟨u, hu, (M.isZero_iff (hnz1D_wf.1 u hu)).mpr h0⟩)))))
                    have hnz2D_ne : ∀ u ∈ nz2D, M.toF u ≠ 0 := fun u hu h0 =>
                      hany_z (Bool.or_eq_true_iff.mpr
                        (Or.inr (List.any_eq_true.mpr ⟨u, hu, (M.isZero_iff (hnz2D_wf.1 u hu)).mpr h0⟩)))
                    let baseNZ := ancD ++ ancDens ++ nz1D ++ dnz1 ++ nz2D ++ dnz2
                    have hbaseNZ_v : ∀ u ∈ baseNZ, M.valid u ∧ M.toF u ≠ 0 := by
                      intro u hu
                      simp only [baseNZ, List.mem_append] at hu
                      rcases hu with ((((h | h) | h) | h) | h) | h
                      · exact ⟨hancD_wf.1 u h, hancD_ne u h⟩
                      · exact hancD_wf.2 u h
                      · exact ⟨hnz1D_wf.1 u h, hnz1D_ne u h⟩
                      · exact hnz1D_wf.2 u h
                      · exact ⟨hnz2D_wf.1 u h, hnz2D_ne u h⟩
                      · exact hnz2D_wf.2 u h
                    -- Helpers: from `hsp` on `B` + `baseNZ` nonzero, deduce `hsp₁`, `hnz₁`, and (given `st₁.PointOn`) `hsp₂`, `hnz₂`!
                    have hnz_of_base_aux : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ}
                        (hK : engM.validFinField K bound) {a : Fin n → K} {R : Subring F} {φ : R →+* K}
                        (hsp : TowerSpec engM hK hB a R φ)
                        {stX : TowerStratum α₀ n} {FX : Type} [Field FX]
                        {MX : CompFieldModel (stX.tower.field eng.K₀) FX}
                        (hwfX : TowerStratumWFAt M₀ stX FX MX)
                        (hX_h : towerStratumHeight eng.elemHeight stX ≤ bound)
                        {nzX dnzX : List (s.Elem α₀)}
                        (hevX : evalListInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) stX.nonzeros = some (nzX, dnzX))
                        {RX : Subring FX} {φX : RX →+* K} (hspX : TowerSpec engM hK hwfX.towerWF a RX φX)
                        (hnzX_p : ∀ u ∈ nzX, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0)
                        (hdnzX_p : ∀ u ∈ dnzX, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0),
                        ∀ u ∈ stX.nonzeros, ElemDefinedAt engM hK stX.tower a u ∧
                          ∃ hu : MX.toF u ∈ RX, φX ⟨MX.toF u, hu⟩ ≠ 0 := by
                      intro K _ _ bound hK a R φ hsp stX FX _ MX hwfX hX_h nzX dnzX hevX RX φX hspX hnzX_p hdnzX_p
                      let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                      have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec stX.tower hsp
                      have hnz_h : ∀ u ∈ stX.nonzeros, elemHeightTower eng.elemHeight u ≤ bound := fun u hu => by
                        dsimp only [towerStratumHeight] at hX_h
                        exact le_trans ((foldl_max_le _ stX.nonzeros _).2 u hu)
                          (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ stX.galElems _).1 hX_h))
                      have hnz_def : ∀ u ∈ stX.nonzeros, ElemDefinedAt engM hK stX.tower a u := by
                        have hL : ∀ (l : List (stX.shape.Elem α₀)) (ys ds : List (s.Elem α₀)),
                            evalListInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) l = some (ys, ds) →
                            (∀ x ∈ l, MX.valid x) → (∀ x ∈ l, elemHeightTower eng.elemHeight x ≤ bound) →
                            (∀ d ∈ ds, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0) →
                            ∀ x ∈ l, ElemDefinedAt engM hK stX.tower a x := by
                          intro l; induction l with
                          | nil => intro _ _ _ _ _ _ _ h; simp at h
                          | cons x xs ihL =>
                              intro ys ds hm hlv hlh hlds z hz
                              simp only [evalListInTower] at hm
                              cases he1 : evalInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) x with
                              | none => rw [he1] at hm; cases hm
                              | some q1 =>
                                  cases he2 : evalListInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) xs with
                                  | none => rw [he1, he2] at hm; cases hm
                                  | some q2 =>
                                      rw [he1, he2] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                                      obtain ⟨rfl, rfl⟩ := hm
                                      rcases List.mem_cons.mp hz with rfl | hz'
                                      · exact evalInTower_dens_imp_defined hsp M_exp hM0 hspX hlen_v hvars_sp
                                          z q1.1 q1.2 (hlv z (List.mem_cons_self ..)) (hlh z (List.mem_cons_self ..)) he1
                                          (fun d hd => hlds d (List.mem_append_left _ hd))
                                      · exact ihL q2.1 q2.2 he2 (fun w hw => hlv w (List.mem_cons_of_mem _ hw))
                                          (fun w hw => hlh w (List.mem_cons_of_mem _ hw))
                                          (fun d hd => hlds d (List.mem_append_right _ hd)) z hz'
                        exact hL stX.nonzeros nzX dnzX hevX hwfX.nonzeros_valid hnz_h hdnzX_p
                      obtain ⟨hlen_nz, hnz_eq⟩ := (evalListInTower_sound hsp M_exp hM0 hspX hlen_v hvars_sp
                        stX.nonzeros hwfX.nonzeros_valid nzX dnzX hevX).2.2
                      intro u hu
                      refine ⟨hnz_def u hu, ?_⟩
                      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                      obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hdnzX_p hnz_def idx hidx
                      obtain ⟨_, hy_ne⟩ := hnzX_p _ (List.getElem_mem (hlen_nz ▸ hidx))
                      refine ⟨hx_R, fun h0 => hy_ne ?_⟩
                      have hφ0 : φ ⟨M.toF (nzX[idx]'(hlen_nz ▸ hidx)), hy_R⟩ = 0 := by
                        rw [heq, h0]; exact (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp 0).mpr rfl
                      exact hφ0
                    have hsrc1_of_base : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ}
                        (hK : engM.validFinField K bound),
                        bound0 ≤ bound → hBase ≤ bound → ∀ {a : Fin n → K} {R : Subring F} {φ : R →+* K},
                        TowerSpec engM hK hB a R φ →
                        (∀ u ∈ baseNZ, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) →
                        ∃ (R₁ : Subring F₁) (φ₁ : R₁ →+* K), TowerSpec engM hK hwf₁.towerWF a R₁ φ₁ ∧
                          ∀ u ∈ st₁.nonzeros, ElemDefinedAt engM hK st₁.tower a u ∧
                            ∃ hu : M₁.toF u ∈ R₁, φ₁ ⟨M₁.toF u, hu⟩ ≠ 0 := by
                      intro K _ _ bound hK hb0 hbB a R φ hsp hbase_p
                      have hanc_s := evalAncestorsNZ_sound_pt hsp ancestors hanc_wf
                        (fun anc hanc => le_trans (hanc_h_base anc hanc) hbB) hanc_ev
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))
                      obtain ⟨R₁, φ₁, hsp₁⟩ := hsubPt₁ hK hb0 hsp hanc_s
                      exact ⟨R₁, φ₁, hsp₁, hnz_of_base_aux hK hsp hwf₁ (le_trans hst₁_h_base hbB) hnz1_ev hsp₁
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))⟩
                    have hsrc2_of_base : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ}
                        (hK : engM.validFinField K bound),
                        bound0 ≤ bound → hBase ≤ bound → ∀ {a : Fin n → K} {R : Subring F} {φ : R →+* K},
                        TowerSpec engM hK hB a R φ →
                        (∀ u ∈ baseNZ, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) →
                        st₁.PointOn engM hK a →
                        ∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* K), TowerSpec engM hK hwf₂.towerWF a R₂ φ₂ ∧
                          ∀ u ∈ st₂.nonzeros, ElemDefinedAt engM hK st₂.tower a u ∧
                            ∃ hu : M₂.toF u ∈ R₂, φ₂ ⟨M₂.toF u, hu⟩ ≠ 0 := by
                      intro K _ _ bound hK hb0 hbB a R φ hsp hbase_p hpt1
                      have hanc_s := evalAncestorsNZ_sound_pt hsp ancestors hanc_wf
                        (fun anc hanc => le_trans (hanc_h_base anc hanc) hbB) hanc_ev
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))
                      obtain ⟨R₂, φ₂, hsp₂⟩ := hsubPt₂ hK hb0 hsp hanc_s hpt1
                      exact ⟨R₂, φ₂, hsp₂, hnz_of_base_aux hK hsp hwf₂ (le_trans hst₂_h_base hbB) hnz2_ev hsp₂
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))
                        (fun u hu => hbase_p u (by simp [baseNZ, hu]))⟩
                    -- Extended ancestors with `st₁` for generic specialization of `st₂`:
                    let anc2 := (⟨st₁.shape, st₁.tower, st₁.nonzeros⟩ :
                      Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀)) :: ancestors
                    have hanc2_wf : AncestorsWF M₀ anc2 := fun x hx =>
                      (List.mem_cons.mp hx).elim
                        (fun h => h ▸ ⟨F₁, inferInstance, M₁, hwf₁.towerWF, hwf₁.nonzeros_valid⟩)
                        (hanc_wf x)
                    have hanc2_ev : evalAncestorsNZ eng B anc2 = some (nz1D ++ ancD, dnz1 ++ ancDens) := by
                      simp only [anc2, evalAncestorsNZ]; rw [hnz1_ev, hanc_ev]
                    have hanc2D_ne : ∀ u ∈ nz1D ++ ancD, M.toF u ≠ 0 := fun u hu =>
                      (List.mem_append.mp hu).elim (hnz1D_ne u) (hancD_ne u)
                    have hsubGen2_anc2 : ∀ {Ω : Type} [Field Ω]
                        (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
                        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω},
                        TowerGenSpec eng.charP ι₀ hB a R φ →
                        (∀ anc ∈ anc2,
                          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
                            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
                            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                        ∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* Ω), TowerGenSpec eng.charP ι₀ hwf₂.towerWF a R₂ φ₂ := by
                      intro Ω _ hchar ι₀ a R φ hsp hanc2_nz
                      exact hsubGen₂ hchar hsp
                        (fun anc hanc => hanc2_nz anc (List.mem_cons_of_mem _ hanc))
                        (fun hsp1 => hanc2_nz ⟨st₁.shape, st₁.tower, st₁.nonzeros⟩ (List.mem_cons_self ..) hsp1)
                    -- Helper: from `hsp` + `hanc_pt` + `hpt1` + `hpt2`, deduce `baseNZ` nonzero under `φ`!
                    have hbase_of_pts : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ}
                        (hK : engM.validFinField K bound) {a : Fin n → K} {R : Subring F} {φ : R →+* K},
                        TowerSpec engM hK hB a R φ →
                        (∀ anc ∈ ancestors,
                          ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                            (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                            TowerSpec engM hK hB_a a R_a φ_a ∧
                            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                        st₁.PointOn engM hK a → st₂.PointOn engM hK a →
                        ∀ u ∈ baseNZ, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0 := by
                      intro K _ _ bound hK a R φ hsp hanc_pt hpt1 hpt2
                      obtain ⟨_, _, hsome0, hancD_nz, hancDens_nz⟩ :=
                        evalAncestorsNZ_defined_some hsp ancestors hanc_wf hanc_pt
                      rw [hanc_ev] at hsome0; rcases Option.some.inj hsome0 with ⟨rfl, rfl⟩
                      have haux : ∀ {stX : TowerStratum α₀ n} {FX : Type} [Field FX]
                          {MX : CompFieldModel (stX.tower.field eng.K₀) FX}
                          (hwfX : TowerStratumWFAt M₀ stX FX MX)
                          {nzX dnzX : List (s.Elem α₀)}
                          (hevX : evalListInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) stX.nonzeros = some (nzX, dnzX))
                          (hptX : stX.PointOn engM hK a),
                          (∀ u ∈ nzX, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) ∧
                          (∀ u ∈ dnzX, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) := by
                        intro stX FX _ MX hwfX nzX dnzX hevX hptX
                        obtain ⟨FX', _, MX', hBX', RX', φX', hspX', hnzX', _⟩ := hptX
                        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwfX.towerWF hBX'; cases hinst; cases hM
                        let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                        have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                        obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec stX.tower hsp
                        obtain ⟨_, _, hsome, hd_nz⟩ := evalListInTower_defined_some hsp M_exp hM0 hspX'
                          hlen_v hvars_sp stX.nonzeros hwfX.nonzeros_valid (fun u hu => (hnzX' u hu).1)
                        rw [hevX] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                        obtain ⟨hlen_nz, hnz_eq⟩ := (evalListInTower_sound hsp M_exp hM0 hspX' hlen_v hvars_sp
                          stX.nonzeros hwfX.nonzeros_valid nzX dnzX hevX).2.2
                        refine ⟨fun u hu => ?_, hd_nz⟩
                        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                        have hidx' : idx < stX.nonzeros.length := hlen_nz ▸ hidx
                        obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hd_nz (fun c hc => (hnzX' c hc).1) idx hidx'
                        refine ⟨hy_R, fun h0 => ?_⟩
                        rw [h0] at heq
                        exact (hnzX' _ (List.getElem_mem hidx')).2.choose_spec
                          ((frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm)
                      obtain ⟨hnz1D_nz, hdnz1_nz⟩ := haux hwf₁ hnz1_ev hpt1
                      obtain ⟨hnz2D_nz, hdnz2_nz⟩ := haux hwf₂ hnz2_ev hpt2
                      intro u hu
                      simp only [baseNZ, List.mem_append] at hu
                      rcases hu with ((((h | h) | h) | h) | h) | h
                      · exact hancD_nz u h
                      · exact hancDens_nz u h
                      · exact hnz1D_nz u h
                      · exact hdnz1_nz u h
                      · exact hnz2D_nz u h
                      · exact hdnz2_nz u h
                    -- Identify local `evalGals1` and `evalGals2` with `evalPolyListInTower`:
                    have hevalGals1_eq : ∀ gs, combineSameTowerFuel.evalGals1 eng st₁ s B vars₁ gs =
                        evalPolyListInTower eng.K₀ B vars₁ gs := fun gs => by
                      induction gs with
                      | nil => rfl
                      | cons g rest ihG =>
                          simp only [combineSameTowerFuel.evalGals1, evalPolyListInTower, ihG]
                          cases evalPolyInTower eng.K₀ B vars₁ g with
                          | none => rfl
                          | some p => cases evalPolyListInTower eng.K₀ B vars₁ rest <;> rfl
                    have hevalGals2_eq : ∀ gs, combineSameTowerFuel.evalGals2 eng st₂ s B vars₂ gs =
                        evalPolyListInTower eng.K₀ B vars₂ gs := fun gs => by
                      induction gs with
                      | nil => rfl
                      | cons g rest ihG =>
                          simp only [combineSameTowerFuel.evalGals2, evalPolyListInTower, ihG]
                          cases evalPolyInTower eng.K₀ B vars₂ g with
                          | none => rfl
                          | some p => cases evalPolyListInTower eng.K₀ B vars₂ rest <;> rfl
                    -- Now split on `isTrivialTowerCover st₁` and `isTrivialTowerCover st₂`!
                    by_cases ht12 : (isTrivialTowerCover st₁ && isTrivialTowerCover st₂) = true
                    · -- Branch 1: BOTH `st₁` and `st₂` trivial!
                      simp only [ht12, ↓reduceIte]
                      obtain ⟨ht1, ht2⟩ := Bool.and_eq_true_iff.mp ht12
                      let badIn := (baseNZ.flatMap (elemDenoms eng.K₀ B)).filter fun b => !K_c.isZero b
                      let stOut := trivialTowerStratum eng.K₀ B (badIn ++ baseNZ)
                        (op (st₁.con.headD false) (st₂.con.headD false))
                      have hbad_v : ∀ b ∈ badIn, M.valid b ∧ M.toF b ≠ 0 := by
                        intro b hb
                        obtain ⟨c, hc, hbd⟩ := List.mem_flatMap.mp (List.mem_filter.mp hb).1
                        exact elemDenoms_valid hB c (hbaseNZ_v c hc).1 b hbd
                      have hstOut_wf : TowerStratumWFAt M₀ stOut F M :=
                        trivialTowerStratum_wf hB
                          (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).1) (fun h => (hbaseNZ_v u h).1))
                          (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).2) (fun h => (hbaseNZ_v u h).2)) _
                      constructor
                      · intro st' hst'
                        rcases List.mem_cons.mp hst' with rfl | hbad_in
                        · exact ⟨⟨F, inferInstance, M, hstOut_wf⟩, trivialTowerStratum_coverDefinedOfNZ engM B _ _,
                            le_trans (le_max_right _ _) (le_max_left _ _)⟩
                        · rw [concatWithH_mem] at hbad_in
                          obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                          obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                          obtain ⟨hwf', hcov', hh'⟩ := (hbad_rec b (hbad_v b hb_mem).1 (hbad_v b hb_mem).2).1 st' hst'_in
                          exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _))⟩
                      · intro K _ _ bound hK hb a
                        have hbBase : hBase ≤ bound :=
                          le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
                        constructor
                        · intro st' hst' hpt'
                          rcases List.mem_cons.mp hst' with rfl | hbad_in
                          · obtain ⟨F', _, M', hB', R', φ', hsp', hnz', _⟩ := hpt'
                            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB hB'; cases hinst; cases hM
                            obtain ⟨R₁, φ₁, hsp₁, hnz₁⟩ :=
                              hsrc1_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                (fun u hu => (hnz' u (List.mem_append_right _ hu)).2)
                            obtain ⟨hpt1, hholds1⟩ := isTrivialTowerCover_holds_iff hwf₁ hcov₁
                              (le_trans hst₁_h_base hbBase) ht1 hsp₁ hnz₁
                            obtain ⟨R₂, φ₂, hsp₂, hnz₂⟩ :=
                              hsrc2_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                (fun u hu => (hnz' u (List.mem_append_right _ hu)).2) hpt1
                            obtain ⟨hpt2, hholds2⟩ := isTrivialTowerCover_holds_iff hwf₂ hcov₂
                              (le_trans hst₂_h_base hbBase) ht2 hsp₂ hnz₂
                            refine ⟨hpt1, hpt2, ?_⟩
                            rw [trivialTowerStratum_holds_iff hB
                              (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).1) (fun h => (hbaseNZ_v u h).1))
                              (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).2) (fun h => (hbaseNZ_v u h).2))
                              _ ⟨F, inferInstance, M, hB, R', φ', hsp', hnz', ‹_›⟩]
                            exact hop_iff _ _ _ _ hholds1 hholds2
                          · rw [concatWithH_mem] at hbad_in
                            obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                            obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                            have hb' : max bound0 _ ≤ bound :=
                              max_le (le_trans (le_max_left _ _) hb)
                                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                            exact ((hbad_rec b (hbad_v b hb_mem).1 (hbad_v b hb_mem).2).2 K hK hb' a).1 st' hst'_in hpt'
                        · intro ⟨R, φ, hsp, hdef⟩ hanc_pt hpt1 hpt2
                          have hbase_h : ∀ u ∈ baseNZ, elemHeightTower eng.elemHeight u ≤ bound := fun u hu => by
                            have hstO_le : towerStratumHeight eng.elemHeight stOut ≤ bound :=
                              le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
                            dsimp only [towerStratumHeight, stOut, trivialTowerStratum] at hstO_le
                            exact le_trans ((foldl_max_le _ (badIn ++ baseNZ) _).2 u (List.mem_append_right _ hu))
                              (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ [[]] _).1 hstO_le))
                          rcases list_defined_or_exists_bad_denom hsp baseNZ (fun u hu => (hbaseNZ_v u hu).1) hbase_h with
                            ⟨hbase_def, hbad_def⟩ | ⟨b, hb_mem, _, _, hb_def, hb_R, hb_0⟩
                          · have hbase_nz := hbase_of_pts K hK hsp hanc_pt hpt1 hpt2
                            obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp
                            have hcov_def' : ∀ c ∈ polyX K_c, ElemDefinedAt engM hK B a c := fun c hc => by
                              change c ∈ [K_c.zero, K_c.one] at hc
                              rcases List.mem_cons.mp hc with rfl | hc'
                              · exact h0_def
                              · rw [List.mem_singleton.mp hc']; exact h1_def
                            refine ⟨stOut, List.mem_cons_self .., ⟨F, inferInstance, M, hB, R, φ, hsp,
                              fun u hu => (List.mem_append.mp hu).elim
                                (fun h => hbad_def u (List.mem_filter.mp h).1)
                                (fun h => ⟨hbase_def u h, hbase_nz u h⟩),
                              hcov_def', ?_, poly_mem_subring_of_defined hsp hcov_def', ?_⟩, hdef⟩
                            · intro g hg c hc
                              dsimp only [stOut, trivialTowerStratum] at hg
                              cases hg with | head => cases hc | tail _ h => cases h
                            · have hpx : polyMapSubring φ (M.polyToF (polyX K_c))
                                  (poly_mem_subring_of_defined hsp hcov_def') = Polynomial.X := by
                                ext j; rw [polyMapSubring_coeff, Polynomial.coeff_X]
                                by_cases hj : 1 = j
                                · have hs : (⟨(M.polyToF (polyX K_c)).coeff j,
                                      poly_mem_subring_of_defined hsp hcov_def' j⟩ : R) = 1 :=
                                    Subtype.ext (by dsimp only; rw [M.polyToF_X, Polynomial.coeff_X, if_pos hj]; rfl)
                                  rw [hs, map_one, if_pos hj]
                                · have hs : (⟨(M.polyToF (polyX K_c)).coeff j,
                                      poly_mem_subring_of_defined hsp hcov_def' j⟩ : R) = 0 :=
                                    Subtype.ext (by dsimp only; rw [M.polyToF_X, Polynomial.coeff_X, if_neg hj]; rfl)
                                  rw [hs, map_zero, if_neg hj]
                              change (polyMapSubring φ (M.polyToF (polyX K_c)) _).Separable
                              rw [hpx]; exact Polynomial.separable_X
                          · let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                              let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                              let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                              (max hRecB hSub, subStrats)
                            have hp_mem : fBad b ∈ badIn.map fBad := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                            have hb' : max bound0 (fBad b).1 ≤ bound :=
                              max_le (le_trans (le_max_left _ _) hb)
                                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                            obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                              ((hbad_rec b (hbad_v b hb_mem).1 (hbad_v b hb_mem).2).2 K hK hb' a).2
                                ⟨R, φ, hsp, hdef, hb_def, hb_R, hb_0⟩ hanc_pt hpt1 hpt2
                            exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                    · simp only [ht12, Bool.false_eq_true, ↓reduceIte]
                      by_cases ht1 : isTrivialTowerCover st₁ = true
                      · -- Branch 2: `st₁` trivial, `st₂` nontrivial!
                        simp only [ht1, ↓reduceIte]
                        rw [hevalGals2_eq]
                        cases hcov2_ev : evalPolyInTower eng.K₀ B vars₂ st₂.coverPoly with
                        | none =>
                            refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                            intro ⟨R, φ, hsp, _⟩ _ _ hpt2
                            obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', _, hcov2_pt, _⟩ := hpt2
                            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                            let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                            obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                            obtain ⟨_, _, hsome, _⟩ := evalPolyInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                              hsp2' hlen_v hvars_sp st₂.coverPoly hwf₂.cover_valid hcov2_pt
                            rw [hsome] at hcov2_ev; cases hcov2_ev
                        | some pcov2 =>
                            rcases pcov2 with ⟨cov2D, dcov2⟩
                            cases hgal2_ev : evalPolyListInTower eng.K₀ B vars₂ st₂.galElems with
                            | none =>
                                refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                                intro ⟨R, φ, hsp, _⟩ _ _ hpt2
                                obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', _, _, hgal2_pt, _⟩ := hpt2
                                obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                                let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                                obtain ⟨_, _, hsome, _⟩ := evalPolyListInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                  hsp2' hlen_v hvars_sp st₂.galElems (fun g hg => (hwf₂.gal_valid g hg).1) hgal2_pt
                                rw [hsome] at hgal2_ev; cases hgal2_ev
                            | some pgal2 =>
                                rcases pgal2 with ⟨gals2D, dg2⟩
                                have hcov2D_wf := evalPolyInTower_valid_wf hB hwf₂.towerWF hvars₂_v hwf₂.cover_valid hcov2_ev
                                have hvars2_len : vars₂.length = n := by
                                  dsimp only [vars₂]; unfold BaseTower.varsForSrc
                                  by_cases hp0 : eng.charP = 0
                                  · simp [hp0]
                                  · simp [beq_false_of_ne hp0, B.frobPows_length, st₂.tower.frobPows_length]
                                have hgal2D_wf := evalPolyListInTower_valid_wf hB hwf₂.towerWF ⟨hvars2_len, hvars₂_v⟩
                                  st₂.galElems (fun g hg => (hwf₂.gal_valid g hg).1) hgal2_ev
                                obtain ⟨hcov2D_mon, hcov2D_deg, R_sh2, φ_sh2, hcov2_R_g, hcov2D_map_g, hgals2D_len, hgals2_R_g, hgals2_map_g⟩ :=
                                  evalCov_monic_deg_sep engM hF₀_frob hwf₂ hB hanc2_wf hanc2_ev hanc2D_ne hsubGen2_anc2 hcov2_ev hgal2_ev
                                let disc2 := polyResultant (B.field eng.K₀) cov2D (polyDeriv (B.field eng.K₀) cov2D)
                                have hdisc2_v : M.valid disc2 :=
                                  (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hcov2D_wf.1 (M.polyValid_deriv hcov2D_wf.1)).1
                                by_cases hdd2 : (polyDeg (B.field eng.K₀) cov2D == 0 || (B.field eng.K₀).isZero disc2) = true
                                · dsimp only [disc2] at hdd2
                                  dsimp only
                                  rw [if_pos hdd2]
                                  refine ⟨fun _ h => (by cases h), fun K _ _ bound hK hb a => ⟨fun _ h => (by cases h), ?_⟩⟩
                                  intro ⟨R, φ, hsp, _⟩ _ _ hpt2
                                  exact absurd (evalCov_bad_deg_or_disc_false hwf₂ hsp hpt2 hcov2_ev hcov2D_mon hcov2D_deg hdd2) id
                                · dsimp only [disc2] at hdd2
                                  dsimp only
                                  rw [if_neg hdd2]
                                  have hdisc2_ne : M.toF disc2 ≠ 0 := fun h0 =>
                                    hdd2 (Bool.or_eq_true_iff.mpr (Or.inr ((M.isZero_iff hdisc2_v).mpr h0)))
                                  have hcov2D_sepF : (M.polyToF cov2D).Separable := by
                                    obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                      ((RingHom.id F).comp (⊤ : Subring F).subtype) hcov2D_wf.1 hcov2D_mon hcov2D_deg (fun _ => Subring.mem_top _)
                                    have hsep_id := hiff.mp hdisc2_ne
                                    have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                        (M.polyToF cov2D) (fun _ => Subring.mem_top _) = M.polyToF cov2D := by
                                      ext j; rw [polyMapSubring_coeff]; rfl
                                    rwa [heq_id] at hsep_id
                                  let sd := eng.splitTower B cov2D
                                  let L_c := extField K_c sd.minpoly
                                  let cov2L := cov2D.map (polyC K_c)
                                  have hpb2 := galCover_pullback_wf engM hwf₂ hB cov2D hcov2D_wf.1 hcov2D_mon.ne_zero
                                    hcov2D_sepF hcov2D_deg gals2D hgals2D_len hgal2D_wf.2.1 R_sh2 φ_sh2
                                    hcov2_R_g hcov2D_map_g hgals2_R_g hgals2_map_g cov2D hcov2D_wf.1 hcov2D_mon.ne_zero
                                    hcov2D_sepF (dvd_refl _)
                                  obtain ⟨α_ex, hα_ex_mem, hα_ex_z⟩ := hpb2.1
                                  cases hfind : sd.roots.find? (fun r => L_c.isZero (polyEval L_c cov2L r)) with
                                  | none =>
                                      simp only [L_c, K_c, cov2L] at hfind
                                      exact absurd hα_ex_z (List.find?_eq_none.mp hfind α_ex hα_ex_mem)
                                  | some α₂ =>
                                      obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, _, _, hsd_gal_v, hsd_splits, hsd_nodup, hsd_len⟩ :=
                                        engM.splitTower_spec hB cov2D hcov2D_wf.1 hcov2D_mon.ne_zero hcov2D_sepF
                                      haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
                                      let ML := M.extFieldModel sd.minpoly hm_v
                                      have hα₂_mem : α₂ ∈ sd.roots := List.mem_of_find?_eq_some hfind
                                      have hα₂_z : L_c.isZero (polyEval L_c cov2L α₂) = true :=
                                        @List.find?_some _ (fun r => L_c.isZero (polyEval L_c cov2L r)) _ _ hfind
                                      have hα₂_v : ML.valid α₂ := hroots_v α₂ hα₂_mem
                                      have hcov2L_v : ML.PolyValid cov2L := fun c hc => by
                                        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                                        exact ⟨M.polyValid_C (hcov2D_wf.1 x hx), Or.inr (by rw [M.polyToF_C (hcov2D_wf.1 x hx), Polynomial.natDegree_C]; exact hm_irred.natDegree_pos)⟩
                                      have hcov2L_toF : ML.polyToF cov2L = (M.polyToF cov2D).map (AdjoinRoot.of (M.polyToF sd.minpoly)) := by
                                        ext j; rw [ML.polyToF_coeff, Polynomial.coeff_map, M.polyToF_coeff]
                                        by_cases hj : j < cov2D.length
                                        · have hjL : j < cov2L.length := by simp [cov2L, hj]
                                          rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjL]
                                          simp only [cov2L, List.getElem_map]
                                          simp [ML, CompFieldModel.extFieldModel]
                                          rw [M.polyToF_C (hcov2D_wf.1 _ (List.getElem_mem hj))]; rfl
                                        · have hjL : ¬ j < cov2L.length := by simp [cov2L, hj]
                                          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                                          simp [map_zero]
                                      have hα₂_root : ((M.polyToF cov2D).map (AdjoinRoot.of (M.polyToF sd.minpoly))).eval (ML.toF α₂) = 0 := by
                                        have h1 := ML.polyEval_toF hcov2L_v hα₂_v
                                        have h2 : ML.toF (polyEval L_c cov2L α₂) = 0 := (ML.isZero_iff h1.1).mp hα₂_z
                                        rw [← hcov2L_toF, ← h1.2]; exact h2
                                      obtain ⟨ρ₂, hρ₂_find, hρ₂_eq, hρ₂_closed⟩ := hpb2.2 hm_v hm_irred α₂ hα₂_v hα₂_root
                                      have hm_sep : (M.polyToF sd.minpoly).Separable :=
                                        separable_of_splits_nodup_3 (by simpa only [List.map_map, Function.comp_def] using hsd_splits) hsd_nodup
                                      let b₁ := st₁.con.headD false
                                      let conD := sd.galElems.map fun σ =>
                                        let img2 := polyMod K_c (polyComp K_c α₂ σ) sd.minpoly
                                        let idx2? := (gals2D.zipIdx).findSome? fun (g, idx) =>
                                          if L_c.eq (polyMod K_c (polyComp K_c g α₂) sd.minpoly) img2 then some idx else none
                                        op b₁ (match idx2? with | some i => st₂.con.getD i false | none => false)
                                      have hconD_getD : ∀ i : Fin sd.galElems.length,
                                          conD.getD i.val false = op b₁ (st₂.con.getD (ρ₂ i).val false) := fun i => by
                                        have hlt : i.val < conD.length := by simp [conD]
                                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                                        simp only [Option.getD_some, conD, List.getElem_map]
                                        exact congrArg (fun o => op b₁ (match o with | some j => st₂.con.getD j false | none => false)) (hρ₂_find i)
                                      let discSD := polyResultant K_c sd.minpoly (polyDeriv K_c sd.minpoly)
                                      have hdiscSD_v : M.valid discSD :=
                                        (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hm_v (M.polyValid_deriv hm_v)).1
                                      have hdiscSD_ne : M.toF discSD ≠ 0 := by
                                        obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                          ((RingHom.id F).comp (⊤ : Subring F).subtype) hm_v hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _)
                                        exact hiff.mpr (by
                                          have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                              (M.polyToF sd.minpoly) (fun _ => Subring.mem_top _) = M.polyToF sd.minpoly := by
                                            ext j; rw [polyMapSubring_coeff]; rfl
                                          rwa [heq_id])
                                      let coreNZ := disc2 :: (baseNZ ++ dcov2 ++ dg2)
                                      let sdDens := polyDenoms eng.K₀ B sd.minpoly ++ sd.galElems.flatMap (polyDenoms eng.K₀ B) ++
                                        sd.roots.flatMap (polyDenoms eng.K₀ B) ++ coreNZ.flatMap (elemDenoms eng.K₀ B) ++
                                        polyDenoms eng.K₀ B cov2D ++ gals2D.flatMap (polyDenoms eng.K₀ B)
                                      let badSD := (discSD :: elemDenoms eng.K₀ B discSD ++ sdDens).filter fun b => !K_c.isZero b
                                      let stMain : TowerStratum α₀ n := {
                                        shape := s, tower := B, nonzeros := badSD ++ coreNZ,
                                        coverPoly := sd.minpoly, galElems := sd.galElems, con := conD
                                      }
                                      have hcoreNZ_v : ∀ u ∈ coreNZ, M.valid u ∧ M.toF u ≠ 0 := by
                                        intro u hu
                                        rcases List.mem_cons.mp hu with rfl | hu'
                                        · exact ⟨hdisc2_v, hdisc2_ne⟩
                                        · simp only [List.mem_append] at hu'
                                          rcases hu' with (h | h) | h
                                          · exact hbaseNZ_v u h
                                          · exact hcov2D_wf.2 u h
                                          · exact hgal2D_wf.2.2 u h
                                      have hsdDens_v : ∀ d ∈ sdDens, M.valid d ∧ M.toF d ≠ 0 := by
                                        intro d hd
                                        simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at hd
                                        rcases hd with ((((⟨c, hc, hd'⟩ | ⟨g, hg, c, hc, hd'⟩) | ⟨r, hr, c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨g, hg, c, hc, hd'⟩
                                        · exact elemDenoms_valid hB c (hm_v c hc) d hd'
                                        · exact elemDenoms_valid hB c ((hsd_gal_v g hg).1 c hc) d hd'
                                        · exact elemDenoms_valid hB c ((hroots_v r hr).1 c hc) d hd'
                                        · exact elemDenoms_valid hB c (hcoreNZ_v c hc).1 d hd'
                                        · exact elemDenoms_valid hB c (hcov2D_wf.1 c hc) d hd'
                                        · exact elemDenoms_valid hB c (hgal2D_wf.2.1 g hg c hc) d hd'
                                      have hbadSD_v : ∀ b ∈ badSD, M.valid b ∧ M.toF b ≠ 0 := by
                                        intro b hb
                                        rcases List.mem_cons.mp (List.mem_filter.mp hb).1 with rfl | hb'
                                        · exact ⟨hdiscSD_v, hdiscSD_ne⟩
                                        · rcases List.mem_append.mp hb' with h1 | h2
                                          · exact elemDenoms_valid hB discSD hdiscSD_v b h1
                                          · exact hsdDens_v b h2
                                      have hstMain_wf : TowerStratumWFAt M₀ stMain F M := {
                                        towerWF := hB
                                        nonzeros_valid := fun u hu => (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).1) (fun h => (hcoreNZ_v u h).1)
                                        nonzeros_ne_zero := fun u hu => (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).2) (fun h => (hcoreNZ_v u h).2)
                                        cover_valid := hm_v, cover_monic := hm_mon, cover_irred := hm_irred, cover_sep := hm_sep
                                        gal_valid := hsd_gal_v, gal_splits := hsd_splits, gal_nodup := hsd_nodup, gal_length := hsd_len
                                        con_length := by simp [stMain, conD]
                                        con_closed := fun i j k hconj => by
                                          change conD.getD i.val false = conD.getD k.val false
                                          rw [hconD_getD i, hconD_getD k, hρ₂_closed i j k hconj]
                                      }
                                      have hstMain_cov : CoverDefinedOfNZ engM stMain := by
                                        apply coverDefinedOfNZ_of_denoms hstMain_wf
                                        · intro c hc d hd
                                          have hdv := elemDenoms_valid hB c (hm_v c hc) d hd
                                          have hnz_b : (!K_c.isZero d) = true := by
                                            have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                            change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                          exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                            (by simp [sdDens, polyDenoms]; left; exact ⟨c, hc, hd⟩)), hnz_b⟩)
                                        · intro g hg c hc d hd
                                          have hdv := elemDenoms_valid hB c ((hsd_gal_v g hg).1 c hc) d hd
                                          have hnz_b : (!K_c.isZero d) = true := by
                                            have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                            change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                          exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                            (by simp [sdDens, polyDenoms]; right; left; exact ⟨g, hg, c, hc, hd⟩)), hnz_b⟩)
                                      constructor
                                      · intro st' hst'
                                        rcases List.mem_cons.mp hst' with rfl | hbad_in
                                        · exact ⟨⟨F, inferInstance, M, hstMain_wf⟩, hstMain_cov,
                                            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
                                        · rw [concatWithH_mem] at hbad_in
                                          obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                          obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                          obtain ⟨hwf', hcov', hh'⟩ := (hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).1 st' hst'_in
                                          exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _))⟩
                                      · intro K _ _ bound hK hb a
                                        have hMain_le : max (max (max hBase (max (polyHeightTower eng.elemHeight cov2D)
                                              (elemHeightTower eng.elemHeight disc2)))
                                            (max (polyHeightTower eng.elemHeight sd.minpoly)
                                              (max (polyListHeightTower eng.elemHeight sd.roots)
                                                   (polyListHeightTower eng.elemHeight sd.galElems))))
                                          (max (elemHeightTower eng.elemHeight discSD)
                                            (max (polyListHeightTower eng.elemHeight gals2D)
                                                 (towerStratumHeight eng.elemHeight stMain))) ≤ bound :=
                                          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
                                        have hbBase : hBase ≤ bound :=
                                          le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le))
                                        have hcov2D_h : polyHeightTower eng.elemHeight cov2D ≤ bound :=
                                          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le)))
                                        have hdiscSD_h : elemHeightTower eng.elemHeight discSD ≤ bound :=
                                          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMain_le)
                                        have hgals2D_h : polyListHeightTower eng.elemHeight gals2D ≤ bound :=
                                          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                        have hstM_h : towerStratumHeight eng.elemHeight stMain ≤ bound :=
                                          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                        have hroots_h : polyListHeightTower eng.elemHeight sd.roots ≤ bound :=
                                          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le)))
                                        constructor
                                        · intro st' hst' hpt'
                                          rcases List.mem_cons.mp hst' with rfl | hbad_in
                                          · obtain ⟨F', _, M', hB', R', φ', hsp', hnz', hcov', hgal', hm_R', hm_sep'⟩ := hpt'
                                            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB hB'; cases hinst; cases hM
                                            have hcore_pt := fun u hu => hnz' u (List.mem_append_right _ hu)
                                            obtain ⟨R₁, φ₁, hsp₁, hnz₁⟩ :=
                                              hsrc1_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                                (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hu)))).2)
                                            obtain ⟨hpt1, hholds1⟩ := isTrivialTowerCover_holds_iff hwf₁ hcov₁
                                              (le_trans hst₁_h_base hbBase) ht1 hsp₁ hnz₁
                                            obtain ⟨R₂, φ₂, hsp₂, hnz₂⟩ :=
                                              hsrc2_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                                (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hu)))).2) hpt1
                                            obtain ⟨hpt2, hcov2_def, hgal2_def, hcov2D_R, hcov2_R, hcov2_frob, hcov2D_sepK,
                                              hlen2, hgals2D_R, hgals2_R, hgals2_frob⟩ :=
                                              pullback_pt_setup hwf₂ hcov₂ (le_trans hst₂_h_base hbBase) hB hsp' hsp₂ hnz₂
                                                hcov2_ev hcov2D_mon hcov2D_deg hgal2_ev
                                                (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (by simp [hd]))).2)
                                                (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (by simp [hd]))).2)
                                                (hcore_pt disc2 (List.mem_cons_self ..)).2
                                            refine ⟨hpt1, hpt2, ?_⟩
                                            have hα₂_def : ∀ c ∈ α₂, ElemDefinedAt engM hK B a c := fun c hc => by
                                              have hc_h := le_trans ((foldl_max_le _ α₂ 1).2 c hc)
                                                (le_trans ((foldl_max_le _ sd.roots 1).2 α₂ hα₂_mem) hroots_h)
                                              apply elemDefinedAt_of_elemDenoms hsp' c (hα₂_v.1 c hc) hc_h
                                              intro d hd
                                              have hdv := elemDenoms_valid hB c (hα₂_v.1 c hc) d hd
                                              have hnz_b : (!K_c.isZero d) = true := by
                                                have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                                change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                              exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                                (by simp [sdDens, polyDenoms]; right; right; left; exact ⟨α₂, hα₂_mem, c, hc, hd⟩)), hnz_b⟩))).2
                                            obtain ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩ :=
                                              exists_frob_root_main hstMain_wf hsp' hnz' hcov' hgal' hm_R' hm_sep'
                                            have hpb_holds2 := galCover_pullback_holds hwf₂ hB hsp' hsp₂
                                              hnz₂ hcov2_def hgal2_def (engM.charP_K hK) _
                                              cov2D hcov2D_wf.1 hcov2D_R hcov2_R hcov2_frob hcov2D_sepK
                                              gals2D hlen2 hgals2D_R hgals2_R hgals2_frob
                                              sd.minpoly hm_v hm_mon hm_irred hm_R' sd.galElems hsd_gal_R
                                              α₂ (poly_mem_subring_of_defined hsp' hα₂_def) hα₂_root ρ₂ hρ₂_eq β hβ_root i_sd hβ_frob'
                                            change stMain.Holds engM hK a ↔ _
                                            rw [hmain_iff, hconD_getD i_sd]
                                            exact hop_iff b₁ (st₂.con.getD (ρ₂ i_sd).val false) _ _ hholds1 hpb_holds2
                                          · rw [concatWithH_mem] at hbad_in
                                            obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                            obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                            have hb' : max bound0 _ ≤ bound :=
                                              max_le (le_trans (le_max_left _ _) hb)
                                                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                            exact ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).1 st' hst'_in hpt'
                                        · intro ⟨R, φ, hsp, hdef⟩ hanc_pt hpt1 hpt2
                                          let allItems := discSD :: (sd.minpoly ++ sd.galElems.flatten ++ sd.roots.flatten ++
                                            coreNZ ++ cov2D ++ gals2D.flatten)
                                          have hall_v : ∀ e ∈ allItems, M.valid e := by
                                            intro e he
                                            rcases List.mem_cons.mp he with rfl | he'
                                            · exact hdiscSD_v
                                            · simp only [List.mem_append, List.mem_flatten] at he'
                                              rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                              · exact hm_v e h
                                              · exact (hsd_gal_v g hg).1 e hc
                                              · exact (hroots_v r hr).1 e hc
                                              · exact (hcoreNZ_v e h).1
                                              · exact hcov2D_wf.1 e h
                                              · exact hgal2D_wf.2.1 g hg e hc
                                          have hall_h : ∀ e ∈ allItems, elemHeightTower eng.elemHeight e ≤ bound := by
                                            intro e he
                                            rcases List.mem_cons.mp he with rfl | he'
                                            · exact hdiscSD_h
                                            · simp only [List.mem_append, List.mem_flatten] at he'
                                              rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                              · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                exact le_trans ((foldl_max_le _ sd.minpoly 1).2 e h)
                                                  (le_trans (le_max_right _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
                                              · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                  ((foldl_max_le (polyHeightTower eng.elemHeight) sd.galElems _).2 g hg |>.trans hstM_h)
                                              · exact le_trans ((foldl_max_le _ r 1).2 e hc)
                                                  (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
                                              · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                exact le_trans ((foldl_max_le _ (badSD ++ coreNZ) _).2 e (List.mem_append_right _ h))
                                                  (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
                                              · exact le_trans ((foldl_max_le _ cov2D 1).2 e h) hcov2D_h
                                              · exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                  (le_trans ((foldl_max_le _ gals2D 1).2 g hg) hgals2D_h)
                                          have hden_sub : ∀ d ∈ allItems.flatMap (elemDenoms eng.K₀ B),
                                              d ∈ elemDenoms eng.K₀ B discSD ++ sdDens := by
                                            intro d hd
                                            obtain ⟨e, he, hd'⟩ := List.mem_flatMap.mp hd
                                            rcases List.mem_cons.mp he with rfl | he'
                                            · exact List.mem_append_left _ hd'
                                            · apply List.mem_append_right
                                              simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms]
                                              simp only [List.mem_append, List.mem_flatten] at he'
                                              rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e, h, hd'⟩))))
                                              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨g, hg, e, hc, hd'⟩))))
                                              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, e, hc, hd'⟩)))
                                              · exact Or.inl (Or.inl (Or.inr ⟨e, h, hd'⟩))
                                              · exact Or.inl (Or.inr ⟨e, h, hd'⟩)
                                              · exact Or.inr ⟨g, hg, e, hc, hd'⟩
                                          have hden_sup : ∀ d ∈ elemDenoms eng.K₀ B discSD ++ sdDens,
                                              d ∈ allItems.flatMap (elemDenoms eng.K₀ B) := by
                                            intro d hd
                                            rcases List.mem_append.mp hd with h1 | h2
                                            · exact List.mem_flatMap.mpr ⟨discSD, List.mem_cons_self .., h1⟩
                                            · simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at h2
                                              rcases h2 with ((((⟨e, h, hd'⟩ | ⟨g, hg, e, hc, hd'⟩) | ⟨r, hr, e, hc, hd'⟩) | ⟨e, h, hd'⟩) | ⟨e, h, hd'⟩) | ⟨g, hg, e, hc, hd'⟩
                                              · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp [h]), hd'⟩
                                              · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩), hd'⟩
                                              · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; left; exact ⟨r, hr, hc⟩), hd'⟩
                                              · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h), hd'⟩
                                              · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; left; exact h), hd'⟩
                                              · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; right; exact ⟨g, hg, hc⟩), hd'⟩
                                          rcases list_defined_or_exists_bad_denom hsp allItems hall_v hall_h with
                                            ⟨hall_def, hden_def⟩ | ⟨b, hb_f, _, _, hb_def, hb_R, hb_0⟩
                                          · have hdiscSD_def : ElemDefinedAt engM hK B a discSD := hall_def discSD (List.mem_cons_self ..)
                                            have hdiscSD_R : M.toF discSD ∈ R := ElemDefinedAt.mem_subring hsp hdiscSD_def
                                            by_cases hdiscSD_z : φ ⟨M.toF discSD, hdiscSD_R⟩ = 0
                                            · have hnz_b : (!K_c.isZero discSD) = true := by
                                                have hz : (B.field eng.K₀).isZero discSD = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdiscSD_v).not.mpr hdiscSD_ne)
                                                change (!((B.field eng.K₀).isZero discSD)) = true; rw [hz]; rfl
                                              have hmem_b : discSD ∈ badSD := List.mem_filter.mpr ⟨List.mem_cons_self .., hnz_b⟩
                                              let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                                let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                                                let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                                  combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                                                (max hRecB hSub, subStrats)
                                              have hp_mem : fBad discSD ∈ badSD.map fBad := List.mem_map.mpr ⟨discSD, hmem_b, rfl⟩
                                              have hb' : max bound0 (fBad discSD).1 ≤ bound :=
                                                max_le (le_trans (le_max_left _ _) hb)
                                                  (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                              obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                                ((hbad_rec discSD hdiscSD_v hdiscSD_ne).2 K hK hb' a).2
                                                  ⟨R, φ, hsp, hdef, hdiscSD_def, hdiscSD_R, hdiscSD_z⟩ hanc_pt hpt1 hpt2
                                              exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                                            · have hm_def : ∀ c ∈ sd.minpoly, ElemDefinedAt engM hK B a c :=
                                                fun c hc => hall_def c (List.mem_cons_of_mem _ (by simp [hc]))
                                              have hgal_def : ∀ g ∈ sd.galElems, ∀ c ∈ g, ElemDefinedAt engM hK B a c :=
                                                fun g hg c hc => hall_def c (List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩))
                                              have hm_R : ∀ j, (M.polyToF sd.minpoly).coeff j ∈ R := poly_mem_subring_of_defined hsp hm_def
                                              obtain ⟨_, _, hdiscSD_iff⟩ := polyResultant_deriv_sep_iff φ hm_v hm_mon hm_irred.natDegree_pos hm_R
                                              have hm_sepK : (polyMapSubring φ (M.polyToF sd.minpoly) hm_R).Separable := hdiscSD_iff.mp hdiscSD_z
                                              have hbase_nz := hbase_of_pts K hK hsp hanc_pt hpt1 hpt2
                                              obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', _, hcov2_pt, hgal2_pt, hcov2_R2, hcov2_sep2⟩ := hpt2
                                              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                                              let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                              have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                                              obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                                              obtain ⟨_, _, hsome3, hden2_nz⟩ := evalPolyInTower_defined_some hsp M_exp hM0 hsp2'
                                                hlen_v hvars_sp st₂.coverPoly hwf₂.cover_valid hcov2_pt
                                              rw [hcov2_ev] at hsome3; rcases Option.some.inj hsome3 with ⟨rfl, rfl⟩
                                              obtain ⟨_, _, hsome4, hden3_nz⟩ := evalPolyListInTower_defined_some hsp M_exp hM0 hsp2'
                                                hlen_v hvars_sp st₂.galElems (fun g hg => (hwf₂.gal_valid g hg).1) hgal2_pt
                                              rw [hgal2_ev] at hsome4; rcases Option.some.inj hsome4 with ⟨rfl, rfl⟩
                                              obtain ⟨hcov2D_R, hcov2_R', hcov2_mapK⟩ := (evalPolyInTower_sound hsp M_exp hM0 hsp2' hlen_v hvars_sp
                                                st₂.coverPoly hwf₂.cover_valid cov2D dcov2 hcov2_ev).2.2.2 hden2_nz hcov2_pt
                                              have hcov2D_sepK : (polyMapSubring φ (M.polyToF cov2D) hcov2D_R).Separable := by
                                                rw [hcov2_mapK, polyMapSubring_proof_irrel _ _ hcov2_R' hcov2_R2]
                                                have h1 : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ2')
                                                    (M₂.polyToF st₂.coverPoly) hcov2_R2 =
                                                    (polyMapSubring φ2' (M₂.polyToF st₂.coverPoly) hcov2_R2).map (frobPowHom (engM.charP_K hK) M_exp) := by
                                                  unfold polyMapSubring; rw [Polynomial.map_map]
                                                rw [h1]; exact hcov2_sep2.map
                                              obtain ⟨_, hdisc2_R, hdisc2_iff⟩ := polyResultant_deriv_sep_iff φ hcov2D_wf.1 hcov2D_mon hcov2D_deg hcov2D_R
                                              refine ⟨stMain, List.mem_cons_self .., ⟨F, inferInstance, M, hB, R, φ, hsp,
                                                fun u hu => (List.mem_append.mp hu).elim
                                                  (fun h1 => by
                                                    rcases List.mem_cons.mp (List.mem_filter.mp h1).1 with rfl | h1''
                                                    · exact ⟨hdiscSD_def, hdiscSD_R, hdiscSD_z⟩
                                                    · exact hden_def u (hden_sup u h1''))
                                                  (fun h2 => ⟨hall_def u (List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h2)), by
                                                    rcases List.mem_cons.mp h2 with rfl | h2'
                                                    · exact ⟨hdisc2_R, hdisc2_iff.mpr hcov2D_sepK⟩
                                                    · simp only [List.mem_append] at h2'
                                                      rcases h2' with (h | h) | h
                                                      · exact hbase_nz u h
                                                      · exact hden2_nz u h
                                                      · exact hden3_nz u h⟩),
                                                hm_def, hgal_def, hm_R, hm_sepK⟩, hdef⟩
                                          · obtain ⟨hb_in, hb_nz_b⟩ := List.mem_filter.mp hb_f
                                            have hb_mem : b ∈ badSD := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (hden_sub b hb_in), hb_nz_b⟩
                                            let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                              let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                                              let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                                combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                                              (max hRecB hSub, subStrats)
                                            have hp_mem : fBad b ∈ badSD.map fBad := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                                            have hb' : max bound0 (fBad b).1 ≤ bound :=
                                              max_le (le_trans (le_max_left _ _) hb)
                                                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                            obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                              ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).2
                                                ⟨R, φ, hsp, hdef, hb_def, hb_R, hb_0⟩ hanc_pt hpt1 hpt2
                                            exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                      · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
                        by_cases ht2 : isTrivialTowerCover st₂ = true
                        · -- Branch 3: `st₂` trivial, `st₁` nontrivial!
                          simp only [ht2, ↓reduceIte]
                          rw [hevalGals1_eq]
                          cases hcov1_ev : evalPolyInTower eng.K₀ B vars₁ st₁.coverPoly with
                          | none =>
                              refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                              intro ⟨R, φ, hsp, _⟩ _ hpt1 _
                              obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', _, hcov1_pt, _⟩ := hpt1
                              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
                              let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                              obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
                              obtain ⟨_, _, hsome, _⟩ := evalPolyInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                hsp1' hlen_v hvars_sp st₁.coverPoly hwf₁.cover_valid hcov1_pt
                              rw [hsome] at hcov1_ev; cases hcov1_ev
                          | some pcov1 =>
                              rcases pcov1 with ⟨cov1D, dcov1⟩
                              cases hgal1_ev : evalPolyListInTower eng.K₀ B vars₁ st₁.galElems with
                              | none =>
                                  refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                                  intro ⟨R, φ, hsp, _⟩ _ hpt1 _
                                  obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', _, _, hgal1_pt, _⟩ := hpt1
                                  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
                                  let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
                                  obtain ⟨_, _, hsome, _⟩ := evalPolyListInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                    hsp1' hlen_v hvars_sp st₁.galElems (fun g hg => (hwf₁.gal_valid g hg).1) hgal1_pt
                                  rw [hsome] at hgal1_ev; cases hgal1_ev
                              | some pgal1 =>
                                  rcases pgal1 with ⟨gals1D, dg1⟩
                                  have hcov1D_wf := evalPolyInTower_valid_wf hB hwf₁.towerWF hvars₁_v hwf₁.cover_valid hcov1_ev
                                  have hvars1_len : vars₁.length = n := by
                                    dsimp only [vars₁]; unfold BaseTower.varsForSrc
                                    by_cases hp0 : eng.charP = 0
                                    · simp [hp0]
                                    · simp [beq_false_of_ne hp0, B.frobPows_length, st₁.tower.frobPows_length]
                                  have hgal1D_wf := evalPolyListInTower_valid_wf hB hwf₁.towerWF ⟨hvars1_len, hvars₁_v⟩
                                    st₁.galElems (fun g hg => (hwf₁.gal_valid g hg).1) hgal1_ev
                                  obtain ⟨hcov1D_mon, hcov1D_deg, R_sh1, φ_sh1, hcov1_R_g, hcov1D_map_g, hgals1D_len, hgals1_R_g, hgals1_map_g⟩ :=
                                    evalCov_monic_deg_sep engM hF₀_frob hwf₁ hB hanc_wf hanc_ev hancD_ne hsubGen₁ hcov1_ev hgal1_ev
                                  let disc1 := polyResultant (B.field eng.K₀) cov1D (polyDeriv (B.field eng.K₀) cov1D)
                                  have hdisc1_v : M.valid disc1 :=
                                    (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hcov1D_wf.1 (M.polyValid_deriv hcov1D_wf.1)).1
                                  by_cases hdd1 : (polyDeg (B.field eng.K₀) cov1D == 0 || (B.field eng.K₀).isZero disc1) = true
                                  · dsimp only [disc1] at hdd1
                                    dsimp only
                                    rw [if_pos hdd1]
                                    refine ⟨fun _ h => (by cases h), fun K _ _ bound hK hb a => ⟨fun _ h => (by cases h), ?_⟩⟩
                                    intro ⟨R, φ, hsp, _⟩ _ hpt1 _
                                    exact absurd (evalCov_bad_deg_or_disc_false hwf₁ hsp hpt1 hcov1_ev hcov1D_mon hcov1D_deg hdd1) id
                                  · dsimp only [disc1] at hdd1
                                    dsimp only
                                    rw [if_neg hdd1]
                                    have hdisc1_ne : M.toF disc1 ≠ 0 := fun h0 =>
                                      hdd1 (Bool.or_eq_true_iff.mpr (Or.inr ((M.isZero_iff hdisc1_v).mpr h0)))
                                    have hcov1D_sepF : (M.polyToF cov1D).Separable := by
                                      obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                        ((RingHom.id F).comp (⊤ : Subring F).subtype) hcov1D_wf.1 hcov1D_mon hcov1D_deg (fun _ => Subring.mem_top _)
                                      have hsep_id := hiff.mp hdisc1_ne
                                      have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                          (M.polyToF cov1D) (fun _ => Subring.mem_top _) = M.polyToF cov1D := by
                                        ext j; rw [polyMapSubring_coeff]; rfl
                                      rwa [heq_id] at hsep_id
                                    let sd := eng.splitTower B cov1D
                                    let L_c := extField K_c sd.minpoly
                                    let cov1L := cov1D.map (polyC K_c)
                                    have hpb1 := galCover_pullback_wf engM hwf₁ hB cov1D hcov1D_wf.1 hcov1D_mon.ne_zero
                                      hcov1D_sepF hcov1D_deg gals1D hgals1D_len hgal1D_wf.2.1 R_sh1 φ_sh1
                                      hcov1_R_g hcov1D_map_g hgals1_R_g hgals1_map_g cov1D hcov1D_wf.1 hcov1D_mon.ne_zero
                                      hcov1D_sepF (dvd_refl _)
                                    obtain ⟨α_ex, hα_ex_mem, hα_ex_z⟩ := hpb1.1
                                    cases hfind : sd.roots.find? (fun r => L_c.isZero (polyEval L_c cov1L r)) with
                                    | none =>
                                        simp only [L_c, K_c, cov1L] at hfind
                                        exact absurd hα_ex_z (List.find?_eq_none.mp hfind α_ex hα_ex_mem)
                                    | some α₁ =>
                                        obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, _, _, hsd_gal_v, hsd_splits, hsd_nodup, hsd_len⟩ :=
                                          engM.splitTower_spec hB cov1D hcov1D_wf.1 hcov1D_mon.ne_zero hcov1D_sepF
                                        haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
                                        let ML := M.extFieldModel sd.minpoly hm_v
                                        have hα₁_mem : α₁ ∈ sd.roots := List.mem_of_find?_eq_some hfind
                                        have hα₁_z : L_c.isZero (polyEval L_c cov1L α₁) = true :=
                                          @List.find?_some _ (fun r => L_c.isZero (polyEval L_c cov1L r)) _ _ hfind
                                        have hα₁_v : ML.valid α₁ := hroots_v α₁ hα₁_mem
                                        have hcov1L_v : ML.PolyValid cov1L := fun c hc => by
                                          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                                          exact ⟨M.polyValid_C (hcov1D_wf.1 x hx), Or.inr (by rw [M.polyToF_C (hcov1D_wf.1 x hx), Polynomial.natDegree_C]; exact hm_irred.natDegree_pos)⟩
                                        have hcov1L_toF : ML.polyToF cov1L = (M.polyToF cov1D).map (AdjoinRoot.of (M.polyToF sd.minpoly)) := by
                                          ext j; rw [ML.polyToF_coeff, Polynomial.coeff_map, M.polyToF_coeff]
                                          by_cases hj : j < cov1D.length
                                          · have hjL : j < cov1L.length := by simp [cov1L, hj]
                                            rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjL]
                                            simp only [cov1L, List.getElem_map]
                                            simp [ML, CompFieldModel.extFieldModel]
                                            rw [M.polyToF_C (hcov1D_wf.1 _ (List.getElem_mem hj))]; rfl
                                          · have hjL : ¬ j < cov1L.length := by simp [cov1L, hj]
                                            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                                            simp [map_zero]
                                        have hα₁_root : ((M.polyToF cov1D).map (AdjoinRoot.of (M.polyToF sd.minpoly))).eval (ML.toF α₁) = 0 := by
                                          have h1 := ML.polyEval_toF hcov1L_v hα₁_v
                                          have h2 : ML.toF (polyEval L_c cov1L α₁) = 0 := (ML.isZero_iff h1.1).mp hα₁_z
                                          rw [← hcov1L_toF, ← h1.2]; exact h2
                                        obtain ⟨ρ₁, hρ₁_find, hρ₁_eq, hρ₁_closed⟩ := hpb1.2 hm_v hm_irred α₁ hα₁_v hα₁_root
                                        have hm_sep : (M.polyToF sd.minpoly).Separable :=
                                          separable_of_splits_nodup_3 (by simpa only [List.map_map, Function.comp_def] using hsd_splits) hsd_nodup
                                        let b₂ := st₂.con.headD false
                                        let conD := sd.galElems.map fun σ =>
                                          let img1 := polyMod K_c (polyComp K_c α₁ σ) sd.minpoly
                                          let idx1? := (gals1D.zipIdx).findSome? fun (g, idx) =>
                                            if L_c.eq (polyMod K_c (polyComp K_c g α₁) sd.minpoly) img1 then some idx else none
                                          op (match idx1? with | some i => st₁.con.getD i false | none => false) b₂
                                        have hconD_getD : ∀ i : Fin sd.galElems.length,
                                            conD.getD i.val false = op (st₁.con.getD (ρ₁ i).val false) b₂ := fun i => by
                                          have hlt : i.val < conD.length := by simp [conD]
                                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                                          simp only [Option.getD_some, conD, List.getElem_map]
                                          exact congrArg (fun o => op (match o with | some j => st₁.con.getD j false | none => false) b₂) (hρ₁_find i)
                                        let discSD := polyResultant K_c sd.minpoly (polyDeriv K_c sd.minpoly)
                                        have hdiscSD_v : M.valid discSD :=
                                          (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hm_v (M.polyValid_deriv hm_v)).1
                                        have hdiscSD_ne : M.toF discSD ≠ 0 := by
                                          obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                            ((RingHom.id F).comp (⊤ : Subring F).subtype) hm_v hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _)
                                          exact hiff.mpr (by
                                            have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                                (M.polyToF sd.minpoly) (fun _ => Subring.mem_top _) = M.polyToF sd.minpoly := by
                                              ext j; rw [polyMapSubring_coeff]; rfl
                                            rwa [heq_id])
                                        let coreNZ := disc1 :: (baseNZ ++ dcov1 ++ dg1)
                                        let sdDens := polyDenoms eng.K₀ B sd.minpoly ++ sd.galElems.flatMap (polyDenoms eng.K₀ B) ++
                                          sd.roots.flatMap (polyDenoms eng.K₀ B) ++ coreNZ.flatMap (elemDenoms eng.K₀ B) ++
                                          polyDenoms eng.K₀ B cov1D ++ gals1D.flatMap (polyDenoms eng.K₀ B)
                                        let badSD := (discSD :: elemDenoms eng.K₀ B discSD ++ sdDens).filter fun b => !K_c.isZero b
                                        let stMain : TowerStratum α₀ n := {
                                          shape := s, tower := B, nonzeros := badSD ++ coreNZ,
                                          coverPoly := sd.minpoly, galElems := sd.galElems, con := conD
                                        }
                                        have hcoreNZ_v : ∀ u ∈ coreNZ, M.valid u ∧ M.toF u ≠ 0 := by
                                          intro u hu
                                          rcases List.mem_cons.mp hu with rfl | hu'
                                          · exact ⟨hdisc1_v, hdisc1_ne⟩
                                          · simp only [List.mem_append] at hu'
                                            rcases hu' with (h | h) | h
                                            · exact hbaseNZ_v u h
                                            · exact hcov1D_wf.2 u h
                                            · exact hgal1D_wf.2.2 u h
                                        have hsdDens_v : ∀ d ∈ sdDens, M.valid d ∧ M.toF d ≠ 0 := by
                                          intro d hd
                                          simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at hd
                                          rcases hd with ((((⟨c, hc, hd'⟩ | ⟨g, hg, c, hc, hd'⟩) | ⟨r, hr, c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨g, hg, c, hc, hd'⟩
                                          · exact elemDenoms_valid hB c (hm_v c hc) d hd'
                                          · exact elemDenoms_valid hB c ((hsd_gal_v g hg).1 c hc) d hd'
                                          · exact elemDenoms_valid hB c ((hroots_v r hr).1 c hc) d hd'
                                          · exact elemDenoms_valid hB c (hcoreNZ_v c hc).1 d hd'
                                          · exact elemDenoms_valid hB c (hcov1D_wf.1 c hc) d hd'
                                          · exact elemDenoms_valid hB c (hgal1D_wf.2.1 g hg c hc) d hd'
                                        have hbadSD_v : ∀ b ∈ badSD, M.valid b ∧ M.toF b ≠ 0 := by
                                          intro b hb
                                          rcases List.mem_cons.mp (List.mem_filter.mp hb).1 with rfl | hb'
                                          · exact ⟨hdiscSD_v, hdiscSD_ne⟩
                                          · rcases List.mem_append.mp hb' with h1 | h2
                                            · exact elemDenoms_valid hB discSD hdiscSD_v b h1
                                            · exact hsdDens_v b h2
                                        have hstMain_wf : TowerStratumWFAt M₀ stMain F M := {
                                          towerWF := hB
                                          nonzeros_valid := fun u hu => (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).1) (fun h => (hcoreNZ_v u h).1)
                                          nonzeros_ne_zero := fun u hu => (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).2) (fun h => (hcoreNZ_v u h).2)
                                          cover_valid := hm_v, cover_monic := hm_mon, cover_irred := hm_irred, cover_sep := hm_sep
                                          gal_valid := hsd_gal_v, gal_splits := hsd_splits, gal_nodup := hsd_nodup, gal_length := hsd_len
                                          con_length := by simp [stMain, conD]
                                          con_closed := fun i j k hconj => by
                                            change conD.getD i.val false = conD.getD k.val false
                                            rw [hconD_getD i, hconD_getD k, hρ₁_closed i j k hconj]
                                        }
                                        have hstMain_cov : CoverDefinedOfNZ engM stMain := by
                                          apply coverDefinedOfNZ_of_denoms hstMain_wf
                                          · intro c hc d hd
                                            have hdv := elemDenoms_valid hB c (hm_v c hc) d hd
                                            have hnz_b : (!K_c.isZero d) = true := by
                                              have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                              change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                            exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                              (by simp [sdDens, polyDenoms]; left; exact ⟨c, hc, hd⟩)), hnz_b⟩)
                                          · intro g hg c hc d hd
                                            have hdv := elemDenoms_valid hB c ((hsd_gal_v g hg).1 c hc) d hd
                                            have hnz_b : (!K_c.isZero d) = true := by
                                              have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                              change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                            exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                              (by simp [sdDens, polyDenoms]; right; left; exact ⟨g, hg, c, hc, hd⟩)), hnz_b⟩)
                                        constructor
                                        · intro st' hst'
                                          rcases List.mem_cons.mp hst' with rfl | hbad_in
                                          · exact ⟨⟨F, inferInstance, M, hstMain_wf⟩, hstMain_cov,
                                              le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
                                          · rw [concatWithH_mem] at hbad_in
                                            obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                            obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                            obtain ⟨hwf', hcov', hh'⟩ := (hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).1 st' hst'_in
                                            exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _))⟩
                                        · intro K _ _ bound hK hb a
                                          have hMain_le : max (max (max hBase (max (polyHeightTower eng.elemHeight cov1D)
                                                (elemHeightTower eng.elemHeight disc1)))
                                              (max (polyHeightTower eng.elemHeight sd.minpoly)
                                                (max (polyListHeightTower eng.elemHeight sd.roots)
                                                     (polyListHeightTower eng.elemHeight sd.galElems))))
                                            (max (elemHeightTower eng.elemHeight discSD)
                                              (max (polyListHeightTower eng.elemHeight gals1D)
                                                   (towerStratumHeight eng.elemHeight stMain))) ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
                                          have hbBase : hBase ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le))
                                          have hcov1D_h : polyHeightTower eng.elemHeight cov1D ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le)))
                                          have hdiscSD_h : elemHeightTower eng.elemHeight discSD ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMain_le)
                                          have hgals1D_h : polyListHeightTower eng.elemHeight gals1D ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                          have hstM_h : towerStratumHeight eng.elemHeight stMain ≤ bound :=
                                            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                          have hroots_h : polyListHeightTower eng.elemHeight sd.roots ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le)))
                                          constructor
                                          · intro st' hst' hpt'
                                            rcases List.mem_cons.mp hst' with rfl | hbad_in
                                            · obtain ⟨F', _, M', hB', R', φ', hsp', hnz', hcov', hgal', hm_R', hm_sep'⟩ := hpt'
                                              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB hB'; cases hinst; cases hM
                                              have hcore_pt := fun u hu => hnz' u (List.mem_append_right _ hu)
                                              obtain ⟨R₁, φ₁, hsp₁, hnz₁⟩ :=
                                                hsrc1_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                                  (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hu)))).2)
                                              obtain ⟨hpt1, hcov1_def, hgal1_def, hcov1D_R, hcov1_R, hcov1_frob, hcov1D_sepK,
                                                hlen1, hgals1D_R, hgals1_R, hgals1_frob⟩ :=
                                                pullback_pt_setup hwf₁ hcov₁ (le_trans hst₁_h_base hbBase) hB hsp' hsp₁ hnz₁
                                                  hcov1_ev hcov1D_mon hcov1D_deg hgal1_ev
                                                  (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (by simp [hd]))).2)
                                                  (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (by simp [hd]))).2)
                                                  (hcore_pt disc1 (List.mem_cons_self ..)).2
                                              obtain ⟨R₂, φ₂, hsp₂, hnz₂⟩ :=
                                                hsrc2_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                                  (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hu)))).2) hpt1
                                              obtain ⟨hpt2, hholds2⟩ := isTrivialTowerCover_holds_iff hwf₂ hcov₂
                                                (le_trans hst₂_h_base hbBase) ht2 hsp₂ hnz₂
                                              refine ⟨hpt1, hpt2, ?_⟩
                                              have hα₁_def : ∀ c ∈ α₁, ElemDefinedAt engM hK B a c := fun c hc => by
                                                have hc_h := le_trans ((foldl_max_le _ α₁ 1).2 c hc)
                                                  (le_trans ((foldl_max_le _ sd.roots 1).2 α₁ hα₁_mem) hroots_h)
                                                apply elemDefinedAt_of_elemDenoms hsp' c (hα₁_v.1 c hc) hc_h
                                                intro d hd
                                                have hdv := elemDenoms_valid hB c (hα₁_v.1 c hc) d hd
                                                have hnz_b : (!K_c.isZero d) = true := by
                                                  have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                                  change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                                exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                                  (by simp [sdDens, polyDenoms]; right; right; left; exact ⟨α₁, hα₁_mem, c, hc, hd⟩)), hnz_b⟩))).2
                                              obtain ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩ :=
                                                exists_frob_root_main hstMain_wf hsp' hnz' hcov' hgal' hm_R' hm_sep'
                                              have hpb_holds1 := galCover_pullback_holds hwf₁ hB hsp' hsp₁
                                                hnz₁ hcov1_def hgal1_def (engM.charP_K hK) _
                                                cov1D hcov1D_wf.1 hcov1D_R hcov1_R hcov1_frob hcov1D_sepK
                                                gals1D hlen1 hgals1D_R hgals1_R hgals1_frob
                                                sd.minpoly hm_v hm_mon hm_irred hm_R' sd.galElems hsd_gal_R
                                                α₁ (poly_mem_subring_of_defined hsp' hα₁_def) hα₁_root ρ₁ hρ₁_eq β hβ_root i_sd hβ_frob'
                                              change stMain.Holds engM hK a ↔ _
                                              rw [hmain_iff, hconD_getD i_sd]
                                              exact hop_iff (st₁.con.getD (ρ₁ i_sd).val false) b₂ _ _ hpb_holds1 hholds2
                                            · rw [concatWithH_mem] at hbad_in
                                              obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                              obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                              have hb' : max bound0 _ ≤ bound :=
                                                max_le (le_trans (le_max_left _ _) hb)
                                                  (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                              exact ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).1 st' hst'_in hpt'
                                          · intro ⟨R, φ, hsp, hdef⟩ hanc_pt hpt1 hpt2
                                            let allItems := discSD :: (sd.minpoly ++ sd.galElems.flatten ++ sd.roots.flatten ++
                                              coreNZ ++ cov1D ++ gals1D.flatten)
                                            have hall_v : ∀ e ∈ allItems, M.valid e := by
                                              intro e he
                                              rcases List.mem_cons.mp he with rfl | he'
                                              · exact hdiscSD_v
                                              · simp only [List.mem_append, List.mem_flatten] at he'
                                                rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                                · exact hm_v e h
                                                · exact (hsd_gal_v g hg).1 e hc
                                                · exact (hroots_v r hr).1 e hc
                                                · exact (hcoreNZ_v e h).1
                                                · exact hcov1D_wf.1 e h
                                                · exact hgal1D_wf.2.1 g hg e hc
                                            have hall_h : ∀ e ∈ allItems, elemHeightTower eng.elemHeight e ≤ bound := by
                                              intro e he
                                              rcases List.mem_cons.mp he with rfl | he'
                                              · exact hdiscSD_h
                                              · simp only [List.mem_append, List.mem_flatten] at he'
                                                rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                                · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                  exact le_trans ((foldl_max_le _ sd.minpoly 1).2 e h)
                                                    (le_trans (le_max_right _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
                                                · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                  exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                    ((foldl_max_le (polyHeightTower eng.elemHeight) sd.galElems _).2 g hg |>.trans hstM_h)
                                                · exact le_trans ((foldl_max_le _ r 1).2 e hc)
                                                    (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
                                                · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                  exact le_trans ((foldl_max_le _ (badSD ++ coreNZ) _).2 e (List.mem_append_right _ h))
                                                    (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
                                                · exact le_trans ((foldl_max_le _ cov1D 1).2 e h) hcov1D_h
                                                · exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                    (le_trans ((foldl_max_le _ gals1D 1).2 g hg) hgals1D_h)
                                            have hden_sub : ∀ d ∈ allItems.flatMap (elemDenoms eng.K₀ B),
                                                d ∈ elemDenoms eng.K₀ B discSD ++ sdDens := by
                                              intro d hd
                                              obtain ⟨e, he, hd'⟩ := List.mem_flatMap.mp hd
                                              rcases List.mem_cons.mp he with rfl | he'
                                              · exact List.mem_append_left _ hd'
                                              · apply List.mem_append_right
                                                simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms]
                                                simp only [List.mem_append, List.mem_flatten] at he'
                                                rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e, h, hd'⟩))))
                                                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨g, hg, e, hc, hd'⟩))))
                                                · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, e, hc, hd'⟩)))
                                                · exact Or.inl (Or.inl (Or.inr ⟨e, h, hd'⟩))
                                                · exact Or.inl (Or.inr ⟨e, h, hd'⟩)
                                                · exact Or.inr ⟨g, hg, e, hc, hd'⟩
                                            have hden_sup : ∀ d ∈ elemDenoms eng.K₀ B discSD ++ sdDens,
                                                d ∈ allItems.flatMap (elemDenoms eng.K₀ B) := by
                                              intro d hd
                                              rcases List.mem_append.mp hd with h1 | h2
                                              · exact List.mem_flatMap.mpr ⟨discSD, List.mem_cons_self .., h1⟩
                                              · simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at h2
                                                rcases h2 with ((((⟨e, h, hd'⟩ | ⟨g, hg, e, hc, hd'⟩) | ⟨r, hr, e, hc, hd'⟩) | ⟨e, h, hd'⟩) | ⟨e, h, hd'⟩) | ⟨g, hg, e, hc, hd'⟩
                                                · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp [h]), hd'⟩
                                                · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩), hd'⟩
                                                · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; left; exact ⟨r, hr, hc⟩), hd'⟩
                                                · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h), hd'⟩
                                                · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; left; exact h), hd'⟩
                                                · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; right; exact ⟨g, hg, hc⟩), hd'⟩
                                            rcases list_defined_or_exists_bad_denom hsp allItems hall_v hall_h with
                                              ⟨hall_def, hden_def⟩ | ⟨b, hb_f, _, _, hb_def, hb_R, hb_0⟩
                                            · have hdiscSD_def : ElemDefinedAt engM hK B a discSD := hall_def discSD (List.mem_cons_self ..)
                                              have hdiscSD_R : M.toF discSD ∈ R := ElemDefinedAt.mem_subring hsp hdiscSD_def
                                              by_cases hdiscSD_z : φ ⟨M.toF discSD, hdiscSD_R⟩ = 0
                                              · have hnz_b : (!K_c.isZero discSD) = true := by
                                                  have hz : (B.field eng.K₀).isZero discSD = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdiscSD_v).not.mpr hdiscSD_ne)
                                                  change (!((B.field eng.K₀).isZero discSD)) = true; rw [hz]; rfl
                                                have hmem_b : discSD ∈ badSD := List.mem_filter.mpr ⟨List.mem_cons_self .., hnz_b⟩
                                                let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                                  let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                                                  let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                                    combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                                                  (max hRecB hSub, subStrats)
                                                have hp_mem : fBad discSD ∈ badSD.map fBad := List.mem_map.mpr ⟨discSD, hmem_b, rfl⟩
                                                have hb' : max bound0 (fBad discSD).1 ≤ bound :=
                                                  max_le (le_trans (le_max_left _ _) hb)
                                                    (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                                obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                                  ((hbad_rec discSD hdiscSD_v hdiscSD_ne).2 K hK hb' a).2
                                                    ⟨R, φ, hsp, hdef, hdiscSD_def, hdiscSD_R, hdiscSD_z⟩ hanc_pt hpt1 hpt2
                                                exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                                              · have hm_def : ∀ c ∈ sd.minpoly, ElemDefinedAt engM hK B a c :=
                                                  fun c hc => hall_def c (List.mem_cons_of_mem _ (by simp [hc]))
                                                have hgal_def : ∀ g ∈ sd.galElems, ∀ c ∈ g, ElemDefinedAt engM hK B a c :=
                                                  fun g hg c hc => hall_def c (List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩))
                                                have hm_R : ∀ j, (M.polyToF sd.minpoly).coeff j ∈ R := poly_mem_subring_of_defined hsp hm_def
                                                obtain ⟨_, _, hdiscSD_iff⟩ := polyResultant_deriv_sep_iff φ hm_v hm_mon hm_irred.natDegree_pos hm_R
                                                have hm_sepK : (polyMapSubring φ (M.polyToF sd.minpoly) hm_R).Separable := hdiscSD_iff.mp hdiscSD_z
                                                have hbase_nz := hbase_of_pts K hK hsp hanc_pt hpt1 hpt2
                                                obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', _, hcov1_pt, hgal1_pt, hcov1_R1, hcov1_sep1⟩ := hpt1
                                                obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
                                                let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                                have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                                                obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
                                                obtain ⟨_, _, hsome3, hden1_nz⟩ := evalPolyInTower_defined_some hsp M_exp hM0 hsp1'
                                                  hlen_v hvars_sp st₁.coverPoly hwf₁.cover_valid hcov1_pt
                                                rw [hcov1_ev] at hsome3; rcases Option.some.inj hsome3 with ⟨rfl, rfl⟩
                                                obtain ⟨_, _, hsome4, hden3_nz⟩ := evalPolyListInTower_defined_some hsp M_exp hM0 hsp1'
                                                  hlen_v hvars_sp st₁.galElems (fun g hg => (hwf₁.gal_valid g hg).1) hgal1_pt
                                                rw [hgal1_ev] at hsome4; rcases Option.some.inj hsome4 with ⟨rfl, rfl⟩
                                                obtain ⟨hcov1D_R, hcov1_R', hcov1_mapK⟩ := (evalPolyInTower_sound hsp M_exp hM0 hsp1' hlen_v hvars_sp
                                                  st₁.coverPoly hwf₁.cover_valid cov1D dcov1 hcov1_ev).2.2.2 hden1_nz hcov1_pt
                                                have hcov1D_sepK : (polyMapSubring φ (M.polyToF cov1D) hcov1D_R).Separable := by
                                                  rw [hcov1_mapK, polyMapSubring_proof_irrel _ _ hcov1_R' hcov1_R1]
                                                  have h1 : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ1')
                                                      (M₁.polyToF st₁.coverPoly) hcov1_R1 =
                                                      (polyMapSubring φ1' (M₁.polyToF st₁.coverPoly) hcov1_R1).map (frobPowHom (engM.charP_K hK) M_exp) := by
                                                    unfold polyMapSubring; rw [Polynomial.map_map]
                                                  rw [h1]; exact hcov1_sep1.map
                                                obtain ⟨_, hdisc1_R, hdisc1_iff⟩ := polyResultant_deriv_sep_iff φ hcov1D_wf.1 hcov1D_mon hcov1D_deg hcov1D_R
                                                refine ⟨stMain, List.mem_cons_self .., ⟨F, inferInstance, M, hB, R, φ, hsp,
                                                  fun u hu => (List.mem_append.mp hu).elim
                                                    (fun h1 => by
                                                      rcases List.mem_cons.mp (List.mem_filter.mp h1).1 with rfl | h1''
                                                      · exact ⟨hdiscSD_def, hdiscSD_R, hdiscSD_z⟩
                                                      · exact hden_def u (hden_sup u h1''))
                                                    (fun h2 => ⟨hall_def u (List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h2)), by
                                                      rcases List.mem_cons.mp h2 with rfl | h2'
                                                      · exact ⟨hdisc1_R, hdisc1_iff.mpr hcov1D_sepK⟩
                                                      · simp only [List.mem_append] at h2'
                                                        rcases h2' with (h | h) | h
                                                        · exact hbase_nz u h
                                                        · exact hden1_nz u h
                                                        · exact hden3_nz u h⟩),
                                                  hm_def, hgal_def, hm_R, hm_sepK⟩, hdef⟩
                                            · obtain ⟨hb_in, hb_nz_b⟩ := List.mem_filter.mp hb_f
                                              have hb_mem : b ∈ badSD := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (hden_sub b hb_in), hb_nz_b⟩
                                              let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                                let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                                                let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                                  combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                                                (max hRecB hSub, subStrats)
                                              have hp_mem : fBad b ∈ badSD.map fBad := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                                              have hb' : max bound0 (fBad b).1 ≤ bound :=
                                                max_le (le_trans (le_max_left _ _) hb)
                                                  (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                              obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                                ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).2
                                                  ⟨R, φ, hsp, hdef, hb_def, hb_R, hb_0⟩ hanc_pt hpt1 hpt2
                                              exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                        · -- Branch 4: BOTH `st₁` and `st₂` nontrivial!
                          simp only [ht2, Bool.false_eq_true, ↓reduceIte]
                          rw [hevalGals1_eq, hevalGals2_eq]
                          cases hcov1_ev : evalPolyInTower eng.K₀ B vars₁ st₁.coverPoly with
                          | none =>
                              refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                              intro ⟨R, φ, hsp, _⟩ _ hpt1 _
                              obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', _, hcov1_pt, _⟩ := hpt1
                              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
                              let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                              obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
                              obtain ⟨_, _, hsome, _⟩ := evalPolyInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                hsp1' hlen_v hvars_sp st₁.coverPoly hwf₁.cover_valid hcov1_pt
                              rw [hsome] at hcov1_ev; cases hcov1_ev
                          | some pcov1 =>
                              rcases pcov1 with ⟨cov1D, dcov1⟩
                              cases hgal1_ev : evalPolyListInTower eng.K₀ B vars₁ st₁.galElems with
                              | none =>
                                  refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                                  intro ⟨R, φ, hsp, _⟩ _ hpt1 _
                                  obtain ⟨F1', _, M1', hB1', R1', φ1', hsp1', _, _, hgal1_pt, _⟩ := hpt1
                                  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₁.towerWF hB1'; cases hinst; cases hM
                                  let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₁.tower hsp
                                  obtain ⟨_, _, hsome, _⟩ := evalPolyListInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                    hsp1' hlen_v hvars_sp st₁.galElems (fun g hg => (hwf₁.gal_valid g hg).1) hgal1_pt
                                  rw [hsome] at hgal1_ev; cases hgal1_ev
                              | some pgal1 =>
                                  rcases pgal1 with ⟨gals1D, dg1⟩
                                  cases hcov2_ev : evalPolyInTower eng.K₀ B vars₂ st₂.coverPoly with
                                  | none =>
                                      refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                                      intro ⟨R, φ, hsp, _⟩ _ _ hpt2
                                      obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', _, hcov2_pt, _⟩ := hpt2
                                      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                                      let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                                      obtain ⟨_, _, hsome, _⟩ := evalPolyInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                        hsp2' hlen_v hvars_sp st₂.coverPoly hwf₂.cover_valid hcov2_pt
                                      rw [hsome] at hcov2_ev; cases hcov2_ev
                                  | some pcov2 =>
                                      rcases pcov2 with ⟨cov2D, dcov2⟩
                                      cases hgal2_ev : evalPolyListInTower eng.K₀ B vars₂ st₂.galElems with
                                      | none =>
                                          refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                                          intro ⟨R, φ, hsp, _⟩ _ _ hpt2
                                          obtain ⟨F2', _, M2', hB2', R2', φ2', hsp2', _, _, hgal2_pt, _⟩ := hpt2
                                          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂.towerWF hB2'; cases hinst; cases hM
                                          let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                          obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st₂.tower hsp
                                          obtain ⟨_, _, hsome, _⟩ := evalPolyListInTower_defined_some hsp M_exp (fun h0 => by simp [M_exp, h0])
                                            hsp2' hlen_v hvars_sp st₂.galElems (fun g hg => (hwf₂.gal_valid g hg).1) hgal2_pt
                                          rw [hsome] at hgal2_ev; cases hgal2_ev
                                      | some pgal2 =>
                                          rcases pgal2 with ⟨gals2D, dg2⟩
                                          have hcov1D_wf := evalPolyInTower_valid_wf hB hwf₁.towerWF hvars₁_v hwf₁.cover_valid hcov1_ev
                                          have hcov2D_wf := evalPolyInTower_valid_wf hB hwf₂.towerWF hvars₂_v hwf₂.cover_valid hcov2_ev
                                          have hvars1_len : vars₁.length = n := by
                                            dsimp only [vars₁]; unfold BaseTower.varsForSrc
                                            by_cases hp0 : eng.charP = 0
                                            · simp [hp0]
                                            · simp [beq_false_of_ne hp0, B.frobPows_length, st₁.tower.frobPows_length]
                                          have hvars2_len : vars₂.length = n := by
                                            dsimp only [vars₂]; unfold BaseTower.varsForSrc
                                            by_cases hp0 : eng.charP = 0
                                            · simp [hp0]
                                            · simp [beq_false_of_ne hp0, B.frobPows_length, st₂.tower.frobPows_length]
                                          have hgal1D_wf := evalPolyListInTower_valid_wf hB hwf₁.towerWF ⟨hvars1_len, hvars₁_v⟩
                                            st₁.galElems (fun g hg => (hwf₁.gal_valid g hg).1) hgal1_ev
                                          have hgal2D_wf := evalPolyListInTower_valid_wf hB hwf₂.towerWF ⟨hvars2_len, hvars₂_v⟩
                                            st₂.galElems (fun g hg => (hwf₂.gal_valid g hg).1) hgal2_ev
                                          obtain ⟨hcov1D_mon, hcov1D_deg, R_sh1, φ_sh1, hcov1_R_g, hcov1D_map_g, hgals1D_len, hgals1_R_g, hgals1_map_g⟩ :=
                                            evalCov_monic_deg_sep engM hF₀_frob hwf₁ hB hanc_wf hanc_ev hancD_ne hsubGen₁ hcov1_ev hgal1_ev
                                          obtain ⟨hcov2D_mon, hcov2D_deg, R_sh2, φ_sh2, hcov2_R_g, hcov2D_map_g, hgals2D_len, hgals2_R_g, hgals2_map_g⟩ :=
                                            evalCov_monic_deg_sep engM hF₀_frob hwf₂ hB hanc2_wf hanc2_ev hanc2D_ne hsubGen2_anc2 hcov2_ev hgal2_ev
                                          let disc1 := polyResultant (B.field eng.K₀) cov1D (polyDeriv (B.field eng.K₀) cov1D)
                                          let disc2 := polyResultant (B.field eng.K₀) cov2D (polyDeriv (B.field eng.K₀) cov2D)
                                          have hdisc1_v : M.valid disc1 :=
                                            (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hcov1D_wf.1 (M.polyValid_deriv hcov1D_wf.1)).1
                                          have hdisc2_v : M.valid disc2 :=
                                            (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hcov2D_wf.1 (M.polyValid_deriv hcov2D_wf.1)).1
                                          by_cases hdd12 : (polyDeg (B.field eng.K₀) cov1D == 0 || (B.field eng.K₀).isZero disc1 ||
                                              polyDeg (B.field eng.K₀) cov2D == 0 || (B.field eng.K₀).isZero disc2) = true
                                          · dsimp only [disc1, disc2] at hdd12
                                            dsimp only
                                            rw [if_pos hdd12]
                                            refine ⟨fun _ h => (by cases h), fun K _ _ bound hK hb a => ⟨fun _ h => (by cases h), ?_⟩⟩
                                            intro ⟨R, φ, hsp, _⟩ _ hpt1 hpt2
                                            exfalso
                                            rcases Bool.or_eq_true_iff.mp hdd12 with h123 | h4
                                            · rcases Bool.or_eq_true_iff.mp h123 with h12' | h3
                                              · exact evalCov_bad_deg_or_disc_false hwf₁ hsp hpt1 hcov1_ev hcov1D_mon hcov1D_deg h12'
                                              · exact evalCov_bad_deg_or_disc_false hwf₂ hsp hpt2 hcov2_ev hcov2D_mon hcov2D_deg (Bool.or_eq_true_iff.mpr (Or.inl h3))
                                            · exact evalCov_bad_deg_or_disc_false hwf₂ hsp hpt2 hcov2_ev hcov2D_mon hcov2D_deg (Bool.or_eq_true_iff.mpr (Or.inr h4))
                                          · dsimp only [disc1, disc2] at hdd12
                                            dsimp only
                                            rw [if_neg hdd12]
                                            have hdisc1_ne : M.toF disc1 ≠ 0 := fun h0 =>
                                              hdd12 (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr ((M.isZero_iff hdisc1_v).mpr h0)))))))
                                            have hdisc2_ne : M.toF disc2 ≠ 0 := fun h0 =>
                                              hdd12 (Bool.or_eq_true_iff.mpr (Or.inr ((M.isZero_iff hdisc2_v).mpr h0)))
                                            have hcov1D_sepF : (M.polyToF cov1D).Separable := by
                                              obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                                ((RingHom.id F).comp (⊤ : Subring F).subtype) hcov1D_wf.1 hcov1D_mon hcov1D_deg (fun _ => Subring.mem_top _)
                                              have hsep_id := hiff.mp hdisc1_ne
                                              have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                                  (M.polyToF cov1D) (fun _ => Subring.mem_top _) = M.polyToF cov1D := by
                                                ext j; rw [polyMapSubring_coeff]; rfl
                                              rwa [heq_id] at hsep_id
                                            have hcov2D_sepF : (M.polyToF cov2D).Separable := by
                                              obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                                ((RingHom.id F).comp (⊤ : Subring F).subtype) hcov2D_wf.1 hcov2D_mon hcov2D_deg (fun _ => Subring.mem_top _)
                                              have hsep_id := hiff.mp hdisc2_ne
                                              have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                                  (M.polyToF cov2D) (fun _ => Subring.mem_top _) = M.polyToF cov2D := by
                                                ext j; rw [polyMapSubring_coeff]; rfl
                                              rwa [heq_id] at hsep_id
                                            let prodF := polyMul K_c cov1D (polyDiv K_c cov2D (polyGcd K_c cov1D cov2D))
                                            obtain ⟨hprod_v, hprod_ne, hprod_sep, hdvd1, hdvd2⟩ :=
                                              polyLcm_sep_dvd M hcov1D_wf.1 hcov2D_wf.1 hcov1D_mon.ne_zero hcov2D_mon.ne_zero hcov1D_sepF hcov2D_sepF
                                            let sd := eng.splitTower B prodF
                                            let L_c := extField K_c sd.minpoly
                                            let f1L := cov1D.map (polyC K_c)
                                            let f2L := cov2D.map (polyC K_c)
                                            have hpb1 := galCover_pullback_wf engM hwf₁ hB cov1D hcov1D_wf.1 hcov1D_mon.ne_zero
                                              hcov1D_sepF hcov1D_deg gals1D hgals1D_len hgal1D_wf.2.1 R_sh1 φ_sh1
                                              hcov1_R_g hcov1D_map_g hgals1_R_g hgals1_map_g prodF hprod_v hprod_ne hprod_sep hdvd1
                                            have hpb2 := galCover_pullback_wf engM hwf₂ hB cov2D hcov2D_wf.1 hcov2D_mon.ne_zero
                                              hcov2D_sepF hcov2D_deg gals2D hgals2D_len hgal2D_wf.2.1 R_sh2 φ_sh2
                                              hcov2_R_g hcov2D_map_g hgals2_R_g hgals2_map_g prodF hprod_v hprod_ne hprod_sep hdvd2
                                            obtain ⟨α1_ex, hα1_ex_mem, hα1_ex_z⟩ := hpb1.1
                                            obtain ⟨α2_ex, hα2_ex_mem, hα2_ex_z⟩ := hpb2.1
                                            cases hfind1 : sd.roots.find? (fun r => L_c.isZero (polyEval L_c f1L r)) with
                                            | none =>
                                                simp only [L_c, K_c, f1L] at hfind1
                                                exact absurd hα1_ex_z (List.find?_eq_none.mp hfind1 α1_ex hα1_ex_mem)
                                            | some α₁ =>
                                                cases hfind2 : sd.roots.find? (fun r => L_c.isZero (polyEval L_c f2L r)) with
                                                | none =>
                                                    simp only [L_c, K_c, f2L] at hfind2
                                                    exact absurd hα2_ex_z (List.find?_eq_none.mp hfind2 α2_ex hα2_ex_mem)
                                                | some α₂ =>
                                                    obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, _, _, hsd_gal_v, hsd_splits, hsd_nodup, hsd_len⟩ :=
                                                      engM.splitTower_spec hB prodF hprod_v hprod_ne hprod_sep
                                                    haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
                                                    let ML := M.extFieldModel sd.minpoly hm_v
                                                    have hα₁_mem : α₁ ∈ sd.roots := List.mem_of_find?_eq_some hfind1
                                                    have hα₂_mem : α₂ ∈ sd.roots := List.mem_of_find?_eq_some hfind2
                                                    have hα₁_z : L_c.isZero (polyEval L_c f1L α₁) = true :=
                                                      @List.find?_some _ (fun r => L_c.isZero (polyEval L_c f1L r)) _ _ hfind1
                                                    have hα₂_z : L_c.isZero (polyEval L_c f2L α₂) = true :=
                                                      @List.find?_some _ (fun r => L_c.isZero (polyEval L_c f2L r)) _ _ hfind2
                                                    have hα₁_v : ML.valid α₁ := hroots_v α₁ hα₁_mem
                                                    have hα₂_v : ML.valid α₂ := hroots_v α₂ hα₂_mem
                                                    have hroot_of_find : ∀ {covD : Poly (s.Elem α₀)} (hcov_v : M.PolyValid covD)
                                                        {α_r : Poly (s.Elem α₀)} (hα_v : ML.valid α_r),
                                                        L_c.isZero (polyEval L_c (covD.map (polyC K_c)) α_r) = true →
                                                        ((M.polyToF covD).map (AdjoinRoot.of (M.polyToF sd.minpoly))).eval (ML.toF α_r) = 0 := by
                                                      intro covD hcov_v α_r hα_v hz
                                                      have hL_v : ML.PolyValid (covD.map (polyC K_c)) := fun c hc => by
                                                        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                                                        exact ⟨M.polyValid_C (hcov_v x hx), Or.inr (by rw [M.polyToF_C (hcov_v x hx), Polynomial.natDegree_C]; exact hm_irred.natDegree_pos)⟩
                                                      have hL_toF : ML.polyToF (covD.map (polyC K_c)) = (M.polyToF covD).map (AdjoinRoot.of (M.polyToF sd.minpoly)) := by
                                                        ext j; rw [ML.polyToF_coeff, Polynomial.coeff_map, M.polyToF_coeff]
                                                        by_cases hj : j < covD.length
                                                        · have hjL : j < (covD.map (polyC K_c)).length := by simp [hj]
                                                          rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjL]
                                                          simp only [List.getElem_map]
                                                          simp [ML, CompFieldModel.extFieldModel]
                                                          rw [M.polyToF_C (hcov_v _ (List.getElem_mem hj))]; rfl
                                                        · have hjL : ¬ j < (covD.map (polyC K_c)).length := by simp [hj]
                                                          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                                                          simp [map_zero]
                                                      have h1 := ML.polyEval_toF hL_v hα_v
                                                      rw [← hL_toF, ← h1.2]; exact (ML.isZero_iff h1.1).mp hz
                                                    have hα₁_root := hroot_of_find hcov1D_wf.1 hα₁_v hα₁_z
                                                    have hα₂_root := hroot_of_find hcov2D_wf.1 hα₂_v hα₂_z
                                                    obtain ⟨ρ₁, hρ₁_find, hρ₁_eq, hρ₁_closed⟩ := hpb1.2 hm_v hm_irred α₁ hα₁_v hα₁_root
                                                    obtain ⟨ρ₂, hρ₂_find, hρ₂_eq, hρ₂_closed⟩ := hpb2.2 hm_v hm_irred α₂ hα₂_v hα₂_root
                                                    have hm_sep : (M.polyToF sd.minpoly).Separable :=
                                                      separable_of_splits_nodup_3 (by simpa only [List.map_map, Function.comp_def] using hsd_splits) hsd_nodup
                                                    let con12 := sd.galElems.map fun σ =>
                                                      let img1 := polyMod K_c (polyComp K_c α₁ σ) sd.minpoly
                                                      let img2 := polyMod K_c (polyComp K_c α₂ σ) sd.minpoly
                                                      let idx1? := (gals1D.zipIdx).findSome? fun (g, idx) =>
                                                        if L_c.eq (polyMod K_c (polyComp K_c g α₁) sd.minpoly) img1 then some idx else none
                                                      let idx2? := (gals2D.zipIdx).findSome? fun (g, idx) =>
                                                        if L_c.eq (polyMod K_c (polyComp K_c g α₂) sd.minpoly) img2 then some idx else none
                                                      op (match idx1? with | some i => st₁.con.getD i false | none => false)
                                                         (match idx2? with | some i => st₂.con.getD i false | none => false)
                                                    have hcon12_getD : ∀ i : Fin sd.galElems.length,
                                                        con12.getD i.val false = op (st₁.con.getD (ρ₁ i).val false) (st₂.con.getD (ρ₂ i).val false) := fun i => by
                                                      have hlt : i.val < con12.length := by simp [con12]
                                                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                                                      simp only [Option.getD_some, con12, List.getElem_map]
                                                      have hf1 := hρ₁_find i; have hf2 := hρ₂_find i
                                                      dsimp only at hf1 hf2
                                                      simp only [Fin.getElem_fin] at hf1 hf2
                                                      dsimp only [L_c, K_c, sd]
                                                      rw [hf1, hf2]
                                                    let discSD := polyResultant K_c sd.minpoly (polyDeriv K_c sd.minpoly)
                                                    have hdiscSD_v : M.valid discSD :=
                                                      (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hm_v (M.polyValid_deriv hm_v)).1
                                                    have hdiscSD_ne : M.toF discSD ≠ 0 := by
                                                      obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                                        ((RingHom.id F).comp (⊤ : Subring F).subtype) hm_v hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _)
                                                      exact hiff.mpr (by
                                                        have heq_id : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
                                                            (M.polyToF sd.minpoly) (fun _ => Subring.mem_top _) = M.polyToF sd.minpoly := by
                                                          ext j; rw [polyMapSubring_coeff]; rfl
                                                        rwa [heq_id])
                                                    let coreNZ := disc1 :: disc2 :: (baseNZ ++ dcov1 ++ dg1 ++ dcov2 ++ dg2)
                                                    let sdDens := polyDenoms eng.K₀ B sd.minpoly ++
                                                      sd.galElems.flatMap (polyDenoms eng.K₀ B) ++
                                                      sd.roots.flatMap (polyDenoms eng.K₀ B) ++
                                                      coreNZ.flatMap (elemDenoms eng.K₀ B) ++
                                                      polyDenoms eng.K₀ B cov1D ++ polyDenoms eng.K₀ B cov2D ++
                                                      gals1D.flatMap (polyDenoms eng.K₀ B) ++ gals2D.flatMap (polyDenoms eng.K₀ B)
                                                    let badSD := (discSD :: elemDenoms eng.K₀ B discSD ++ sdDens).filter fun b => !K_c.isZero b
                                                    let stMain : TowerStratum α₀ n := {
                                                      shape := s, tower := B, nonzeros := badSD ++ coreNZ,
                                                      coverPoly := sd.minpoly, galElems := sd.galElems, con := con12
                                                    }
                                                    have hcoreNZ_v : ∀ u ∈ coreNZ, M.valid u ∧ M.toF u ≠ 0 := by
                                                      intro u hu
                                                      rcases List.mem_cons.mp hu with rfl | hu1
                                                      · exact ⟨hdisc1_v, hdisc1_ne⟩
                                                      · rcases List.mem_cons.mp hu1 with rfl | hu2
                                                        · exact ⟨hdisc2_v, hdisc2_ne⟩
                                                        · simp only [List.mem_append] at hu2
                                                          rcases hu2 with (((h | h) | h) | h) | h
                                                          · exact hbaseNZ_v u h
                                                          · exact hcov1D_wf.2 u h
                                                          · exact hgal1D_wf.2.2 u h
                                                          · exact hcov2D_wf.2 u h
                                                          · exact hgal2D_wf.2.2 u h
                                                    have hsdDens_v : ∀ d ∈ sdDens, M.valid d ∧ M.toF d ≠ 0 := by
                                                      intro d hd
                                                      simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at hd
                                                      rcases hd with ((((((⟨c, hc, hd'⟩ | ⟨g, hg, c, hc, hd'⟩) | ⟨r, hr, c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨g, hg, c, hc, hd'⟩) | ⟨g, hg, c, hc, hd'⟩
                                                      · exact elemDenoms_valid hB c (hm_v c hc) d hd'
                                                      · exact elemDenoms_valid hB c ((hsd_gal_v g hg).1 c hc) d hd'
                                                      · exact elemDenoms_valid hB c ((hroots_v r hr).1 c hc) d hd'
                                                      · exact elemDenoms_valid hB c (hcoreNZ_v c hc).1 d hd'
                                                      · exact elemDenoms_valid hB c (hcov1D_wf.1 c hc) d hd'
                                                      · exact elemDenoms_valid hB c (hcov2D_wf.1 c hc) d hd'
                                                      · exact elemDenoms_valid hB c (hgal1D_wf.2.1 g hg c hc) d hd'
                                                      · exact elemDenoms_valid hB c (hgal2D_wf.2.1 g hg c hc) d hd'
                                                    have hbadSD_v : ∀ b ∈ badSD, M.valid b ∧ M.toF b ≠ 0 := by
                                                      intro b hb
                                                      rcases List.mem_cons.mp (List.mem_filter.mp hb).1 with rfl | hb'
                                                      · exact ⟨hdiscSD_v, hdiscSD_ne⟩
                                                      · rcases List.mem_append.mp hb' with h1 | h2
                                                        · exact elemDenoms_valid hB discSD hdiscSD_v b h1
                                                        · exact hsdDens_v b h2
                                                    have hstMain_wf : TowerStratumWFAt M₀ stMain F M := {
                                                      towerWF := hB
                                                      nonzeros_valid := fun u hu => (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).1) (fun h => (hcoreNZ_v u h).1)
                                                      nonzeros_ne_zero := fun u hu => (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).2) (fun h => (hcoreNZ_v u h).2)
                                                      cover_valid := hm_v, cover_monic := hm_mon, cover_irred := hm_irred, cover_sep := hm_sep
                                                      gal_valid := hsd_gal_v, gal_splits := hsd_splits, gal_nodup := hsd_nodup, gal_length := hsd_len
                                                      con_length := by simp [stMain, con12]
                                                      con_closed := fun i j k hconj => by
                                                        change con12.getD i.val false = con12.getD k.val false
                                                        rw [hcon12_getD i, hcon12_getD k, hρ₁_closed i j k hconj, hρ₂_closed i j k hconj]
                                                    }
                                                    have hstMain_cov : CoverDefinedOfNZ engM stMain := by
                                                      apply coverDefinedOfNZ_of_denoms hstMain_wf
                                                      · intro c hc d hd
                                                        have hdv := elemDenoms_valid hB c (hm_v c hc) d hd
                                                        have hnz_b : (!K_c.isZero d) = true := by
                                                          have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                                          change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                                        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                                          (by simp [sdDens, polyDenoms]; left; exact ⟨c, hc, hd⟩)), hnz_b⟩)
                                                      · intro g hg c hc d hd
                                                        have hdv := elemDenoms_valid hB c ((hsd_gal_v g hg).1 c hc) d hd
                                                        have hnz_b : (!K_c.isZero d) = true := by
                                                          have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                                          change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                                        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                                          (by simp [sdDens, polyDenoms]; right; left; exact ⟨g, hg, c, hc, hd⟩)), hnz_b⟩)
                                                    constructor
                                                    · intro st' hst'
                                                      rcases List.mem_cons.mp hst' with rfl | hbad_in
                                                      · exact ⟨⟨F, inferInstance, M, hstMain_wf⟩, hstMain_cov,
                                                          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
                                                      · rw [concatWithH_mem] at hbad_in
                                                        obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                                        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                                        obtain ⟨hwf', hcov', hh'⟩ := (hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).1 st' hst'_in
                                                        exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _))⟩
                                                    · intro K _ _ bound hK hb a
                                                      have hMain_le : max (max (max hBase (max (max (polyHeightTower eng.elemHeight cov1D)
                                                              (polyHeightTower eng.elemHeight cov2D))
                                                            (max (elemHeightTower eng.elemHeight disc1)
                                                              (elemHeightTower eng.elemHeight disc2))))
                                                          (max (polyHeightTower eng.elemHeight sd.minpoly)
                                                            (max (polyListHeightTower eng.elemHeight sd.roots)
                                                                 (polyListHeightTower eng.elemHeight sd.galElems))))
                                                        (max (elemHeightTower eng.elemHeight discSD)
                                                          (max (max (polyListHeightTower eng.elemHeight gals1D)
                                                                    (polyListHeightTower eng.elemHeight gals2D))
                                                               (towerStratumHeight eng.elemHeight stMain))) ≤ bound :=
                                                        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
                                                      have hbBase : hBase ≤ bound :=
                                                        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le))
                                                      have hcov1D_h : polyHeightTower eng.elemHeight cov1D ≤ bound :=
                                                        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le))))
                                                      have hcov2D_h : polyHeightTower eng.elemHeight cov2D ≤ bound :=
                                                        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le))))
                                                      have hdiscSD_h : elemHeightTower eng.elemHeight discSD ≤ bound :=
                                                        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMain_le)
                                                      have hgals1D_h : polyListHeightTower eng.elemHeight gals1D ≤ bound :=
                                                        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le)))
                                                      have hgals2D_h : polyListHeightTower eng.elemHeight gals2D ≤ bound :=
                                                        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le)))
                                                      have hstM_h : towerStratumHeight eng.elemHeight stMain ≤ bound :=
                                                        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                                      have hroots_h : polyListHeightTower eng.elemHeight sd.roots ≤ bound :=
                                                        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le)))
                                                      constructor
                                                      · intro st' hst' hpt'
                                                        rcases List.mem_cons.mp hst' with rfl | hbad_in
                                                        · obtain ⟨F', _, M', hB', R', φ', hsp', hnz', hcov', hgal', hm_R', hm_sep'⟩ := hpt'
                                                          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB hB'; cases hinst; cases hM
                                                          have hcore_pt := fun u hu => hnz' u (List.mem_append_right _ hu)
                                                          obtain ⟨R₁, φ₁, hsp₁, hnz₁⟩ :=
                                                            hsrc1_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                                              (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))))).2)
                                                          obtain ⟨hpt1, hcov1_def, hgal1_def, hcov1D_R, hcov1_R, hcov1_frob, hcov1D_sepK,
                                                            hlen1, hgals1D_R, hgals1_R, hgals1_frob⟩ :=
                                                            pullback_pt_setup hwf₁ hcov₁ (le_trans hst₁_h_base hbBase) hB hsp' hsp₁ hnz₁
                                                              hcov1_ev hcov1D_mon hcov1D_deg hgal1_ev
                                                              (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [hd])))).2)
                                                              (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [hd])))).2)
                                                              (hcore_pt disc1 (List.mem_cons_self ..)).2
                                                          obtain ⟨R₂, φ₂, hsp₂, hnz₂⟩ :=
                                                            hsrc2_of_base K hK (le_trans (le_max_left _ _) hb) hbBase hsp'
                                                              (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))))).2) hpt1
                                                          obtain ⟨hpt2, hcov2_def, hgal2_def, hcov2D_R, hcov2_R, hcov2_frob, hcov2D_sepK,
                                                            hlen2, hgals2D_R, hgals2_R, hgals2_frob⟩ :=
                                                            pullback_pt_setup hwf₂ hcov₂ (le_trans hst₂_h_base hbBase) hB hsp' hsp₂ hnz₂
                                                              hcov2_ev hcov2D_mon hcov2D_deg hgal2_ev
                                                              (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [hd])))).2)
                                                              (fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [hd])))).2)
                                                              (hcore_pt disc2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
                                                          refine ⟨hpt1, hpt2, ?_⟩
                                                          have hroot_def : ∀ {r : Poly (s.Elem α₀)}, r ∈ sd.roots → ∀ c ∈ r, ElemDefinedAt engM hK B a c := by
                                                            intro r hr c hc
                                                            have hc_h := le_trans ((foldl_max_le _ r 1).2 c hc)
                                                              (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
                                                            apply elemDefinedAt_of_elemDenoms hsp' c ((hroots_v r hr).1 c hc) hc_h
                                                            intro d hd
                                                            have hdv := elemDenoms_valid hB c ((hroots_v r hr).1 c hc) d hd
                                                            have hnz_b : (!K_c.isZero d) = true := by
                                                              have hz : (B.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                                                              change (!((B.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                                            exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                                              (by simp [sdDens, polyDenoms]; right; right; left; exact ⟨r, hr, c, hc, hd⟩)), hnz_b⟩))).2
                                                          obtain ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩ :=
                                                            exists_frob_root_main hstMain_wf hsp' hnz' hcov' hgal' hm_R' hm_sep'
                                                          have hpb_holds1 := galCover_pullback_holds hwf₁ hB hsp' hsp₁
                                                            hnz₁ hcov1_def hgal1_def (engM.charP_K hK) _
                                                            cov1D hcov1D_wf.1 hcov1D_R hcov1_R hcov1_frob hcov1D_sepK
                                                            gals1D hlen1 hgals1D_R hgals1_R hgals1_frob
                                                            sd.minpoly hm_v hm_mon hm_irred hm_R' sd.galElems hsd_gal_R
                                                            α₁ (poly_mem_subring_of_defined hsp' (hroot_def hα₁_mem)) hα₁_root ρ₁ hρ₁_eq β hβ_root i_sd hβ_frob'
                                                          have hpb_holds2 := galCover_pullback_holds hwf₂ hB hsp' hsp₂
                                                            hnz₂ hcov2_def hgal2_def (engM.charP_K hK) _
                                                            cov2D hcov2D_wf.1 hcov2D_R hcov2_R hcov2_frob hcov2D_sepK
                                                            gals2D hlen2 hgals2D_R hgals2_R hgals2_frob
                                                            sd.minpoly hm_v hm_mon hm_irred hm_R' sd.galElems hsd_gal_R
                                                            α₂ (poly_mem_subring_of_defined hsp' (hroot_def hα₂_mem)) hα₂_root ρ₂ hρ₂_eq β hβ_root i_sd hβ_frob'
                                                          change stMain.Holds engM hK a ↔ _
                                                          rw [hmain_iff, hcon12_getD i_sd]
                                                          exact hop_iff (st₁.con.getD (ρ₁ i_sd).val false) (st₂.con.getD (ρ₂ i_sd).val false) _ _ hpb_holds1 hpb_holds2
                                                        · rw [concatWithH_mem] at hbad_in
                                                          obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                                          obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                                          have hb' : max bound0 _ ≤ bound :=
                                                            max_le (le_trans (le_max_left _ _) hb)
                                                              (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                                          exact ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).1 st' hst'_in hpt'
                                                      · intro ⟨R, φ, hsp, hdef⟩ hanc_pt hpt1 hpt2
                                                        let allItems := discSD :: (sd.minpoly ++ sd.galElems.flatten ++ sd.roots.flatten ++
                                                          coreNZ ++ cov1D ++ cov2D ++ gals1D.flatten ++ gals2D.flatten)
                                                        have hall_v : ∀ e ∈ allItems, M.valid e := by
                                                          intro e he
                                                          rcases List.mem_cons.mp he with rfl | he'
                                                          · exact hdiscSD_v
                                                          · simp only [List.mem_append, List.mem_flatten] at he'
                                                            rcases he' with ((((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | h) | ⟨g, hg, hc⟩) | ⟨g, hg, hc⟩
                                                            · exact hm_v e h
                                                            · exact (hsd_gal_v g hg).1 e hc
                                                            · exact (hroots_v r hr).1 e hc
                                                            · exact (hcoreNZ_v e h).1
                                                            · exact hcov1D_wf.1 e h
                                                            · exact hcov2D_wf.1 e h
                                                            · exact hgal1D_wf.2.1 g hg e hc
                                                            · exact hgal2D_wf.2.1 g hg e hc
                                                        have hall_h : ∀ e ∈ allItems, elemHeightTower eng.elemHeight e ≤ bound := by
                                                          intro e he
                                                          rcases List.mem_cons.mp he with rfl | he'
                                                          · exact hdiscSD_h
                                                          · simp only [List.mem_append, List.mem_flatten] at he'
                                                            rcases he' with ((((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | h) | ⟨g, hg, hc⟩) | ⟨g, hg, hc⟩
                                                            · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                              exact le_trans ((foldl_max_le _ sd.minpoly 1).2 e h)
                                                                (le_trans (le_max_right _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
                                                            · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                              exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                                ((foldl_max_le (polyHeightTower eng.elemHeight) sd.galElems _).2 g hg |>.trans hstM_h)
                                                            · exact le_trans ((foldl_max_le _ r 1).2 e hc)
                                                                (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
                                                            · dsimp only [towerStratumHeight, stMain] at hstM_h
                                                              exact le_trans ((foldl_max_le _ (badSD ++ coreNZ) _).2 e (List.mem_append_right _ h))
                                                                (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
                                                            · exact le_trans ((foldl_max_le _ cov1D 1).2 e h) hcov1D_h
                                                            · exact le_trans ((foldl_max_le _ cov2D 1).2 e h) hcov2D_h
                                                            · exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                                (le_trans ((foldl_max_le _ gals1D 1).2 g hg) hgals1D_h)
                                                            · exact le_trans ((foldl_max_le _ g 1).2 e hc)
                                                                (le_trans ((foldl_max_le _ gals2D 1).2 g hg) hgals2D_h)
                                                        have hden_sub : ∀ d ∈ allItems.flatMap (elemDenoms eng.K₀ B),
                                                            d ∈ elemDenoms eng.K₀ B discSD ++ sdDens := by
                                                          intro d hd
                                                          obtain ⟨e, he, hd'⟩ := List.mem_flatMap.mp hd
                                                          rcases List.mem_cons.mp he with rfl | he'
                                                          · exact List.mem_append_left _ hd'
                                                          · apply List.mem_append_right
                                                            simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms]
                                                            simp only [List.mem_append, List.mem_flatten] at he'
                                                            rcases he' with ((((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | h) | ⟨g, hg, hc⟩) | ⟨g, hg, hc⟩
                                                            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e, h, hd'⟩))))))
                                                            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨g, hg, e, hc, hd'⟩))))))
                                                            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, e, hc, hd'⟩)))))
                                                            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, h, hd'⟩))))
                                                            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, h, hd'⟩)))
                                                            · exact Or.inl (Or.inl (Or.inr ⟨e, h, hd'⟩))
                                                            · exact Or.inl (Or.inr ⟨g, hg, e, hc, hd'⟩)
                                                            · exact Or.inr ⟨g, hg, e, hc, hd'⟩
                                                        have hden_sup : ∀ d ∈ elemDenoms eng.K₀ B discSD ++ sdDens,
                                                            d ∈ allItems.flatMap (elemDenoms eng.K₀ B) := by
                                                          intro d hd
                                                          rcases List.mem_append.mp hd with h1 | h2
                                                          · exact List.mem_flatMap.mpr ⟨discSD, List.mem_cons_self .., h1⟩
                                                          · simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at h2
                                                            rcases h2 with ((((((⟨e, h, hd'⟩ | ⟨g, hg, e, hc, hd'⟩) | ⟨r, hr, e, hc, hd'⟩) | ⟨e, h, hd'⟩) | ⟨e, h, hd'⟩) | ⟨e, h, hd'⟩) | ⟨g, hg, e, hc, hd'⟩) | ⟨g, hg, e, hc, hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp [h]), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; left; exact ⟨r, hr, hc⟩), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; left; exact h), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; right; left; exact h), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; right; right; left; exact ⟨g, hg, hc⟩), hd'⟩
                                                            · exact List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ (by simp; right; right; right; right; right; right; right; exact ⟨g, hg, hc⟩), hd'⟩
                                                        rcases list_defined_or_exists_bad_denom hsp allItems hall_v hall_h with
                                                          ⟨hall_def, hden_def⟩ | ⟨b, hb_f, _, _, hb_def, hb_R, hb_0⟩
                                                        · have hdiscSD_def : ElemDefinedAt engM hK B a discSD := hall_def discSD (List.mem_cons_self ..)
                                                          have hdiscSD_R : M.toF discSD ∈ R := ElemDefinedAt.mem_subring hsp hdiscSD_def
                                                          by_cases hdiscSD_z : φ ⟨M.toF discSD, hdiscSD_R⟩ = 0
                                                          · have hnz_b : (!K_c.isZero discSD) = true := by
                                                              have hz : (B.field eng.K₀).isZero discSD = false := Bool.eq_false_iff.mpr ((M.isZero_iff hdiscSD_v).not.mpr hdiscSD_ne)
                                                              change (!((B.field eng.K₀).isZero discSD)) = true; rw [hz]; rfl
                                                            have hmem_b : discSD ∈ badSD := List.mem_filter.mpr ⟨List.mem_cons_self .., hnz_b⟩
                                                            let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                                              let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                                                              let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                                                combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                                                              (max hRecB hSub, subStrats)
                                                            have hp_mem : fBad discSD ∈ badSD.map fBad := List.mem_map.mpr ⟨discSD, hmem_b, rfl⟩
                                                            have hb' : max bound0 (fBad discSD).1 ≤ bound :=
                                                              max_le (le_trans (le_max_left _ _) hb)
                                                                (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                                            obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                                              ((hbad_rec discSD hdiscSD_v hdiscSD_ne).2 K hK hb' a).2
                                                                ⟨R, φ, hsp, hdef, hdiscSD_def, hdiscSD_R, hdiscSD_z⟩ hanc_pt hpt1 hpt2
                                                            exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                                                          · have hm_def : ∀ c ∈ sd.minpoly, ElemDefinedAt engM hK B a c :=
                                                              fun c hc => hall_def c (List.mem_cons_of_mem _ (by simp [hc]))
                                                            have hgal_def : ∀ g ∈ sd.galElems, ∀ c ∈ g, ElemDefinedAt engM hK B a c :=
                                                              fun g hg c hc => hall_def c (List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩))
                                                            have hm_R : ∀ j, (M.polyToF sd.minpoly).coeff j ∈ R := poly_mem_subring_of_defined hsp hm_def
                                                            obtain ⟨_, _, hdiscSD_iff⟩ := polyResultant_deriv_sep_iff φ hm_v hm_mon hm_irred.natDegree_pos hm_R
                                                            have hm_sepK : (polyMapSubring φ (M.polyToF sd.minpoly) hm_R).Separable := hdiscSD_iff.mp hdiscSD_z
                                                            have hbase_nz := hbase_of_pts K hK hsp hanc_pt hpt1 hpt2
                                                            -- Extract `disc1, dcov1, dg1, disc2, dcov2, dg2` nonzero from `hpt1, hpt2`:
                                                            have hdisc_of_pt : ∀ {stX : TowerStratum α₀ n} {FX : Type} [Field FX]
                                                                {MX : CompFieldModel (stX.tower.field eng.K₀) FX}
                                                                (hwfX : TowerStratumWFAt M₀ stX FX MX)
                                                                {covD : Poly (s.Elem α₀)} {dcov : List (s.Elem α₀)}
                                                                (hcov_ev : evalPolyInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) stX.coverPoly = some (covD, dcov))
                                                                (hcovD_mon : (M.polyToF covD).Monic) (hcovD_deg : 1 ≤ (M.polyToF covD).natDegree)
                                                                {galsD : List (Poly (s.Elem α₀))} {dg : List (s.Elem α₀)}
                                                                (hgal_ev : evalPolyListInTower eng.K₀ B (stX.tower.varsForSrc eng.K₀ eng.charP B) stX.galElems = some (galsD, dg))
                                                                (hptX : stX.PointOn engM hK a),
                                                                (∃ hd : M.toF (polyResultant (B.field eng.K₀) covD (polyDeriv (B.field eng.K₀) covD)) ∈ R,
                                                                  φ ⟨M.toF (polyResultant (B.field eng.K₀) covD (polyDeriv (B.field eng.K₀) covD)), hd⟩ ≠ 0) ∧
                                                                (∀ d ∈ dcov, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0) ∧
                                                                (∀ d ∈ dg, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0) := by
                                                              intro stX FX _ MX hwfX covD dcov hcov_ev hcovD_mon hcovD_deg galsD dg hgal_ev hptX
                                                              obtain ⟨FX', _, MX', hBX', RX', φX', hspX', _, hcovX_pt, hgalX_pt, hcovX_R, hcovX_sep⟩ := hptX
                                                              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwfX.towerWF hBX'; cases hinst; cases hM
                                                              let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
                                                              have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                                                              obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec stX.tower hsp
                                                              obtain ⟨_, _, hsome3, hdcov_nz⟩ := evalPolyInTower_defined_some hsp M_exp hM0 hspX'
                                                                hlen_v hvars_sp stX.coverPoly hwfX.cover_valid hcovX_pt
                                                              rw [hcov_ev] at hsome3; rcases Option.some.inj hsome3 with ⟨rfl, rfl⟩
                                                              obtain ⟨_, _, hsome4, hdg_nz⟩ := evalPolyListInTower_defined_some hsp M_exp hM0 hspX'
                                                                hlen_v hvars_sp stX.galElems (fun g hg => (hwfX.gal_valid g hg).1) hgalX_pt
                                                              rw [hgal_ev] at hsome4; rcases Option.some.inj hsome4 with ⟨rfl, rfl⟩
                                                              obtain ⟨hcovD_R, hcovX_R', hcov_mapK⟩ := (evalPolyInTower_sound hsp M_exp hM0 hspX' hlen_v hvars_sp
                                                                stX.coverPoly hwfX.cover_valid covD dcov hcov_ev).2.2.2 hdcov_nz hcovX_pt
                                                              have hcovD_sepK : (polyMapSubring φ (M.polyToF covD) hcovD_R).Separable := by
                                                                rw [hcov_mapK, polyMapSubring_proof_irrel _ _ hcovX_R' hcovX_R]
                                                                have h1 : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φX')
                                                                    (MX.polyToF stX.coverPoly) hcovX_R =
                                                                    (polyMapSubring φX' (MX.polyToF stX.coverPoly) hcovX_R).map (frobPowHom (engM.charP_K hK) M_exp) := by
                                                                  unfold polyMapSubring; rw [Polynomial.map_map]
                                                                rw [h1]; exact hcovX_sep.map
                                                              have hcovD_wf := evalPolyInTower_valid_wf hB hwfX.towerWF (varsForSrc_valid eng.charP stX.tower hB) hwfX.cover_valid hcov_ev
                                                              obtain ⟨_, hdisc_R, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ hcovD_wf.1 hcovD_mon hcovD_deg hcovD_R
                                                              exact ⟨⟨hdisc_R, hdisc_iff.mpr hcovD_sepK⟩, hdcov_nz, hdg_nz⟩
                                                            obtain ⟨hdisc1_nz, hdcov1_nz, hdg1_nz⟩ := hdisc_of_pt hwf₁ hcov1_ev hcov1D_mon hcov1D_deg hgal1_ev hpt1
                                                            obtain ⟨hdisc2_nz, hdcov2_nz, hdg2_nz⟩ := hdisc_of_pt hwf₂ hcov2_ev hcov2D_mon hcov2D_deg hgal2_ev hpt2
                                                            refine ⟨stMain, List.mem_cons_self .., ⟨F, inferInstance, M, hB, R, φ, hsp,
                                                              fun u hu => (List.mem_append.mp hu).elim
                                                                (fun h1 => by
                                                                  rcases List.mem_cons.mp (List.mem_filter.mp h1).1 with rfl | h1''
                                                                  · exact ⟨hdiscSD_def, hdiscSD_R, hdiscSD_z⟩
                                                                  · exact hden_def u (hden_sup u h1''))
                                                                (fun h2 => ⟨hall_def u (List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h2)), by
                                                                  rcases List.mem_cons.mp h2 with rfl | h2'
                                                                  · exact hdisc1_nz
                                                                  · rcases List.mem_cons.mp h2' with rfl | h2''
                                                                    · exact hdisc2_nz
                                                                    · simp only [List.mem_append] at h2''
                                                                      rcases h2'' with (((h | h) | h) | h) | h
                                                                      · exact hbase_nz u h
                                                                      · exact hdcov1_nz u h
                                                                      · exact hdg1_nz u h
                                                                      · exact hdcov2_nz u h
                                                                      · exact hdg2_nz u h⟩),
                                                              hm_def, hgal_def, hm_R, hm_sepK⟩, hdef⟩
                                                        · obtain ⟨hb_in, hb_nz_b⟩ := List.mem_filter.mp hb_f
                                                          have hb_mem : b ∈ badSD := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (hden_sub b hb_in), hb_nz_b⟩
                                                          let fBad : s.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                                            let (hRecB, recBs) := restrictBaseTowerZero eng B b'
                                                            let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                                              combineSameTowerFuel eng isAnd df st₁ st₂ B'' (⟨s'', B'', nz''⟩ :: ancestors)
                                                            (max hRecB hSub, subStrats)
                                                          have hp_mem : fBad b ∈ badSD.map fBad := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                                                          have hb' : max bound0 (fBad b).1 ≤ bound :=
                                                            max_le (le_trans (le_max_left _ _) hb)
                                                              (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                                          obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                                            ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).2
                                                              ⟨R, φ, hsp, hdef, hb_def, hb_R, hb_0⟩ hanc_pt hpt1 hpt2
                                                          exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩

/-- `intersectTowerStrata` intersects two strata `st₁, st₂` over `𝔸^n` and combines their
conjugacy domains with `isAnd` (`∧` or `∨`). -/
lemma intersectTowerStrata_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (isAnd : Bool) {n : ℕ} (st₁ st₂ : TowerStratum α₀ n)
    (hwf₁ : TowerStratumWF M₀ st₁) (hcov₁ : CoverDefinedOfNZ engM st₁)
    (hwf₂ : TowerStratumWF M₀ st₂) (hcov₂ : CoverDefinedOfNZ engM st₂) :
    let res := intersectTowerStrata eng isAnd st₁ st₂
    (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
      towerStratumHeight eng.elemHeight st' ≤ res.1) ∧
    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      max (towerStratumHeight eng.elemHeight st₁) res.1 ≤ bound →
      ∀ (a : Fin n → K),
        (∀ st' ∈ res.2, st'.PointOn engM hK a →
          st₁.PointOn engM hK a ∧ st₂.PointOn engM hK a ∧
          (st'.Holds engM hK a ↔
            if isAnd then st₁.Holds engM hK a ∧ st₂.Holds engM hK a
            else st₁.Holds engM hK a ∨ st₂.Holds engM hK a)) ∧
        (st₁.PointOn engM hK a → TowerDefinedAt engM hK st₁.tower a →
          st₂.PointOn engM hK a → TowerDefinedAt engM hK st₂.tower a →
          ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  dsimp only [intersectTowerStrata]
  obtain ⟨F₂, instF₂, M₂, hwf₂At⟩ := hwf₂
  have href := restrictStrataByTowerEqs_spec engM hF₀_frob st₂.tower hwf₂At.towerWF 0 (zero_add n)
    [st₁] (fun st hst => by rw [List.mem_singleton.mp hst]; exact ⟨hwf₁, hcov₁⟩)
    (towerStratumHeight eng.elemHeight st₁)
    (fun st hst => by rw [List.mem_singleton.mp hst])
  let refPair := restrictStrataByTowerEqs eng st₂.tower 0 [st₁]
  have hcast_a : ∀ {α : Type} (a : Fin n → α), (fun i : Fin n => a ⟨0 + i.val, by omega⟩) = a := by
    intro α a; funext i; exact congrArg a (Fin.ext (zero_add i.val))
  have hcomb : ∀ st ∈ refPair.2,
      let c := combineSameTowerFuel eng isAnd (st.shape.dim + 1) st st₂ st.tower []
      (∀ st' ∈ c.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
        towerStratumHeight eng.elemHeight st' ≤ c.1) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max (max (towerStratumHeight eng.elemHeight st₁) refPair.1) c.1 ≤ bound →
        ∀ (a : Fin n → K),
          (∀ st' ∈ c.2, st'.PointOn engM hK a →
            st.PointOn engM hK a ∧ st₂.PointOn engM hK a ∧
            (st'.Holds engM hK a ↔
              if isAnd then st.Holds engM hK a ∧ st₂.Holds engM hK a
              else st.Holds engM hK a ∨ st₂.Holds engM hK a)) ∧
          (st.PointOn engM hK a → TowerDefinedAt engM hK st.tower a → st₂.PointOn engM hK a →
            ∃ st' ∈ c.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
    intro st hst
    obtain ⟨⟨F_s, instF_s, M_s, hwf_s⟩, hcov_s, _⟩ := href.1 st hst
    have hcs := combineSameTowerFuel_spec engM hF₀_frob isAnd st st₂ hwf_s hcov_s hwf₂At hcov₂
      (st.shape.dim + 1) st.tower hwf_s.towerWF [] (fun _ h => by cases h) (Nat.lt_succ_self _)
      (max (towerStratumHeight eng.elemHeight st₁) refPair.1)
      (by intro _ _ _ _ _ _ _ hsp _; exact ⟨_, _, hsp⟩)
      (by
        intro Ω _ hchar ι₀ a R φ hsp _ hnz1
        obtain ⟨R₂, φ₂, hsp₂⟩ := href.2.1 st hst hwf_s.towerWF hchar hsp (hnz1 hsp)
        exact ⟨R₂, φ₂, hcast_a a ▸ hsp₂⟩)
      (by intro _ _ _ _ _ _ _ _ _ hsp _; exact ⟨_, _, hsp⟩)
      (by
        intro K _ _ bound hK hb a _ _ _ _ hpt1
        obtain ⟨_, R₂, φ₂, hsp₂⟩ := (href.2.2 K hK hb a).1 st hst hpt1
        exact ⟨R₂, φ₂, hcast_a a ▸ hsp₂⟩)
    refine ⟨hcs.1, fun K _ _ bound hK hb a => ⟨fun st' hst' hpt' => (hcs.2 K hK hb a).1 st' hst' hpt',
      fun hpt_s hdef_s hpt2 => ?_⟩⟩
    have ⟨F_s', _, M_s', hB_s', R_s', φ_s', hsp_s', _⟩ := hpt_s
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf_s.towerWF hB_s'; cases hinst; cases hM
    exact (hcs.2 K hK hb a).2 ⟨R_s', φ_s', hsp_s', hdef_s⟩ (fun _ h => by cases h) hpt_s hpt2
  let fComb : TowerStratum α₀ n → ℕ × List (TowerStratum α₀ n) :=
    fun st => combineSameTowerFuel eng isAnd (st.shape.dim + 1) st st₂ st.tower []
  constructor
  · intro st' hst'
    rw [concatWithH_mem] at hst'
    obtain ⟨p, hp_mem, hst'_in⟩ := hst'
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp_mem
    obtain ⟨h1, h2, h3⟩ := (hcomb st hst).1 st' hst'_in
    exact ⟨h1, h2, le_trans h3 (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _))⟩
  · intro K _ _ bound hK hb a
    have href_le : max (towerStratumHeight eng.elemHeight st₁) refPair.1 ≤ bound :=
      max_le (le_trans (le_max_left _ _) hb) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
    constructor
    · intro st' hst' hpt'
      rw [concatWithH_mem] at hst'
      obtain ⟨p, hp_mem, hst'_in⟩ := hst'
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp_mem
      have hb' : max (max (towerStratumHeight eng.elemHeight st₁) refPair.1) (fComb st).1 ≤ bound :=
        max_le href_le (le_trans (concatWithH_height_le _ _ hp_mem)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
      obtain ⟨hpt_s, hpt2, hiff_c⟩ := ((hcomb st hst).2 K hK hb' a).1 st' hst'_in hpt'
      obtain ⟨⟨st0, hst0, hpt0, hiff0⟩, _⟩ := (href.2.2 K hK href_le a).1 st hst hpt_s
      rw [List.mem_singleton.mp hst0] at hpt0 hiff0
      refine ⟨hpt0, hpt2, hiff_c.trans ?_⟩
      cases isAnd <;> simp [hiff0]
    · intro hpt1 hdef1 hpt2 hdef2
      have ⟨F₂', _, M₂', hB₂', R₂', φ₂', hsp₂', _⟩ := hpt2
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf₂At.towerWF hB₂'; cases hinst; cases hM
      obtain ⟨st, hst, hpt_s, hdef_s⟩ := (href.2.2 K hK href_le a).2
        ⟨st₁, List.mem_singleton_self _, hpt1, hdef1⟩
        ⟨R₂', φ₂', (hcast_a a).symm ▸ hsp₂'⟩ ((hcast_a a).symm ▸ hdef2)
      have hp_mem : fComb st ∈ refPair.2.map fComb := List.mem_map.mpr ⟨st, hst, rfl⟩
      have hb' : max (max (towerStratumHeight eng.elemHeight st₁) refPair.1) (fComb st).1 ≤ bound :=
        max_le href_le (le_trans (concatWithH_height_le _ _ hp_mem)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
      obtain ⟨st', hst'_in, hpt', hdef'⟩ := ((hcomb st hst).2 K hK hb' a).2 hpt_s hdef_s hpt2
      exact ⟨st', concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩, hpt', hdef'⟩

/-- `combineTowerStrat` preserves `TowerStrat.ModelsCov` for both `∧` (`isAnd = true`) and
`∨` (`isAnd = false`). -/
lemma combineTowerStrat_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (isAnd : Bool) {n : ℕ} {S₁ S₂ : TowerStrat α₀ n}
    {P₁ P₂ : ∀ (K : Type) [Field K] [Fintype K], (Fin n → K) → Prop}
    (h₁ : S₁.ModelsCov engM P₁) (h₂ : S₂.ModelsCov engM P₂) :
    (combineTowerStrat eng isAnd S₁ S₂).ModelsCov engM
      (fun K _ _ a => if isAnd then P₁ K a ∧ P₂ K a else P₁ K a ∨ P₂ K a) := by
  dsimp only [combineTowerStrat]
  let pairs := S₁.strata.flatMap fun st₁ => S₂.strata.map fun st₂ => intersectTowerStrata eng isAnd st₁ st₂
  have hmem_pair : ∀ st' ∈ (concatWithH pairs).2,
      ∃ st₁ ∈ S₁.strata, ∃ st₂ ∈ S₂.strata,
        st' ∈ (intersectTowerStrata eng isAnd st₁ st₂).2 ∧
        (intersectTowerStrata eng isAnd st₁ st₂).1 ≤ (concatWithH pairs).1 := by
    intro st' hst'
    rw [concatWithH_mem] at hst'
    obtain ⟨p, hp_mem, hst'_in⟩ := hst'
    have hh := concatWithH_height_le pairs p hp_mem
    obtain ⟨st₁, hst₁, hp2⟩ := List.mem_flatMap.mp hp_mem
    obtain ⟨st₂, hst₂, rfl⟩ := List.mem_map.mp hp2
    exact ⟨st₁, hst₁, st₂, hst₂, hst'_in, hh⟩
  refine ⟨?_, ?_⟩
  · intro st' hst'
    obtain ⟨st₁, hst₁, st₂, hst₂, hst'_in, _⟩ := hmem_pair st' hst'
    have hi := (intersectTowerStrata_spec engM hF₀_frob isAnd st₁ st₂
      (h₁.1 st₁ hst₁).1 (h₁.1 st₁ hst₁).2.1 (h₂.1 st₂ hst₂).1 (h₂.1 st₂ hst₂).2.1).1 st' hst'_in
    exact ⟨hi.1, hi.2.1,
      le_trans ((foldl_max_le _ (concatWithH pairs).2 (concatWithH pairs).1).2 st' hst') (le_max_right _ _)⟩
  · intro K _ _ bound hK hb a
    have hb1 : S₁.threshold ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
    have hb2 : S₂.threshold ≤ bound := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
    have hAll_le : (concatWithH pairs).1 ≤ bound :=
      le_trans (foldl_max_le _ (concatWithH pairs).2 (concatWithH pairs).1).1 (le_trans (le_max_right _ _) hb)
    constructor
    · obtain ⟨st₁, hst₁, hpt1, hdef1⟩ := (h₁.2 K hK hb1 a).1
      obtain ⟨st₂, hst₂, hpt2, hdef2⟩ := (h₂.2 K hK hb2 a).1
      have hp_mem : intersectTowerStrata eng isAnd st₁ st₂ ∈ pairs :=
        List.mem_flatMap.mpr ⟨st₁, hst₁, List.mem_map.mpr ⟨st₂, hst₂, rfl⟩⟩
      have hb_i : max (towerStratumHeight eng.elemHeight st₁) (intersectTowerStrata eng isAnd st₁ st₂).1 ≤ bound :=
        max_le (le_trans (h₁.1 st₁ hst₁).2.2 hb1)
          (le_trans (concatWithH_height_le pairs _ hp_mem) hAll_le)
      obtain ⟨st', hst'_in, hpt', hdef'⟩ := ((intersectTowerStrata_spec engM hF₀_frob isAnd st₁ st₂
        (h₁.1 st₁ hst₁).1 (h₁.1 st₁ hst₁).2.1 (h₂.1 st₂ hst₂).1 (h₂.1 st₂ hst₂).2.1).2 K hK hb_i a).2
        hpt1 hdef1 hpt2 hdef2
      exact ⟨st', concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩, hpt', hdef'⟩
    · intro st' hst' hpt'
      obtain ⟨st₁, hst₁, st₂, hst₂, hst'_in, hp_le⟩ := hmem_pair st' hst'
      have hb_i : max (towerStratumHeight eng.elemHeight st₁) (intersectTowerStrata eng isAnd st₁ st₂).1 ≤ bound :=
        max_le (le_trans (h₁.1 st₁ hst₁).2.2 hb1) (le_trans hp_le hAll_le)
      obtain ⟨hpt1, hpt2, hiff⟩ := ((intersectTowerStrata_spec engM hF₀_frob isAnd st₁ st₂
        (h₁.1 st₁ hst₁).1 (h₁.1 st₁ hst₁).2.1 (h₂.1 st₂ hst₂).1 (h₂.1 st₂ hst₂).2.1).2 K hK hb_i a).1 st' hst'_in hpt'
      have hiff1 := (h₁.2 K hK hb1 a).2 st₁ hst₁ hpt1
      have hiff2 := (h₂.2 K hK hb2 a).2 st₂ hst₂ hpt2
      refine hiff.trans ?_
      cases isAnd <;> simp [hiff1, hiff2]

lemma towerAndStrat_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {S₁ S₂ : TowerStrat α₀ n}
    {P₁ P₂ : ∀ (K : Type) [Field K] [Fintype K], (Fin n → K) → Prop}
    (h₁ : S₁.ModelsCov engM P₁) (h₂ : S₂.ModelsCov engM P₂) :
    (towerAndStrat eng S₁ S₂).ModelsCov engM (fun K _ _ a => P₁ K a ∧ P₂ K a) :=
  combineTowerStrat_modelsCov engM hF₀_frob true h₁ h₂

lemma towerOrStrat_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {S₁ S₂ : TowerStrat α₀ n}
    {P₁ P₂ : ∀ (K : Type) [Field K] [Fintype K], (Fin n → K) → Prop}
    (h₁ : S₁.ModelsCov engM P₁) (h₂ : S₂.ModelsCov engM P₂) :
    (towerOrStrat eng S₁ S₂).ModelsCov engM (fun K _ _ a => P₁ K a ∨ P₂ K a) :=
  combineTowerStrat_modelsCov engM hF₀_frob false h₁ h₂

end FODecide.FinFields
