/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsCharPExtProof
public import NotWrong.Tactics.Procedures.FinFieldsCharPFinProof
public import NotWrong.Tactics.Procedures.FinFieldsEngineModel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Verification of Characteristic-`p` Tower Engine (`engineFp_model`)

Proves:
1. `rfFindGoodBasePtList_spec`: characteristic-free base-point selection over any list of distinct
   points of length `> 2 * df * dX`.
2. `factorPolyRatFuncWithPts_spec` and `factorPolyRatFuncOverFin_spec`: characteristic-`p`
   function-field factoring over both infinite and finite constant fields.
3. `towerElemsFp_spec`, `towerInfElem_spec`, `factorTowerFp_spec`, `splitTowerFp_spec`.
4. `engineFp_model (p : ℕ) [Fact p.Prime] : TowerEngineModel (engineFp p) (ZMod p) (fpFieldModel p)`,
   including `base_chebotarev` via `GaloisField p (i + d * (bound + 1))`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: `polyTrim_length`, `polySepPartCharP_length`, and `rfFindGoodBasePtList_spec` -/

private lemma polyTrim_length_eq {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    (polyTrim K p).length = (M.polyToF p).natDegree + 1 := by
  have hd : polyDeg K p = (M.polyToF p).natDegree := (M.polyToF_natDegree hp).symm
  unfold polyDeg at hd
  have ht_ne : polyTrim K p ≠ [] := by
    intro h0
    have h1 := M.polyToF_trim hp
    rw [h0] at h1
    exact hp_nz (h1.symm.trans (by simp [CompFieldModel.polyToF]))
  cases h : polyTrim K p with
  | nil => exact absurd h ht_ne
  | cons a rest =>
      rw [h] at hd
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_sub_cancel] at hd ⊢
      omega

private lemma polyMonic_length_eq {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    (polyMonic K p).length = (M.polyToF p).natDegree + 1 := by
  have htrim_len := polyTrim_length_eq M hp hp_nz
  have ht_ne : polyTrim K p ≠ [] := by
    intro h0; rw [h0, List.length_nil] at htrim_len; omega
  have htrim_idem : ∀ l : Poly α, polyTrim K (polyTrim K l) = polyTrim K l := by
    intro l; induction l with
    | nil => rfl
    | cons a rest ih =>
        cases h : polyTrim K rest with
        | nil =>
            cases ha : K.isZero a <;> simp [polyTrim, h, ha]
        | cons b bs =>
            rw [h] at ih
            have hstep : polyTrim K (a :: rest) = a :: b :: bs := by
              conv_lhs => unfold polyTrim
              simp only [h, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hstep]
            conv_lhs => unfold polyTrim
            simp only [ih, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have htrim_monic : polyTrim K (polyMonic K p) = polyMonic K p := by
    unfold polyMonic; dsimp only
    cases h : polyTrim K p with
    | nil => exact absurd h ht_ne
    | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, polyScale]
        split_ifs
        · simp [polyTrim]
        · exact htrim_idem _
  have hm_v := M.polyValid_monic hp
  obtain ⟨hm_eq, hm_mon⟩ := M.polyToF_monic hp hp_nz
  have hm_deg : (M.polyToF (polyMonic K p)).natDegree = (M.polyToF p).natDegree := by
    rw [hm_eq, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_nz))]
  have h1 := polyTrim_length_eq M hm_v hm_mon.ne_zero
  rw [htrim_monic, hm_deg] at h1
  exact h1

private lemma polySepPartCharP_length {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {f : Poly α} (hf : M.PolyValid f)
    (hf_nz : M.polyToF f ≠ 0) (hf_sep : (M.polyToF f).Separable) :
    (polySepPartCharP K f).length = (M.polyToF f).natDegree + 1 := by
  obtain ⟨hsf_v, hsf_eq, _, hsf_mon, _⟩ := polySepPartCharP_spec M hf hf_nz hf_sep
  have hsf_deg : (M.polyToF (polySepPartCharP K f)).natDegree = (M.polyToF f).natDegree := by
    rw [hsf_eq, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_nz))]
  unfold polySepPartCharP at hsf_v hsf_deg hsf_mon ⊢
  dsimp only at hsf_v hsf_deg hsf_mon ⊢
  split_ifs with hd
  · exact polyMonic_length_eq M hf hf_nz
  · generalize hq_def : polyDiv K (polyMonic K f) (polyGcd K (polyMonic K f) (polyDeriv K (polyMonic K f))) = q
    rw [hq_def] at hsf_v hsf_deg hsf_mon
    have hfm_v := M.polyValid_monic hf
    have hg_spec := M.polyGcd_spec hfm_v (M.polyValid_deriv hfm_v)
    have hfm_mon := (M.polyToF_monic hf hf_nz).2
    have hg_nz : M.polyToF (polyGcd K (polyMonic K f) (polyDeriv K (polyMonic K f))) ≠ 0 :=
      (hg_spec.2.2.2.2 (Or.inl hfm_mon.ne_zero)).ne_zero
    have hq_v : M.PolyValid q := hq_def ▸ (M.polyDivMod_spec hfm_v hg_spec.1 hg_nz).1
    have hq_nz : M.polyToF q ≠ 0 := by
      intro h0
      have hqz : polyIsZero K q = true := (M.polyIsZero_iff hq_v).mpr h0
      have htr : polyTrim K q = [] := List.isEmpty_iff.mp hqz
      have : M.polyToF (polyMonic K q) = 0 := by
        unfold polyMonic; simp [htr, CompFieldModel.polyToF]
      exact hsf_mon.ne_zero (by simpa [hd] using this)
    have h1 := polyMonic_length_eq M hq_v hq_nz
    have h2 : (M.polyToF (polyMonic K q)).natDegree = (M.polyToF q).natDegree := by
      rw [(M.polyToF_monic hq_v hq_nz).1,
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_nz))]
    have h3 : (M.polyToF (polyMonic K q)).natDegree = (M.polyToF f).natDegree := by
      simpa [hd] using hsf_deg
    rw [← h2, h3] at h1
    exact h1

/-- Characteristic-free specification of `rfFindGoodBasePtList`: given a list `pts` of distinct
valid elements of `F` of length `> 2 * df * dX`, finds `a₀ ∈ pts` such that `F(a₀, Z)` has exact
degree `df` and is separable. -/
lemma rfFindGoodBasePtList_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F)
    {Fbiv : Poly (Poly α)} (hF : M.BivValid Fbiv)
    {df : ℕ} (hdf : 2 ≤ df)
    (hdeg : (M.bivToF Fbiv).natDegree = df)
    (hsep : IsCoprime ((M.bivToF Fbiv).map (polyToRF F))
      (Polynomial.derivative ((M.bivToF Fbiv).map (polyToRF F))))
    {pts : List α} (hpts_v : ∀ a ∈ pts, M.valid a) (hpts_nd : (pts.map M.toF).Nodup)
    (hpts_len : 2 * df * (Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0) < pts.length) :
    let a₀ := rfFindGoodBasePtList K Fbiv df pts
    let fa := rfEvalBase K Fbiv a₀
    M.valid a₀ ∧ (M.polyToF fa).natDegree = df ∧ M.polyToF fa ≠ 0 ∧
      IsCoprime (M.polyToF fa) (Polynomial.derivative (M.polyToF fa)) := by
  classical
  set dX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
  set P : Polynomial (Polynomial F) := M.bivToF Fbiv
  have hP_deg : P.natDegree = df := hdeg
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hP_dX : ∀ j, (P.coeff j).natDegree ≤ dX :=
    bivToF_coeff_natDegree_le M Fbiv dX (foldl_max_polyDeg_ge M Fbiv hF 0).2
  have hP'_dX : ∀ j, (Polynomial.derivative P |>.coeff j).natDegree ≤ dX := by
    intro j
    rw [Polynomial.coeff_derivative]
    have hnat : ((j + 1 : ℕ) : Polynomial F).natDegree = 0 := by
      rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
    calc (P.coeff (j + 1) * ((j : Polynomial F) + 1)).natDegree
        ≤ (P.coeff (j + 1)).natDegree + ((j : Polynomial F) + 1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ dX + 0 := by
          have h1 : ((j : Polynomial F) + 1) = ((j + 1 : ℕ) : Polynomial F) := by push_cast; rfl
          rw [h1, hnat]
          exact add_le_add (hP_dX (j + 1)) le_rfl
      _ = dX := add_zero _
  set d' := (Polynomial.derivative P).natDegree
  have hd'_le : d' ≤ df - 1 := by
    calc d' ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
      _ = df - 1 := by rw [hP_deg]
  set lcP : Polynomial F := P.leadingCoeff
  have hlc_ne : lcP ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hlc_dX : lcP.natDegree ≤ dX := hP_dX P.natDegree
  set R : Polynomial F := Polynomial.resultant P (Polynomial.derivative P) df d'
  have hR_deg : R.natDegree ≤ (df + d') * dX :=
    natDegree_resultant_le P (Polynomial.derivative P) df d' dX hP_dX hP'_dX
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hmap : polyToRF F R = 0 := by rw [hR0, map_zero]
    have hmap_eq : polyToRF F R =
        Polynomial.resultant (P.map (polyToRF F))
          (Polynomial.derivative (P.map (polyToRF F))) df d' := by
      dsimp only [R]
      rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
    rw [hmap_eq] at hmap
    have hPmap_deg : (P.map (polyToRF F)).natDegree = df := by
      rw [Polynomial.natDegree_map_eq_of_injective polyToRF_injective, hP_deg]
    have hP'map_deg : (Polynomial.derivative (P.map (polyToRF F))).natDegree = d' := by
      rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective polyToRF_injective]
    have hne := Polynomial.resultant_ne_zero (P.map (polyToRF F))
      (Polynomial.derivative (P.map (polyToRF F))) hsep
    rw [hPmap_deg, hP'map_deg] at hne
    exact hne hmap
  set bad : Polynomial F := lcP * R
  have hbad_ne : bad ≠ 0 := mul_ne_zero hlc_ne hR_ne
  have hbad_deg : bad.natDegree ≤ 2 * df * dX := by
    calc (lcP * R).natDegree ≤ lcP.natDegree + R.natDegree := Polynomial.natDegree_mul_le
      _ ≤ dX + (df + d') * dX := add_le_add hlc_dX hR_deg
      _ = (df + d' + 1) * dX := by ring
      _ ≤ (2 * df) * dX := Nat.mul_le_mul_right dX (by omega)
  have hgood_of_ne : ∀ a : α, M.valid a → bad.eval (M.toF a) ≠ 0 →
      let fa := rfEvalBase K Fbiv a
      (polyDeg K fa == df && isSqfreeGen K fa) = true := by
    intro a ha hk
    have hlc_a : lcP.eval (M.toF a) ≠ 0 := fun h0 => hk (by simp [bad, h0])
    have hR_a : R.eval (M.toF a) ≠ 0 := fun h0 => hk (by simp [bad, h0])
    obtain ⟨hfa_v, hfa_eq⟩ := rfEvalBase_spec M hF ha
    set ev := Polynomial.evalRingHom (M.toF a)
    have hfa_deg : (M.polyToF (rfEvalBase K Fbiv a)).natDegree = df := by
      rw [hfa_eq]
      have hlc_ev : ev P.leadingCoeff ≠ 0 := by simpa [ev, lcP] using hlc_a
      have hle : (P.map ev).natDegree ≤ df := Polynomial.natDegree_map_le.trans hP_deg.le
      have hge : df ≤ (P.map ev).natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, ← hP_deg, ← Polynomial.leadingCoeff]
        exact hlc_ev
      exact le_antisymm hle hge
    have hfa_nz : M.polyToF (rfEvalBase K Fbiv a) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hfa_deg; omega
    have hfa_cop : IsCoprime (M.polyToF (rfEvalBase K Fbiv a))
        (Polynomial.derivative (M.polyToF (rfEvalBase K Fbiv a))) := by
      rw [hfa_eq]
      have hmap_R : ev R =
          Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)) df d' := by
        dsimp only [R]
        rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
      have hdeg1 : (P.map ev).natDegree ≤ df := by rw [← hfa_eq]; exact le_of_eq hfa_deg
      have hdeg2 : (Polynomial.derivative (P.map ev)).natDegree ≤ d' := by
        rw [Polynomial.derivative_map]; exact Polynomial.natDegree_map_le
      have hres_ne : Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)) df d' ≠ 0 := by
        rw [← hmap_R]; simpa [ev] using hR_a
      obtain ⟨u0, v0, _, _, huv⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant (P.map ev) (Polynomial.derivative (P.map ev))
          hdeg1 hdeg2 (Or.inl (by omega))
      have hunit : IsUnit (Polynomial.C
          (Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)) df d')) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hres_ne)
      obtain ⟨w, hw⟩ := hunit.exists_left_inv
      refine ⟨w * u0, w * v0, ?_⟩
      calc w * u0 * P.map ev + w * v0 * Polynomial.derivative (P.map ev)
          = w * (P.map ev * u0 + Polynomial.derivative (P.map ev) * v0) := by ring
        _ = w * Polynomial.C (Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)) df d') := by
          rw [huv]
        _ = 1 := hw
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [← M.polyToF_natDegree hfa_v, hfa_deg], (isSqfreeGen_iff M hfa_v).mpr ⟨hfa_nz, hfa_cop⟩⟩
  have hex : ∃ a ∈ pts, bad.eval (M.toF a) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (pts.map M.toF).toFinset ⊆ bad.roots.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hbad_ne, Polynomial.IsRoot]
      exact hall a ha
    have hcard : pts.length ≤ bad.natDegree := by
      calc pts.length = (pts.map M.toF).length := (List.length_map _).symm
        _ = (pts.map M.toF).toFinset.card := (List.toFinset_card_of_nodup hpts_nd).symm
        _ ≤ bad.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ bad.roots.card := Multiset.toFinset_card_le _
        _ ≤ bad.natDegree := Polynomial.card_roots' bad
    omega
  have hret_spec : ∀ (l : List α), (∀ a ∈ l, M.valid a) → (∃ a ∈ l, bad.eval (M.toF a) ≠ 0) →
      let a₀ := rfFindGoodBasePtList K Fbiv df l
      M.valid a₀ ∧ (polyDeg K (rfEvalBase K Fbiv a₀) == df && isSqfreeGen K (rfEvalBase K Fbiv a₀)) = true := by
    intro l
    induction l with
    | nil => intro _ ⟨a, ha, _⟩; simp at ha
    | cons a rest ih =>
        intro hl hex'
        unfold rfFindGoodBasePtList
        dsimp only
        split_ifs with hcond
        · exact ⟨hl a List.mem_cons_self, hcond⟩
        · apply ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          obtain ⟨b, hb, hb_ne⟩ := hex'
          rcases List.mem_cons.mp hb with hb_eq | hb'
          · subst hb_eq; exact absurd (hgood_of_ne b (hl b List.mem_cons_self) hb_ne) hcond
          · exact ⟨b, hb', hb_ne⟩
  obtain ⟨ha₀_v, htrue⟩ := hret_spec pts hpts_v hex
  simp only [Bool.and_eq_true, beq_iff_eq] at htrue
  have hfa_v : M.PolyValid (rfEvalBase K Fbiv (rfFindGoodBasePtList K Fbiv df pts)) :=
    (rfEvalBase_spec M hF ha₀_v).1
  have ⟨hfa_nz, hfa_cop⟩ := (isSqfreeGen_iff M hfa_v).mp htrue.2
  exact ⟨ha₀_v, by rw [M.polyToF_natDegree hfa_v]; exact htrue.1, hfa_nz, hfa_cop⟩

/-! ## Section 2: Shared `rfGeomOrbitScale_spec` (Characteristic-Free) -/

private lemma rfGeomOrbitScale_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F)
    {sf : Poly (RatFuncPoly α)} (hsf_v : (ratFuncModel M).PolyValid sf)
    (hsf_mon : ((ratFuncModel M).polyToF sf).Monic)
    {df : ℕ} (hdf : 2 ≤ df) (hsf_deg : ((ratFuncModel M).polyToF sf).natDegree = df)
    (hsf_len : sf.length = df + 1)
    {m : Poly α} (hm_v : M.PolyValid m) [hm_fact : Fact (Irreducible (M.polyToF m))]
    (hm_mon : (M.polyToF m).Monic)
    {gals : List (Poly α)}
    (hgal_v : ∀ g ∈ gals, (M.extFieldModel m hm_v).valid g)
    (hgal_split : (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) =
      (gals.map fun g => Polynomial.X - Polynomial.C ((M.extFieldModel m hm_v).toF g)).prod)
    (hgal_nd : (gals.map (M.extFieldModel m hm_v).toF).Nodup)
    (hgal_len : gals.length = (M.polyToF m).natDegree)
    {a₀L : Poly α} (ha₀L_v : (M.extFieldModel m hm_v).valid a₀L)
    {rootsW : List (Poly α)}
    (hrootsW_v : ∀ r ∈ rootsW, (M.extFieldModel m hm_v).valid r)
    (hrootsW_nd : (rootsW.map (M.extFieldModel m hm_v).toF).Nodup)
    (hFmonL_eval :
      let Fbiv := rfClearDenom K sf
      let D := Fbiv.getLastD (polyOne K)
      let FmonK : Poly (Poly α) :=
        (Fbiv.zipIdx).map fun (c, j) =>
          if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
      let FmonL := FmonK.map fun cX => cX.map (polyC K)
      let ML := M.extFieldModel m hm_v
      (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF a₀L)) =
        (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod) :
    let RF := ratFuncField K
    let MF := ratFuncModel M
    let L := extField K m
    let Fbiv := rfClearDenom K sf
    let D := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly α) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    let FmonL := FmonK.map fun cX => cX.map (polyC K)
    let geomFactors := geomFactor L FmonL a₀L rootsW
    let orbitFactors := groupGalOrbitsAux K m gals (geomFactors.length + 1) geomFactors
    let D_rf := rfOfPoly K D
    let res := orbitFactors.map fun gK =>
      let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
        RF.mul (rfOfPoly K cX) (RF.pow D_rf j)
      polyMonic RF raw
    (∀ g ∈ res, MF.PolyValid g ∧ (MF.polyToF g).Monic ∧ Irreducible (MF.polyToF g)) ∧
    (res.map MF.polyToF).prod = MF.polyToF sf := by
  let RF := ratFuncField K
  let MF := ratFuncModel M
  let L := extField K m
  let ML := M.extFieldModel m hm_v
  let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
  have hι_inj : Function.Injective ι := ι.injective
  set Fbiv := rfClearDenom K sf
  obtain ⟨hFbiv_v, hFbiv_len_eq, D_clear, hD_clear_ne, hFbiv_map⟩ := rfClearDenom_spec M hsf_v
  have hFbiv_len : Fbiv.length = df + 1 := by rw [hFbiv_len_eq, hsf_len]
  have hFbiv_ne : Fbiv ≠ [] := by intro h; rw [h] at hFbiv_len; simp at hFbiv_len
  have hD_clear_rf_ne : polyToRF F D_clear ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_clear_ne
  have hFbiv_map_deg : ((M.bivToF Fbiv).map (polyToRF F)).natDegree = df := by
    rw [hFbiv_map, Polynomial.natDegree_C_mul hD_clear_rf_ne, hsf_deg]
  have hFbiv_deg : (M.bivToF Fbiv).natDegree = df := by
    rwa [Polynomial.natDegree_map_eq_of_injective polyToRF_injective] at hFbiv_map_deg
  set D := Fbiv.getLastD (polyOne K)
  have hD_mem : D ∈ Fbiv := by
    rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne]
    exact List.getLast_mem hFbiv_ne
  have hD_v : M.PolyValid D := hFbiv_v D hD_mem
  have hD_eq_lc : M.polyToF D = (M.bivToF Fbiv).leadingCoeff := by
    have hcoeff_last : (M.bivToF Fbiv).coeff df = M.polyToF D := by
      have hget : ∀ (l : Poly (Poly α)) (j : ℕ),
          (M.bivToF l).coeff j = match l[j]? with | some c => M.polyToF c | none => 0 := by
        intro l; induction l with
        | nil => intro j; simp [CompFieldModel.bivToF]
        | cons a rest ih =>
            intro j; cases j with
            | zero => simp [CompFieldModel.bivToF_cons]
            | succ j => simp [CompFieldModel.bivToF_cons, ih j]
      rw [hget Fbiv df, List.getElem?_eq_getElem (by omega : df < Fbiv.length)]
      have hlast : Fbiv[df]'(by omega) = D := by
        rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne,
          List.getLast_eq_getElem]
        congr 1; omega
      rw [hlast]
    rw [Polynomial.leadingCoeff, hFbiv_deg, hcoeff_last]
  have hD_eq_Dclear : M.polyToF D = D_clear := by
    have hlc1 : ((M.bivToF Fbiv).map (polyToRF F)).leadingCoeff = polyToRF F D_clear := by
      rw [hFbiv_map, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hsf_mon.leadingCoeff, mul_one]
    have hlc2 : ((M.bivToF Fbiv).map (polyToRF F)).leadingCoeff = polyToRF F (M.polyToF D) := by
      rw [Polynomial.leadingCoeff_map_of_injective polyToRF_injective, ← hD_eq_lc]
    exact polyToRF_injective (hlc2.symm.trans hlc1)
  have hD_ne : M.polyToF D ≠ 0 := by rw [hD_eq_Dclear]; exact hD_clear_ne
  set D_rf := rfOfPoly K D
  obtain ⟨hD_rf_v, hD_rf_eq⟩ := rfOfPoly_spec M hD_v
  have hD_rf_ne : MF.toF D_rf ≠ 0 := by
    rw [hD_rf_eq]; exact mt (polyToRF_eq_zero_iff _).mp hD_ne
  set FmonK : Poly (Poly α) :=
    (Fbiv.zipIdx).map fun (c, j) =>
      if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
  obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_coeff⟩ :=
    buildFmonK_rf_spec M hFbiv_v (by omega) hFbiv_len rfl
  have hFmonK_scale : scaleZEquiv hD_rf_ne ((M.bivToF FmonK).map (polyToRF F)) =
      Polynomial.C (MF.toF D_rf ^ df) * MF.polyToF sf := by
    ext j
    rw [scaleZEquiv_coeff, Polynomial.coeff_map, hFmonK_coeff j, Polynomial.coeff_C_mul]
    by_cases hjdf : j = df
    · rw [hjdf]
      simp only [↓reduceIte, map_one, one_mul, hD_rf_eq]
      have hsf_lc : (MF.polyToF sf).coeff df = 1 := by
        rw [← hsf_deg]; exact hsf_mon.leadingCoeff
      rw [hsf_lc, mul_one]
    · by_cases hjlt : j < df
      · simp only [hjdf, hjlt, ↓reduceIte, map_mul, map_pow, hD_rf_eq]
        have hcoeff_F : polyToRF F ((M.bivToF Fbiv).coeff j) =
            polyToRF F D_clear * (MF.polyToF sf).coeff j := by
          have := congr_arg (fun p => p.coeff j) hFbiv_map
          simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
        rw [hcoeff_F, ← hD_eq_Dclear, hD_rf_eq]
        have hexp : 1 + (df - 1 - j) + j = df := by omega
        rw [show M.polyToF (Fbiv.getLastD (polyOne K)) = M.polyToF D from rfl]
        calc polyToRF F (M.polyToF D) * (MF.polyToF sf).coeff j *
              polyToRF F (M.polyToF D) ^ (df - 1 - j) * polyToRF F (M.polyToF D) ^ j
            = polyToRF F (M.polyToF D) ^ (1 + (df - 1 - j) + j) * (MF.polyToF sf).coeff j := by
              rw [pow_add, pow_add, pow_one]; ring
          _ = polyToRF F (M.polyToF D) ^ df * (MF.polyToF sf).coeff j := by rw [hexp]
      · simp only [hjdf, hjlt, ↓reduceIte, map_zero, zero_mul]
        have hjgt : (MF.polyToF sf).natDegree < j := by dsimp only [MF]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, mul_zero]
  set FmonL : Poly (Poly (Poly α)) := FmonK.map fun cX => cX.map (polyC K)
  obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M hm_v hm_mon FmonK hFmonK_v
  have hFmonL_mon : (ML.bivToF FmonL).Monic := by
    rw [hFmonL_eq]; exact hFmonK_mon.map _
  have hFmonL_deg_pos : 1 ≤ (ML.bivToF FmonL).natDegree := by
    rw [hFmonL_eq, hFmonK_mon.natDegree_map, hFmonK_deg]; omega
  set geomFactors := geomFactor L FmonL a₀L rootsW
  obtain ⟨hgeom_all, hgeom_prod⟩ :=
    ML.geomFactor_spec hFmonL_v hFmonL_mon hFmonL_deg_pos ha₀L_v hrootsW_v hrootsW_nd hFmonL_eval
  -- Nodup of `geomFactors.map ML.bivToF`:
  have hgeom_nd : (geomFactors.map ML.bivToF).Nodup := by
    have hdup_sq : ∀ (l : List (Polynomial (Polynomial (AdjoinRoot (M.polyToF m))))), ¬ l.Nodup →
        ∃ p ∈ l, p * p ∣ l.prod := by
      intro l; induction l with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons a tl iht =>
          intro hnd
          rw [List.nodup_cons, not_and_or, not_not] at hnd
          rcases hnd with ha_mem | htl_nd
          · refine ⟨a, by simp, ?_⟩
            rw [List.prod_cons]; exact mul_dvd_mul_left a (List.dvd_prod ha_mem)
          · obtain ⟨p, hp_mem, hp_dvd⟩ := iht htl_nd
            refine ⟨p, by simp [hp_mem], ?_⟩
            rw [List.prod_cons]; exact dvd_mul_of_dvd_right hp_dvd a
    by_contra hnd
    obtain ⟨p, hp_mem, hp_dvd⟩ := hdup_sq (geomFactors.map ML.bivToF) hnd
    obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hp_mem
    have hg_sp := hgeom_all g hg_mem
    rw [hgeom_prod] at hp_dvd
    let ev := Polynomial.evalRingHom (ML.toF a₀L)
    have hsq_ev : ((ML.bivToF g).map ev) * ((ML.bivToF g).map ev) ∣
        (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
      rw [← hFmonL_eval, ← Polynomial.map_mul]
      exact map_dvd (Polynomial.mapRingHom ev) hp_dvd
    have hg_ev_mon : ((ML.bivToF g).map ev).Monic := hg_sp.2.1.map ev
    have hg_ev_deg : 1 ≤ ((ML.bivToF g).map ev).natDegree := by
      rw [hg_sp.2.1.natDegree_map]; exact hg_sp.2.2.1
    have hprod_ev : (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod =
        ((rootsW.map ML.toF).map fun r => Polynomial.X - Polynomial.C r).prod := by
      simp [List.map_map, Function.comp_def]
    have hex_r : ∃ r₀ ∈ rootsW.map ML.toF,
        Polynomial.X - Polynomial.C r₀ ∣ (ML.bivToF g).map ev := by
      have hdvd1 : (ML.bivToF g).map ev ∣
          ((rootsW.map ML.toF).map fun r => Polynomial.X - Polynomial.C r).prod := by
        rw [← hprod_ev]; exact dvd_trans (dvd_mul_right _ _) hsq_ev
      have hgen_r : ∀ (rs : List (AdjoinRoot (M.polyToF m)))
          (q : Polynomial (AdjoinRoot (M.polyToF m))), q.Monic → 1 ≤ q.natDegree →
          q ∣ (rs.map fun r => Polynomial.X - Polynomial.C r).prod →
          ∃ r₀ ∈ rs, Polynomial.X - Polynomial.C r₀ ∣ q := by
        intro rs; induction rs with
        | nil =>
            intro q _ hqd hd; simp at hd
            have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd); omega
        | cons r tl iht =>
            intro q hqm hqd hd
            rw [List.map_cons, List.prod_cons] at hd
            by_cases hqr : Polynomial.X - Polynomial.C r ∣ q
            · exact ⟨r, by simp, hqr⟩
            · have hcop : IsCoprime (Polynomial.X - Polynomial.C r) q :=
                (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr hqr
              have hq_tl : q ∣ (tl.map fun x => Polynomial.X - Polynomial.C x).prod :=
                hcop.symm.dvd_of_dvd_mul_left hd
              obtain ⟨r₀, hr₀, hr₀_dvd⟩ := iht q hqm hqd hq_tl
              exact ⟨r₀, by simp [hr₀], hr₀_dvd⟩
      exact hgen_r (rootsW.map ML.toF) ((ML.bivToF g).map ev) hg_ev_mon hg_ev_deg hdvd1
    obtain ⟨r₀, hr₀_mem, hr₀_dvd⟩ := hex_r
    have hsq_lin : (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₀) ∣
        ((rootsW.map ML.toF).map fun r => Polynomial.X - Polynomial.C r).prod := by
      rw [← hprod_ev]; exact dvd_trans (mul_dvd_mul hr₀_dvd hr₀_dvd) hsq_ev
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hr₀_mem
    have hnd_split := hrootsW_nd
    rw [hl_eq] at hnd_split hsq_lin
    rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at hsq_lin
    have hlin_ne : (Polynomial.X - Polynomial.C r₀ : Polynomial (AdjoinRoot (M.polyToF m))) ≠ 0 :=
      (Polynomial.monic_X_sub_C r₀).ne_zero
    have hdvd_rem : Polynomial.X - Polynomial.C r₀ ∣
        (l₁.map fun r => Polynomial.X - Polynomial.C r).prod *
          (l₂.map fun r => Polynomial.X - Polynomial.C r).prod := by
      obtain ⟨w, hw⟩ := hsq_lin
      refine ⟨w, mul_left_cancel₀ hlin_ne ?_⟩
      linear_combination hw
    have heval0 : ((l₁.map fun r => Polynomial.X - Polynomial.C r).prod *
        (l₂.map fun r => Polynomial.X - Polynomial.C r).prod).eval r₀ = 0 := by
      obtain ⟨w, hw⟩ := hdvd_rem
      rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    rw [Polynomial.eval_mul, mul_eq_zero] at heval0
    have heval_prod : ∀ (l : List (AdjoinRoot (M.polyToF m))),
        (l.map fun r => Polynomial.X - Polynomial.C r).prod.eval r₀ = 0 → r₀ ∈ l := by
      intro l; induction l with
      | nil => simp
      | cons a tl iht =>
          simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, List.mem_cons]
          rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (iht h)
    rcases heval0 with h1 | h2
    · exact (List.nodup_append.mp hnd_split).2.2 r₀ (heval_prod l₁ h1) r₀ (by simp) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1 (heval_prod l₂ h2)
  have hgal_roots : ∀ σ ∈ gals,
      (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m)) (ML.toF σ) = 0 := by
    intro σ hσ
    rw [← Polynomial.eval_map, hgal_split]
    obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hσ
      (f := fun g => Polynomial.X - Polynomial.C (ML.toF g)))
    rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  have hgeom_closed : ∀ g ∈ geomFactors, ∀ σ ∈ gals,
      ∃ g' ∈ geomFactors, ML.bivToF (bivGalApply K m σ g) = ML.bivToF g' := by
    intro g hg σ hσ
    have hg_sp := hgeom_all g hg
    have ⟨_, hgσ_eq⟩ := bivGalApply_spec M hm_v hm_mon (hgal_v σ hσ) (hgal_roots σ hσ) hg_sp.1
    let φ := (adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)).toRingHom
    have hFmonL_fix : (ML.bivToF FmonL).map (Polynomial.mapRingHom φ) = ML.bivToF FmonL := by
      rw [hFmonL_eq, Polynomial.map_map, Polynomial.mapRingHom_comp]
      have hcomp : φ.comp ι = ι := RingHom.ext fun a =>
        (adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)).commutes a
      rw [hcomp]
    have hg_dvd : ML.bivToF g ∣ ML.bivToF FmonL := by
      rw [← hgeom_prod]; exact List.dvd_prod (List.mem_map_of_mem hg)
    have hgσ_dvd : ML.bivToF (bivGalApply K m σ g) ∣ (geomFactors.map ML.bivToF).prod := by
      rw [hgeom_prod, hgσ_eq, ← hFmonL_fix]
      exact map_dvd (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) hg_dvd
    have hgσ_irred : Irreducible (ML.bivToF (bivGalApply K m σ g)) := by
      rw [hgσ_eq]; exact hg_sp.2.2.2 (AdjoinRoot (M.polyToF m)) φ
    have hgσ_mon : (ML.bivToF (bivGalApply K m σ g)).Monic := by
      rw [hgσ_eq]; exact hg_sp.2.1.map _
    have hprime : Prime (ML.bivToF (bivGalApply K m σ g)) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hgσ_irred
    have hex_dvd_list : ∀ (ps : List (Polynomial (Polynomial (AdjoinRoot (M.polyToF m))))),
        ML.bivToF (bivGalApply K m σ g) ∣ ps.prod →
        ∃ p ∈ ps, ML.bivToF (bivGalApply K m σ g) ∣ p := by
      intro ps; induction ps with
      | nil => intro h; exact absurd (isUnit_of_dvd_one h) hprime.not_unit
      | cons a tl iht =>
          intro h; rw [List.prod_cons] at h
          rcases hprime.dvd_or_dvd h with ha | htl
          · exact ⟨a, by simp, ha⟩
          · obtain ⟨p, hp, hdp⟩ := iht htl; exact ⟨p, by simp [hp], hdp⟩
    obtain ⟨p, hp_mem, hp_dvd⟩ := hex_dvd_list (geomFactors.map ML.bivToF) hgσ_dvd
    obtain ⟨g', hg'_mem, rfl⟩ := List.mem_map.mp hp_mem
    have hg'_sp := hgeom_all g' hg'_mem
    have hg'_irred : Irreducible (ML.bivToF g') := by
      have h1 := hg'_sp.2.2.2 (AdjoinRoot (M.polyToF m)) (RingHom.id _)
      have hmr : Polynomial.mapRingHom (RingHom.id (AdjoinRoot (M.polyToF m))) =
          RingHom.id (Polynomial (AdjoinRoot (M.polyToF m))) :=
        RingHom.ext fun _ => Polynomial.map_id
      rwa [hmr, Polynomial.map_id] at h1
    have hassoc := hgσ_irred.associated_of_dvd hg'_irred hp_dvd
    exact ⟨g', hg'_mem, Polynomial.eq_of_monic_of_associated hgσ_mon hg'_sp.2.1 hassoc⟩
  set orbitFactors := groupGalOrbitsAux K m gals (geomFactors.length + 1) geomFactors
  obtain ⟨horb_all, horb_prod⟩ :=
    groupGalOrbitsAux_spec M hm_v hm_mon hgal_v hgal_roots hgal_nd hgal_len
      (geomFactors.length + 1) geomFactors
      (fun g hg => by
        have h := hgeom_all g hg
        have hir : Irreducible (ML.bivToF g) := by
          have h1 := h.2.2.2 (AdjoinRoot (M.polyToF m)) (RingHom.id _)
          have hmr : Polynomial.mapRingHom (RingHom.id (AdjoinRoot (M.polyToF m))) =
              RingHom.id (Polynomial (AdjoinRoot (M.polyToF m))) :=
            RingHom.ext fun _ => Polynomial.map_id
          rwa [hmr, Polynomial.map_id] at h1
        exact ⟨h.1, h.2.1, hir⟩)
      hgeom_nd hgeom_closed (Nat.lt_succ_self _)
  have horb_prod_K : (orbitFactors.map M.bivToF).prod = M.bivToF FmonK := by
    have hinj : Function.Injective (Polynomial.map (Polynomial.mapRingHom ι)) :=
      Polynomial.map_injective _ (Polynomial.map_injective ι hι_inj)
    apply hinj
    rw [Polynomial.map_list_prod, List.map_map]
    exact horb_prod.trans (hgeom_prod.trans hFmonL_eq)
  set res := orbitFactors.map fun gK =>
    let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
      RF.mul (rfOfPoly K cX) (RF.pow D_rf j)
    polyMonic RF raw
  have hfactor_ok : ∀ gK ∈ orbitFactors,
      let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
        RF.mul (rfOfPoly K cX) (RF.pow D_rf j)
      let gm := polyMonic RF raw
      MF.PolyValid gm ∧ (MF.polyToF gm).Monic ∧ Irreducible (MF.polyToF gm) ∧
      MF.polyToF gm = Polynomial.C ((MF.toF D_rf ^ (M.bivToF gK).natDegree)⁻¹) *
        scaleZEquiv hD_rf_ne ((M.bivToF gK).map (polyToRF F)) := by
    intro gK hgK
    have ⟨hgK_v, hgK_mon, hgK_irred⟩ := horb_all gK hgK
    obtain ⟨hraw_v, hraw_eq⟩ := scaleBack_rf_spec M hD_rf_v hD_rf_ne gK hgK_v
    have hgK_map_mon : ((M.bivToF gK).map (polyToRF F)).Monic := hgK_mon.map (polyToRF F)
    have hgK_map_deg : ((M.bivToF gK).map (polyToRF F)).natDegree = (M.bivToF gK).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (polyToRF_injective (F := F)) _
    have hgK_map_irred : Irreducible ((M.bivToF gK).map (polyToRF F)) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
        (K := RatFunc F) hgK_mon.isPrimitive).mp hgK_irred
    have hraw_irred : Irreducible (MF.polyToF ((gK.zipIdx).map fun (cX, j) =>
        RF.mul (rfOfPoly K cX) (RF.pow D_rf j))) := by
      rw [hraw_eq]
      exact (MulEquiv.irreducible_iff (scaleZEquiv hD_rf_ne).toMulEquiv).mpr hgK_map_irred
    have hraw_lc : (MF.polyToF ((gK.zipIdx).map fun (cX, j) =>
        RF.mul (rfOfPoly K cX) (RF.pow D_rf j))).leadingCoeff =
        MF.toF D_rf ^ (M.bivToF gK).natDegree := by
      rw [hraw_eq, scaleZEquiv_leadingCoeff, hgK_map_mon.leadingCoeff, hgK_map_deg, one_mul]
    have hraw_ne : MF.polyToF ((gK.zipIdx).map fun (cX, j) =>
        RF.mul (rfOfPoly K cX) (RF.pow D_rf j)) ≠ 0 := hraw_irred.ne_zero
    have hmon_v := MF.polyValid_monic hraw_v
    obtain ⟨hmon_eq, hmon_mon⟩ := MF.polyToF_monic hraw_v hraw_ne
    have hmon_irred : Irreducible (MF.polyToF (polyMonic RF ((gK.zipIdx).map fun (cX, j) =>
        RF.mul (rfOfPoly K cX) (RF.pow D_rf j)))) := by
      rw [hmon_eq]
      exact irreducible_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hraw_ne)) hraw_irred
    refine ⟨hmon_v, hmon_mon, hmon_irred, ?_⟩
    rw [hmon_eq, hraw_lc, hraw_eq]
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases List.mem_map.mp hg with ⟨gK, hgK, rfl⟩
    have h := hfactor_ok gK hgK
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have hprod_aux : ∀ l : List (Poly (Poly α)), (∀ gK ∈ l, gK ∈ orbitFactors) →
        ((l.map fun gK => polyMonic RF ((gK.zipIdx).map fun (cX, j) =>
          RF.mul (rfOfPoly K cX) (RF.pow D_rf j))).map MF.polyToF).prod =
        Polynomial.C ((MF.toF D_rf ^ (l.map fun gK => (M.bivToF gK).natDegree).sum)⁻¹) *
          scaleZEquiv hD_rf_ne (((l.map M.bivToF).prod).map (polyToRF F)) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons gK rest ih =>
          intro hl
          have hgK := hl gK (by simp)
          have hrest := ih (fun x hx => hl x (by simp [hx]))
          have h1 := (hfactor_ok gK hgK).2.2.2
          simp only [List.map_cons, List.prod_cons, List.sum_cons, hrest, h1,
            Polynomial.map_mul, map_mul, pow_add, mul_inv]
          ring
    have hsum_deg : (orbitFactors.map fun gK => (M.bivToF gK).natDegree).sum = df := by
      have hnat : ∀ l : List (Poly (Poly α)), (∀ gK ∈ l, (M.bivToF gK).Monic) →
          ((l.map M.bivToF).prod).natDegree = (l.map fun gK => (M.bivToF gK).natDegree).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons gK rest ih =>
            intro hl
            have hgK_m := hl gK (by simp)
            have hrest_m : ((rest.map M.bivToF).prod).Monic := by
              have hgen : ∀ r : List (Poly (Poly α)), (∀ x ∈ r, (M.bivToF x).Monic) →
                  ((r.map M.bivToF).prod).Monic := by
                intro r; induction r with
                | nil => intro _; exact Polynomial.monic_one
                | cons a as iha =>
                    intro hr; rw [List.map_cons, List.prod_cons]
                    exact (hr a (by simp)).mul (iha fun x hx => hr x (by simp [hx]))
              exact hgen rest (fun x hx => hl x (by simp [hx]))
            rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
              Polynomial.natDegree_mul hgK_m.ne_zero hrest_m.ne_zero,
              ih (fun x hx => hl x (by simp [hx]))]
      rw [← hnat orbitFactors (fun g hg => (horb_all g hg).2.1), horb_prod_K, hFmonK_deg]
    rw [hprod_aux orbitFactors (fun _ h => h), hsum_deg, horb_prod_K, hFmonK_scale,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero df hD_rf_ne), map_one, one_mul]

/-! ## Section 3: `factorPolyRatFuncWithPts_spec` (Infinite Constant Field) -/

/-- Specification of `factorPolyRatFuncWithPts` over any constant field `F` with a splitting-field
oracle `splitK` and a sufficiently long list `pts` of distinct valid points. -/
theorem factorPolyRatFuncWithPts_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F)
    (splitK : Poly α → SplitDataGen α)
    (hsplit : ∀ g : Poly α, M.PolyValid g → M.polyToF g ≠ 0 → (M.polyToF g).Separable →
      let sd := splitK g
      ∃ (hm_v : M.PolyValid sd.minpoly) (hm_irred : Irreducible (M.polyToF sd.minpoly)),
        haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
        let ML := M.extFieldModel sd.minpoly hm_v
        (M.polyToF sd.minpoly).Monic ∧
        (∀ r ∈ sd.roots, ML.valid r) ∧
        (M.polyToF g).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
          Polynomial.C ((AdjoinRoot.of (M.polyToF sd.minpoly)) (M.polyToF g).leadingCoeff) *
            (sd.roots.map fun r =>
              (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
                Polynomial.C (ML.toF r)).prod ∧
        (sd.roots.map ML.toF).Nodup ∧
        (∀ h ∈ sd.galElems, ML.valid h) ∧
        (M.polyToF sd.minpoly).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
          (sd.galElems.map fun h =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
              Polynomial.C (ML.toF h)).prod ∧
        (sd.galElems.map ML.toF).Nodup ∧
        sd.galElems.length = (M.polyToF sd.minpoly).natDegree)
    {pts : List α} (hpts_v : ∀ a ∈ pts, M.valid a) (hpts_nd : (pts.map M.toF).Nodup)
    {f : Poly (RatFuncPoly α)} (hf : (ratFuncModel M).PolyValid f)
    (hf_nz : (ratFuncModel M).polyToF f ≠ 0) (hf_sep : ((ratFuncModel M).polyToF f).Separable)
    (hpts_len :
      let sf := polySepPartCharP (ratFuncField K) f
      let df := polyDeg (ratFuncField K) sf
      let Fbiv := rfClearDenom K sf
      2 * df * (Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0) < pts.length) :
    let MF := ratFuncModel M
    let res := factorPolyRatFuncWithPts K splitK pts f
    (∀ g ∈ res, MF.PolyValid g ∧ (MF.polyToF g).Monic ∧ Irreducible (MF.polyToF g)) ∧
    (res.map MF.polyToF).prod = Polynomial.C (MF.polyToF f).leadingCoeff⁻¹ * MF.polyToF f := by
  let RF := ratFuncField K
  let MF := ratFuncModel M
  set sf := polySepPartCharP RF f
  obtain ⟨hsf_v, hsf_eq, _, hsf_mon, _⟩ := polySepPartCharP_spec MF hf hf_nz hf_sep
  have hsf_sep : (MF.polyToF sf).Separable := by
    rw [hsf_eq]
    have hlc_ne : (MF.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
    change IsCoprime _ _
    rw [Polynomial.derivative_C_mul]
    obtain ⟨u, v, huv⟩ := hf_sep
    refine ⟨Polynomial.C (MF.polyToF f).leadingCoeff * u,
      Polynomial.C (MF.polyToF f).leadingCoeff * v, ?_⟩
    calc Polynomial.C _ * u * (Polynomial.C _ * MF.polyToF f) +
          Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (MF.polyToF f))
        = (Polynomial.C (MF.polyToF f).leadingCoeff * Polynomial.C (MF.polyToF f).leadingCoeff⁻¹) *
            (u * MF.polyToF f + v * Polynomial.derivative (MF.polyToF f)) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
  set df := polyDeg RF sf
  have hsf_deg : (MF.polyToF sf).natDegree = df := MF.polyToF_natDegree hsf_v
  by_cases hdf0 : df = 0
  · have hsf_eq1 : MF.polyToF sf = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hsf_mon (hsf_deg.trans hdf0)
    have hres : factorPolyRatFuncWithPts K splitK pts f = [] := by
      unfold factorPolyRatFuncWithPts; simp [RF, sf, df, hdf0]
    dsimp only; rw [hres, ← hsf_eq, hsf_eq1]
    exact ⟨by intro g hg; simp at hg, by simp⟩
  · by_cases hdf1 : df = 1
    · have hsf_irred : Irreducible (MF.polyToF sf) :=
        Polynomial.irreducible_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hsf_mon.ne_zero, hsf_deg, hdf1]; rfl)
      have hres : factorPolyRatFuncWithPts K splitK pts f = [sf] := by
        unfold factorPolyRatFuncWithPts
        have h0 : (df == 0) = false := beq_false_of_ne hdf0
        have h1 : (df == 1) = true := beq_iff_eq.mpr hdf1
        simp [RF, sf, df, h0, h1]
      dsimp only; rw [hres, ← hsf_eq]
      refine ⟨fun g hg => ?_, by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl⟩
      simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hsf_v, hsf_mon, hsf_irred⟩
    · have hdf2 : 2 ≤ df := by omega
      have hsf_len : sf.length = df + 1 := by
        have h1 := polySepPartCharP_length MF hf hf_nz hf_sep
        have h2 : (MF.polyToF f).natDegree = df := by
          rw [← hsf_deg, hsf_eq,
            Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_nz))]
        exact h1.trans (by rw [h2])
      set Fbiv := rfClearDenom K sf
      obtain ⟨hFbiv_v, hFbiv_len_eq, D_clear, hD_clear_ne, hFbiv_map⟩ := rfClearDenom_spec M hsf_v
      have hFbiv_len : Fbiv.length = df + 1 := by rw [hFbiv_len_eq, hsf_len]
      have hFbiv_ne : Fbiv ≠ [] := by intro h; rw [h] at hFbiv_len; simp at hFbiv_len
      have hD_clear_rf_ne : polyToRF F D_clear ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_clear_ne
      have hFbiv_map_deg : ((M.bivToF Fbiv).map (polyToRF F)).natDegree = df := by
        rw [hFbiv_map, Polynomial.natDegree_C_mul hD_clear_rf_ne, hsf_deg]
      have hFbiv_deg : (M.bivToF Fbiv).natDegree = df := by
        rwa [Polynomial.natDegree_map_eq_of_injective polyToRF_injective] at hFbiv_map_deg
      have hFbiv_sep : IsCoprime ((M.bivToF Fbiv).map (polyToRF F))
          (Polynomial.derivative ((M.bivToF Fbiv).map (polyToRF F))) := by
        rw [hFbiv_map, Polynomial.derivative_C_mul]
        obtain ⟨u, v, huv⟩ := hsf_sep
        refine ⟨Polynomial.C (polyToRF F D_clear)⁻¹ * u, Polynomial.C (polyToRF F D_clear)⁻¹ * v, ?_⟩
        calc Polynomial.C (polyToRF F D_clear)⁻¹ * u * (Polynomial.C (polyToRF F D_clear) * MF.polyToF sf) +
              Polynomial.C (polyToRF F D_clear)⁻¹ * v *
                (Polynomial.C (polyToRF F D_clear) * Polynomial.derivative (MF.polyToF sf))
            = (Polynomial.C (polyToRF F D_clear)⁻¹ * Polynomial.C (polyToRF F D_clear)) *
                (u * MF.polyToF sf + v * Polynomial.derivative (MF.polyToF sf)) := by ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD_clear_rf_ne, map_one, huv, mul_one]
      set a₀ := rfFindGoodBasePtList K Fbiv df pts
      obtain ⟨ha₀_v, hfa_deg, hfa_nz, hfa_cop⟩ :=
        rfFindGoodBasePtList_spec M hFbiv_v hdf2 hFbiv_deg hFbiv_sep hpts_v hpts_nd hpts_len
      set fa := rfEvalBase K Fbiv a₀
      obtain ⟨hfa_v, hfa_eq⟩ := rfEvalBase_spec M hFbiv_v ha₀_v
      set sd := splitK fa
      obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split, hroots_nd,
        hgal_v, hgal_split, hgal_nd, hgal_len⟩ := hsplit fa hfa_v hfa_nz hfa_cop
      set m := sd.minpoly
      haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
      let L := extField K m
      let ML := M.extFieldModel m hm_v
      let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
      have hι_inj : Function.Injective ι := ι.injective
      set D := Fbiv.getLastD (polyOne K)
      have hD_mem : D ∈ Fbiv := by
        rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne]
        exact List.getLast_mem hFbiv_ne
      have hD_v : M.PolyValid D := hFbiv_v D hD_mem
      have hD_eq_lc : M.polyToF D = (M.bivToF Fbiv).leadingCoeff := by
        have hget : ∀ (l : Poly (Poly α)) (j : ℕ),
            (M.bivToF l).coeff j = match l[j]? with | some c => M.polyToF c | none => 0 := by
          intro l; induction l with
          | nil => intro j; simp [CompFieldModel.bivToF]
          | cons a rest ih =>
              intro j; cases j with
              | zero => simp [CompFieldModel.bivToF_cons]
              | succ j => simp [CompFieldModel.bivToF_cons, ih j]
        rw [Polynomial.leadingCoeff, hFbiv_deg, hget Fbiv df,
          List.getElem?_eq_getElem (by omega : df < Fbiv.length)]
        have hlast : Fbiv[df]'(by omega) = D := by
          have hidx : Fbiv.length - 1 = df := by omega
          rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne,
            List.getLast_eq_getElem]
          simp only [hidx]
        rw [hlast]
      have hlc_c : (M.bivToF Fbiv).coeff df = M.polyToF D := by
        rw [← hFbiv_deg, ← Polynomial.leadingCoeff, ← hD_eq_lc]
      have hD_a₀_ne : (M.polyToF D).eval (M.toF a₀) ≠ 0 := by
        have h1 : (M.polyToF fa).coeff df = (M.polyToF D).eval (M.toF a₀) := by
          rw [hfa_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom, hlc_c]
        rw [← h1, ← hfa_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hfa_nz
      set FmonK : Poly (Poly α) :=
        (Fbiv.zipIdx).map fun (c, j) =>
          if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
      obtain ⟨hFmonK_v, _, _, hFmonK_coeff⟩ :=
        buildFmonK_rf_spec M hFbiv_v (by omega) hFbiv_len rfl
      set FmonL : Poly (Poly (Poly α)) := FmonK.map fun cX => cX.map (polyC K)
      obtain ⟨_, hFmonL_eq⟩ := liftBivToExt_spec M hm_v hm_mon FmonK hFmonK_v
      have hm_deg_pos : 0 < (M.polyToF m).natDegree := by
        by_contra h0
        have h0' : (M.polyToF m).natDegree = 0 := by omega
        exact hm_irred.not_isUnit
          (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
      have ha₀L_v : ML.valid (polyC K a₀) :=
        ⟨M.polyValid_C ha₀_v,
          Or.inr (by rw [M.polyToF_C ha₀_v, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
      have ha₀L_eq : ML.toF (polyC K a₀) = ι (M.toF a₀) := by
        change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K a₀)) = AdjoinRoot.of _ _
        rw [M.polyToF_C ha₀_v, AdjoinRoot.mk_C]
      set D_a₀ := polyEval K D a₀
      have hDa₀_spec := M.polyToF_eval hD_v ha₀_v
      have hDa₀_L_v : ML.valid (polyC K D_a₀) :=
        ⟨M.polyValid_C hDa₀_spec.2,
          Or.inr (by rw [M.polyToF_C hDa₀_spec.2, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
      have hDa₀_L_eq : ML.toF (polyC K D_a₀) = ι ((M.polyToF D).eval (M.toF a₀)) := by
        change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K D_a₀)) = AdjoinRoot.of _ _
        rw [M.polyToF_C hDa₀_spec.2, hDa₀_spec.1, AdjoinRoot.mk_C]
      have hDa₀_L_ne : ML.toF (polyC K D_a₀) ≠ 0 := by
        rw [hDa₀_L_eq]; exact mt (fun h => hι_inj (by rwa [map_zero])) hD_a₀_ne
      set rootsW : List (Poly α) := sd.roots.map fun r => L.mul (polyC K D_a₀) r
      have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := by
        intro r hr; obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact ML.valid_mul hDa₀_L_v (hroots_v r0 hr0)
      have hrootsW_nd : (rootsW.map ML.toF).Nodup := by
        have hmapW : rootsW.map ML.toF =
            (sd.roots.map ML.toF).map (fun x => ML.toF (polyC K D_a₀) * x) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun r hr => ML.toF_mul hDa₀_L_v (hroots_v r hr)
        rw [hmapW]
        exact hroots_nd.map (mul_right_injective₀ hDa₀_L_ne)
      have hFmonL_eval : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀))) =
          (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
        have hfa_lc : (M.polyToF fa).leadingCoeff = (M.polyToF D).eval (M.toF a₀) := by
          rw [Polynomial.leadingCoeff, hfa_deg, hfa_eq, Polynomial.coeff_map,
            Polynomial.coe_evalRingHom, hlc_c]
        have hroots_len : sd.roots.length = df := by
          have h1 : ((M.polyToF fa).map ι).natDegree = df := by
            rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hfa_deg]
          rw [hroots_split, Polynomial.natDegree_C_mul (by rw [hfa_lc, ← hDa₀_L_eq]; exact hDa₀_L_ne)] at h1
          have hdeg_p : (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod.natDegree =
              sd.roots.length := by
            have hmeq : (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)) =
                (sd.roots.map ML.toF).map (fun x => Polynomial.X - Polynomial.C x) := by
              rw [List.map_map]; rfl
            rw [hmeq, natDegree_prod_X_sub_C, List.length_map]
          exact hdeg_p.symm.trans h1
        set dL := ML.toF (polyC K D_a₀)
        have hsc_lhs : scaleZEquiv hDa₀_L_ne ((ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀)))) =
            Polynomial.C (dL ^ (df - 1)) * ((M.polyToF fa).map ι) := by
          ext j
          rw [scaleZEquiv_coeff, Polynomial.coeff_map, hFmonL_eq, Polynomial.coeff_map,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, ha₀L_eq,
            Polynomial.eval_map_apply, hFmonK_coeff j, Polynomial.coeff_C_mul, Polynomial.coeff_map,
            hfa_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
          by_cases hjdf : j = df
          · subst hjdf
            simp only [↓reduceIte, Polynomial.eval_one, map_one, one_mul]
            have hlc_F : ((M.bivToF Fbiv).coeff df).eval (M.toF a₀) = (M.polyToF D).eval (M.toF a₀) := by
              rw [← hFbiv_deg, ← Polynomial.leadingCoeff, ← hD_eq_lc]
            rw [hlc_F, ← hDa₀_L_eq]
            change dL ^ df = dL ^ (df - 1) * dL
            have : df = (df - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          · by_cases hjlt : j < df
            · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow,
                map_mul, map_pow]
              have hd_eq : ι (Polynomial.eval (M.toF a₀) (M.polyToF D)) = dL := hDa₀_L_eq.symm
              rw [show Polynomial.eval (M.toF a₀) (M.polyToF (Fbiv.getLastD (polyOne K))) =
                  Polynomial.eval (M.toF a₀) (M.polyToF D) from rfl, hd_eq]
              have hexp : (df - 1 - j) + j = df - 1 := by omega
              rw [mul_assoc, ← pow_add, hexp, mul_comm]
            · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.eval_zero, map_zero, zero_mul]
              have hjgt : (M.bivToF Fbiv).natDegree < j := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, Polynomial.eval_zero, map_zero, mul_zero]
        have hsc_rhs : scaleZEquiv hDa₀_L_ne (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod =
            Polynomial.C (dL ^ df) * (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
          have hprod : ∀ l : List (Poly α), (∀ r ∈ l, ML.valid r) →
              scaleZEquiv hDa₀_L_ne ((l.map fun r => L.mul (polyC K D_a₀) r).map fun r =>
                Polynomial.X - Polynomial.C (ML.toF r)).prod =
              Polynomial.C (dL ^ l.length) * (l.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
            intro l; induction l with
            | nil => intro _; simp
            | cons r rs ihr =>
                intro hl
                have hr := hl r (by simp)
                have hrs := ihr (fun x hx => hl x (by simp [hx]))
                simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, hrs]
                have h1 : scaleZEquiv hDa₀_L_ne (Polynomial.X - Polynomial.C (ML.toF (L.mul (polyC K D_a₀) r))) =
                    Polynomial.C dL * (Polynomial.X - Polynomial.C (ML.toF r)) := by
                  rw [ML.toF_mul hDa₀_L_v hr, map_sub]
                  change Polynomial.X.comp _ - (Polynomial.C (dL * ML.toF r)).comp _ = _
                  rw [Polynomial.X_comp, Polynomial.C_comp, map_mul]; ring
                rw [h1, pow_succ, map_mul]; ring
          have := hprod sd.roots hroots_v
          rwa [hroots_len] at this
        have hsc_eq : scaleZEquiv hDa₀_L_ne ((ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀)))) =
            scaleZEquiv hDa₀_L_ne (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
          rw [hsc_lhs, hsc_rhs, hroots_split, hfa_lc, ← hDa₀_L_eq]
          change Polynomial.C (dL ^ (df - 1)) * (Polynomial.C dL * _) = _
          rw [← mul_assoc, ← map_mul]
          have : dL ^ (df - 1) * dL = dL ^ df := by
            have h : df = (df - 1) + 1 := by omega
            conv_rhs => rw [h, pow_succ]
          rw [this]
        exact (scaleZEquiv hDa₀_L_ne).injective hsc_eq
      have hmain := rfGeomOrbitScale_spec M hsf_v hsf_mon hdf2 hsf_deg hsf_len hm_v hm_mon
        hgal_v hgal_split hgal_nd hgal_len ha₀L_v hrootsW_v hrootsW_nd hFmonL_eval
      dsimp only [MF] at hmain ⊢
      rw [← hsf_eq]
      unfold factorPolyRatFuncWithPts
      dsimp only
      split_ifs with h0' h1'
      · exact absurd (beq_iff_eq.mp h0') hdf0
      · exact absurd (beq_iff_eq.mp h1') hdf1
      · exact hmain

/-! ## Section 4: `findExtDegFuel_spec` and `factorPolyRatFuncOverFin_spec` -/

private lemma findExtDegFuel_spec (q target : ℕ) (hq : 2 ≤ q) :
    ∀ fuel e cur, 1 ≤ e → cur = q ^ e → target ≤ q ^ (e + fuel) →
      let e' := findExtDegFuel q target fuel e cur
      1 ≤ e' ∧ target ≤ q ^ e' := by
  intro fuel
  induction fuel with
  | zero =>
      intro e cur he hcur hle
      simpa [findExtDegFuel, hcur] using ⟨he, hle⟩
  | succ fuel ih =>
      intro e cur he hcur hle
      unfold findExtDegFuel
      dsimp only
      split_ifs with hc
      · exact ⟨he, hcur ▸ hc⟩
      · have hmax : max q 2 = q := max_eq_left hq
        apply ih (e + 1) (cur * max q 2) (by omega)
        · rw [hcur, hmax, pow_succ]
        · rwa [show e + 1 + fuel = e + (fuel + 1) by omega]

private lemma allPolysOver_finFieldElems {α : Type} {K : CompField α} {F : Type*} [Field F]
    [Fintype F] {M : CompFieldModel K F} {elems : List α} (he : FinFieldElems M elems)
    {m : Poly α} (hm_v : M.PolyValid m) [hm_fact : Fact (Irreducible (M.polyToF m))]
    (hm_deg_pos : 1 ≤ (M.polyToF m).natDegree) :
    letI : Module.Finite F (AdjoinRoot (M.polyToF m)) :=
      PowerBasis.finite (AdjoinRoot.powerBasis hm_fact.out.ne_zero)
    letI : Fintype (AdjoinRoot (M.polyToF m)) :=
      Module.fintypeOfFintype (AdjoinRoot.powerBasis hm_fact.out.ne_zero).basis
    FinFieldElems (M.extFieldModel m hm_v) (allPolysOver K elems (M.polyToF m).natDegree) := by
  letI : Module.Finite F (AdjoinRoot (M.polyToF m)) :=
    PowerBasis.finite (AdjoinRoot.powerBasis hm_fact.out.ne_zero)
  letI : Fintype (AdjoinRoot (M.polyToF m)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hm_fact.out.ne_zero).basis
  set D := (M.polyToF m).natDegree
  let ML := M.extFieldModel m hm_v
  obtain ⟨hall_v, hall_surj, hall_nd⟩ := allPolysOver_spec he D
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have ⟨hv, _, hdeg⟩ := hall_v r hr
    exact ⟨hv, hdeg⟩
  · intro x
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    set R := P % M.polyToF m
    have hR_deg : R = 0 ∨ R.natDegree < D := by
      by_cases h0 : R = 0
      · exact Or.inl h0
      · right; exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_mod_lt P hm_fact.out.ne_zero)
    obtain ⟨r, hr_mem, hr_eq⟩ := hall_surj R hR_deg
    refine ⟨r, hr_mem, ?_⟩
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF r) = AdjoinRoot.mk (M.polyToF m) P
    rw [hr_eq]
    have h := congr_arg (AdjoinRoot.mk (M.polyToF m)) (EuclideanDomain.div_add_mod P (M.polyToF m))
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h
    exact h
  · set L_all := allPolysOver K elems D
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi_lt : i.val < L_all.length := by simpa using i.isLt
    have hj_lt : j.val < L_all.length := by simpa using j.isLt
    have hi_deg := (hall_v _ (List.getElem_mem hi_lt)).2.2
    have hj_deg := (hall_v _ (List.getElem_mem hj_lt)).2.2
    have hij' : ML.toF (L_all[i.val]'hi_lt) = ML.toF (L_all[j.val]'hj_lt) := by
      simpa only [List.get_eq_getElem, List.getElem_map] using hij
    have heq_p : M.polyToF (L_all[i.val]'hi_lt) = M.polyToF (L_all[j.val]'hj_lt) := by
      have hsub0 : AdjoinRoot.mk (M.polyToF m)
          (M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt)) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hij'
      have hdvd : M.polyToF m ∣
          M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt) :=
        AdjoinRoot.mk_eq_zero.mp hsub0
      by_contra hne
      have hsub_ne := sub_ne_zero.mpr hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      have hlt : (M.polyToF (L_all[i.val]'hi_lt) - M.polyToF (L_all[j.val]'hj_lt)).natDegree < D := by
        refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rcases hi_deg with h0 | h
          · rw [h0, Polynomial.natDegree_zero]; omega
          · exact h
        · rcases hj_deg with h0 | h
          · rw [h0, Polynomial.natDegree_zero]; omega
          · exact h
      omega
    have hinj := List.nodup_iff_injective_get.mp hall_nd
    have hidx : (L_all.map M.polyToF).get ⟨i.val, by simp [hi_lt]⟩ =
        (L_all.map M.polyToF).get ⟨j.val, by simp [hj_lt]⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]; exact heq_p
    exact Fin.ext (Fin.mk.inj (hinj hidx))

private lemma scaleZEquiv_sep_and_splits {L : Type*} [Field L]
    {dL : L} (hdL_ne : dL ≠ 0) {p q : Polynomial L} {c : L} (hc_ne : c ≠ 0)
    (hsc : scaleZEquiv hdL_ne p = Polynomial.C c * q)
    (hq_sep : q.Separable) (hq_splits : q.Splits) :
    p.Separable ∧ p.Splits := by
  constructor
  · have h1 : (scaleZEquiv hdL_ne p).Separable := by
      rw [hsc]
      change IsCoprime _ _
      rw [Polynomial.derivative_C_mul]
      obtain ⟨u, v, huv⟩ := hq_sep
      refine ⟨Polynomial.C c⁻¹ * u, Polynomial.C c⁻¹ * v, ?_⟩
      calc Polynomial.C c⁻¹ * u * (Polynomial.C c * q) +
            Polynomial.C c⁻¹ * v * (Polynomial.C c * Polynomial.derivative q)
          = (Polynomial.C c⁻¹ * Polynomial.C c) * (u * q + v * Polynomial.derivative q) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]; exact huv
    obtain ⟨u, v, huv⟩ := h1
    have hderiv : Polynomial.derivative (scaleZEquiv hdL_ne p) =
        Polynomial.C dL * scaleZEquiv hdL_ne (Polynomial.derivative p) := by
      change Polynomial.derivative (p.comp (Polynomial.C dL * Polynomial.X)) =
        Polynomial.C dL * (Polynomial.derivative p).comp (Polynomial.C dL * Polynomial.X)
      rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
    rw [hderiv] at huv
    have hinv := congr_arg (scaleZEquiv hdL_ne).symm huv
    simp only [map_add, map_mul, map_one, RingEquiv.symm_apply_apply] at hinv
    refine ⟨(scaleZEquiv hdL_ne).symm u,
      (scaleZEquiv hdL_ne).symm v * (scaleZEquiv hdL_ne).symm (Polynomial.C dL), ?_⟩
    linear_combination hinv
  · have hsc_splits : (scaleZEquiv hdL_ne p).Splits := by
      rw [hsc]; exact (Polynomial.Splits.C c).mul hq_splits
    have hcomp : p = (scaleZEquiv hdL_ne p).comp (Polynomial.C dL⁻¹ * Polynomial.X) :=
      ((scaleZEquiv hdL_ne).symm_apply_apply p).symm
    rw [hcomp]
    have hprod_sc := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      hsc_splits.natDegree_eq_card_roots.symm
    rw [← hprod_sc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.multiset_prod_comp]
    refine (Polynomial.Splits.C _).mul (Polynomial.Splits.multisetProd fun s hs => ?_)
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hs
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ht
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hlin : (Polynomial.C dL⁻¹ * Polynomial.X - Polynomial.C r : Polynomial L) =
        Polynomial.C dL⁻¹ * (Polynomial.X - Polynomial.C (dL * r)) := by
      rw [mul_sub, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hdL_ne, one_mul]
    rw [hlin]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

set_option maxHeartbeats 400000 in
/-- Specification of `factorPolyRatFuncOverFin` over any finite constant field `(K, elems)`. -/
theorem factorPolyRatFuncOverFin_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    [Fintype F] {M : CompFieldModel K F} {elems : List α} (he : FinFieldElems M elems)
    {f : Poly (RatFuncPoly α)} (hf : (ratFuncModel M).PolyValid f)
    (hf_nz : (ratFuncModel M).polyToF f ≠ 0) (hf_sep : ((ratFuncModel M).polyToF f).Separable) :
    let MF := ratFuncModel M
    let res := factorPolyRatFuncOverFin K elems f
    (∀ g ∈ res, MF.PolyValid g ∧ (MF.polyToF g).Monic ∧ Irreducible (MF.polyToF g)) ∧
    (res.map MF.polyToF).prod = Polynomial.C (MF.polyToF f).leadingCoeff⁻¹ * MF.polyToF f := by
  classical
  let RF := ratFuncField K
  let MF := ratFuncModel M
  set sf := polySepPartCharP RF f
  obtain ⟨hsf_v, hsf_eq, _, hsf_mon, _⟩ := polySepPartCharP_spec MF hf hf_nz hf_sep
  have hsf_sep : (MF.polyToF sf).Separable := by
    rw [hsf_eq]
    have hlc_ne : (MF.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
    change IsCoprime _ _
    rw [Polynomial.derivative_C_mul]
    obtain ⟨u, v, huv⟩ := hf_sep
    refine ⟨Polynomial.C (MF.polyToF f).leadingCoeff * u,
      Polynomial.C (MF.polyToF f).leadingCoeff * v, ?_⟩
    calc Polynomial.C _ * u * (Polynomial.C _ * MF.polyToF f) +
          Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (MF.polyToF f))
        = (Polynomial.C (MF.polyToF f).leadingCoeff * Polynomial.C (MF.polyToF f).leadingCoeff⁻¹) *
            (u * MF.polyToF f + v * Polynomial.derivative (MF.polyToF f)) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
  set df := polyDeg RF sf
  have hsf_deg : (MF.polyToF sf).natDegree = df := MF.polyToF_natDegree hsf_v
  by_cases hdf0 : df = 0
  · have hsf_eq1 : MF.polyToF sf = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hsf_mon (hsf_deg.trans hdf0)
    have hres : factorPolyRatFuncOverFin K elems f = [] := by
      unfold factorPolyRatFuncOverFin; simp [RF, sf, df, hdf0]
    dsimp only [MF]; rw [hres, ← hsf_eq, hsf_eq1]
    exact ⟨by intro g hg; simp at hg, by simp⟩
  · by_cases hdf1 : df = 1
    · have hsf_irred : Irreducible (MF.polyToF sf) :=
        Polynomial.irreducible_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hsf_mon.ne_zero, hsf_deg, hdf1]; rfl)
      have hres : factorPolyRatFuncOverFin K elems f = [sf] := by
        unfold factorPolyRatFuncOverFin
        have h0 : (df == 0) = false := beq_false_of_ne hdf0
        have h1 : (df == 1) = true := beq_iff_eq.mpr hdf1
        simp [RF, sf, df, h0, h1]
      dsimp only; rw [hres, ← hsf_eq]
      refine ⟨fun g hg => ?_, by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl⟩
      simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hsf_v, hsf_mon, hsf_irred⟩
    · have hdf2 : 2 ≤ df := by omega
      have hsf_len : sf.length = df + 1 := by
        have h1 := polySepPartCharP_length MF hf hf_nz hf_sep
        have h2 : (MF.polyToF f).natDegree = df := by
          rw [← hsf_deg, hsf_eq,
            Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_nz))]
        exact h1.trans (by rw [h2])
      set Fbiv := rfClearDenom K sf
      obtain ⟨hFbiv_v, hFbiv_len_eq, D_clear, hD_clear_ne, hFbiv_map⟩ := rfClearDenom_spec M hsf_v
      have hFbiv_len : Fbiv.length = df + 1 := by rw [hFbiv_len_eq, hsf_len]
      have hFbiv_ne : Fbiv ≠ [] := by intro h; rw [h] at hFbiv_len; simp at hFbiv_len
      have hD_clear_rf_ne : polyToRF F D_clear ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_clear_ne
      have hFbiv_map_deg : ((M.bivToF Fbiv).map (polyToRF F)).natDegree = df := by
        rw [hFbiv_map, Polynomial.natDegree_C_mul hD_clear_rf_ne, hsf_deg]
      have hFbiv_deg : (M.bivToF Fbiv).natDegree = df := by
        rwa [Polynomial.natDegree_map_eq_of_injective polyToRF_injective] at hFbiv_map_deg
      set maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
      set target := 2 * df * (maxDegX + 1) + 4
      set q := elems.length
      have hq_card : q = Fintype.card F := he.length_eq
      have hq_ge2 : 2 ≤ q := by rw [hq_card]; exact Fintype.one_lt_card
      have hq_pow_target : target ≤ q ^ (1 + (target + 1)) := by
        have h1 : 1 + (target + 1) < 2 ^ (1 + (target + 1)) := Nat.lt_two_pow_self
        have h2 : 2 ^ (1 + (target + 1)) ≤ q ^ (1 + (target + 1)) := Nat.pow_le_pow_left hq_ge2 _
        exact le_trans (by omega : target ≤ 1 + (target + 1)) (le_trans (le_of_lt h1) h2)
      set e := findExtDegFuel q target (target + 1) 1 q
      obtain ⟨he_pos, hqe_ge⟩ := findExtDegFuel_spec q target hq_ge2 (target + 1) 1 q le_rfl (pow_one q).symm hq_pow_target
      set mExt := findIrredOver K elems e
      obtain ⟨hmExt_v, hmExt_mon, hmExt_irred, hmExt_deg⟩ := findIrredOver_spec he he_pos
      haveI : Fact (Irreducible (M.polyToF mExt)) := ⟨hmExt_irred⟩
      let KExtF := AdjoinRoot (M.polyToF mExt)
      letI : Module.Finite F KExtF := PowerBasis.finite (AdjoinRoot.powerBasis hmExt_irred.ne_zero)
      letI : Fintype KExtF := Module.fintypeOfFintype (AdjoinRoot.powerBasis hmExt_irred.ne_zero).basis
      let KExt := extField K mExt
      let MExt := M.extFieldModel mExt hmExt_v
      set elemsExt := allPolysOver K elems e
      have heExt : FinFieldElems MExt elemsExt := by
        have h := allPolysOver_finFieldElems he hmExt_v (by omega)
        rwa [hmExt_deg] at h
      have hKExt_card : Fintype.card KExtF = q ^ e := by
        have h1 : Fintype.card KExtF = Fintype.card F ^ Module.finrank F KExtF :=
          Module.card_eq_pow_finrank (K := F) (V := KExtF)
        have h2 : Module.finrank F KExtF = e := by
          have hb := (AdjoinRoot.powerBasis hmExt_irred.ne_zero).finrank
          rw [AdjoinRoot.powerBasis_dim, hmExt_deg] at hb
          exact hb
        rw [h1, h2, hq_card]
      have helemsExt_len : elemsExt.length = q ^ e := heExt.length_eq.trans hKExt_card
      -- Lift `Fbiv` to `KExt`:
      set FbivExt : Poly (Poly (Poly α)) := Fbiv.map fun cX => cX.map (polyC K)
      obtain ⟨hFbivExt_v, hFbivExt_eq⟩ := liftBivToExt_spec M hmExt_v hmExt_mon Fbiv hFbiv_v
      let ιExt : F →+* KExtF := AdjoinRoot.of (M.polyToF mExt)
      have hFbivExt_deg : (MExt.bivToF FbivExt).natDegree = df := by
        rw [hFbivExt_eq, Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective ιExt ιExt.injective),
          hFbiv_deg]
      have hFbivExt_sep : IsCoprime ((MExt.bivToF FbivExt).map (polyToRF KExtF))
          (Polynomial.derivative ((MExt.bivToF FbivExt).map (polyToRF KExtF))) := by
        have hinj_map : Function.Injective ((polyToRF KExtF).comp (Polynomial.mapRingHom ιExt)) :=
          polyToRF_injective.comp (Polynomial.map_injective ιExt ιExt.injective)
        let ιRF : RatFunc F →+* RatFunc KExtF := IsFractionRing.lift hinj_map
        have hcomm : (polyToRF KExtF).comp (Polynomial.mapRingHom ιExt) = ιRF.comp (polyToRF F) := by
          apply Polynomial.ringHom_ext'
          · ext c; exact (IsFractionRing.lift_algebraMap hinj_map (Polynomial.C c)).symm
          · exact (IsFractionRing.lift_algebraMap hinj_map Polynomial.X).symm
        have hmap_eq : (MExt.bivToF FbivExt).map (polyToRF KExtF) =
            ((M.bivToF Fbiv).map (polyToRF F)).map ιRF := by
          rw [hFbivExt_eq, Polynomial.map_map, Polynomial.map_map, hcomm]
        rw [hmap_eq, Polynomial.derivative_map]
        have hFbiv_sep : IsCoprime ((M.bivToF Fbiv).map (polyToRF F))
            (Polynomial.derivative ((M.bivToF Fbiv).map (polyToRF F))) := by
          rw [hFbiv_map, Polynomial.derivative_C_mul]
          obtain ⟨u, v, huv⟩ := hsf_sep
          refine ⟨Polynomial.C (polyToRF F D_clear)⁻¹ * u, Polynomial.C (polyToRF F D_clear)⁻¹ * v, ?_⟩
          calc Polynomial.C (polyToRF F D_clear)⁻¹ * u * (Polynomial.C (polyToRF F D_clear) * MF.polyToF sf) +
                Polynomial.C (polyToRF F D_clear)⁻¹ * v *
                  (Polynomial.C (polyToRF F D_clear) * Polynomial.derivative (MF.polyToF sf))
              = (Polynomial.C (polyToRF F D_clear)⁻¹ * Polynomial.C (polyToRF F D_clear)) *
                  (u * MF.polyToF sf + v * Polynomial.derivative (MF.polyToF sf)) := by ring
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD_clear_rf_ne, map_one, huv, mul_one]
        exact hFbiv_sep.map (Polynomial.mapRingHom ιRF)
      have hmaxDegX_ext : FbivExt.foldl (fun acc c => max acc (polyDeg KExt c)) 0 ≤ maxDegX := by
        have hgen : ∀ (l : Poly (Poly α)) (init : ℕ), M.BivValid l →
            (l.map fun cX => cX.map (polyC K)).foldl (fun acc c => max acc (polyDeg KExt c)) init =
            l.foldl (fun acc c => max acc (polyDeg K c)) init := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons c cs ih =>
              intro init hl
              have hc := hl c (by simp)
              have hc_ext_v : MExt.PolyValid (c.map (polyC K)) := fun x hx => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                exact ⟨M.polyValid_C (hc a ha),
                  Or.inr (by rw [M.polyToF_C (hc a ha), Polynomial.natDegree_C, hmExt_deg]; omega)⟩
              have hc_deg : polyDeg KExt (c.map (polyC K)) = polyDeg K c := by
                rw [← MExt.polyToF_natDegree hc_ext_v, ← M.polyToF_natDegree hc]
                have hmap : MExt.polyToF (c.map (polyC K)) = (M.polyToF c).map ιExt := by
                  clear ih hl hc_ext_v
                  induction c with
                  | nil => simp [CompFieldModel.polyToF]
                  | cons a as iha =>
                      simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                        Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                        iha (fun x hx => hc x (by simp [hx]))]
                      have : MExt.toF (polyC K a) = ιExt (M.toF a) := by
                        change AdjoinRoot.mk _ (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
                        rw [M.polyToF_C (hc a (by simp)), AdjoinRoot.mk_C]
                      rw [this]
                rw [hmap, Polynomial.natDegree_map_eq_of_injective ιExt.injective]
              simp only [List.map_cons, List.foldl_cons, hc_deg]
              exact ih _ (fun x hx => hl x (by simp [hx]))
        rw [hgen Fbiv 0 hFbiv_v]
      have hpts_len_ext : 2 * df * (FbivExt.foldl (fun acc c => max acc (polyDeg KExt c)) 0) < elemsExt.length := by
        rw [helemsExt_len]
        have h1 : 2 * df * (FbivExt.foldl (fun acc c => max acc (polyDeg KExt c)) 0) ≤ 2 * df * maxDegX :=
          Nat.mul_le_mul_left _ hmaxDegX_ext
        have h2 : 2 * df * maxDegX < target := by dsimp only [target]; nlinarith
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hqe_ge)
      set a₀Ext := rfFindGoodBasePtList KExt FbivExt df elemsExt
      obtain ⟨ha₀Ext_v, hfaExt_deg, hfaExt_nz, hfaExt_cop⟩ :=
        rfFindGoodBasePtList_spec MExt hFbivExt_v hdf2 hFbivExt_deg hFbivExt_sep
          heExt.valid heExt.nodup hpts_len_ext
      set faExt := rfEvalBase KExt FbivExt a₀Ext
      obtain ⟨hfaExt_v, hfaExt_eq⟩ := rfEvalBase_spec MExt hFbivExt_v ha₀Ext_v
      set facsExt := factorPolyFin KExt elemsExt faExt
      obtain ⟨hfacsExt_ok, _, hfacsExt_iff⟩ := factorPolyFin_spec heExt faExt hfaExt_v
      set dSplit := facsExt.foldl (fun acc g => natLcm acc (polyDeg KExt g)) 1
      have hdSplit_pos_dvd : 1 ≤ dSplit ∧ ∀ g ∈ facsExt, (MExt.polyToF g).natDegree ∣ dSplit := by
        have hfold : ∀ (l : List (Poly (Poly α))) (init : ℕ), 1 ≤ init →
            (∀ g ∈ l, MExt.PolyValid g ∧ 1 ≤ (MExt.polyToF g).natDegree) →
            let res := l.foldl (fun acc g => natLcm acc (polyDeg KExt g)) init
            1 ≤ res ∧ init ∣ res ∧ ∀ g ∈ l, (MExt.polyToF g).natDegree ∣ res := by
          intro l; induction l with
          | nil => intro init hi _; exact ⟨hi, dvd_refl _, by intro g hg; simp at hg⟩
          | cons g gs ih =>
              intro init hi hok
              have ⟨hg_v, hg_pos⟩ := hok g (by simp)
              have hdg : polyDeg KExt g = (MExt.polyToF g).natDegree := (MExt.polyToF_natDegree hg_v).symm
              have hlcm_eq : natLcm init (polyDeg KExt g) = Nat.lcm init (MExt.polyToF g).natDegree := by
                unfold natLcm
                have h0 : (init == 0 || polyDeg KExt g == 0) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by omega⟩
                rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, hdg, Nat.lcm]
              have hlcm_pos : 1 ≤ natLcm init (polyDeg KExt g) := by
                rw [hlcm_eq]; exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
              obtain ⟨hpos, hdvd_init, hdvd_gs⟩ :=
                ih (natLcm init (polyDeg KExt g)) hlcm_pos (fun x hx => hok x (by simp [hx]))
              refine ⟨hpos, dvd_trans (by rw [hlcm_eq]; exact Nat.dvd_lcm_left _ _) hdvd_init, ?_⟩
              intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact dvd_trans (by rw [hlcm_eq]; exact Nat.dvd_lcm_right _ _) hdvd_init
              · exact hdvd_gs x hx'
        have hok : ∀ g ∈ facsExt, MExt.PolyValid g ∧ 1 ≤ (MExt.polyToF g).natDegree := by
          intro g hg; obtain ⟨gv, gmon, girred⟩ := hfacsExt_ok g hg
          refine ⟨gv, ?_⟩; by_contra hlt
          have hd0 : (MExt.polyToF g).natDegree = 0 := by omega
          exact girred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero gmon hd0]; exact isUnit_one)
        have h := hfold facsExt 1 le_rfl hok
        exact ⟨h.1, h.2.2⟩
      obtain ⟨hdSplit_pos, hdSplit_dvd⟩ := hdSplit_pos_dvd
      set D_tot := e * dSplit
      have hD_tot_pos : 1 ≤ D_tot := Nat.mul_pos he_pos hdSplit_pos
      set mL := findIrredOver K elems D_tot
      obtain ⟨hmL_v, hmL_mon, hmL_irred, hmL_deg⟩ := findIrredOver_spec he hD_tot_pos
      haveI : Fact (Irreducible (M.polyToF mL)) := ⟨hmL_irred⟩
      let LF := AdjoinRoot (M.polyToF mL)
      letI : Module.Finite F LF := PowerBasis.finite (AdjoinRoot.powerBasis hmL_irred.ne_zero)
      letI : Fintype LF := Module.fintypeOfFintype (AdjoinRoot.powerBasis hmL_irred.ne_zero).basis
      let L := extField K mL
      let ML := M.extFieldModel mL hmL_v
      let ιL : F →+* LF := AdjoinRoot.of (M.polyToF mL)
      set allL := allPolysOver K elems D_tot
      have heL : FinFieldElems ML allL := by
        have h := allPolysOver_finFieldElems he hmL_v (by omega)
        rwa [hmL_deg] at h
      have hL_card : Fintype.card LF = q ^ D_tot := by
        rw [Module.card_eq_pow_finrank (K := F) (V := LF),
          (AdjoinRoot.powerBasis hmL_irred.ne_zero).finrank,
          AdjoinRoot.powerBasis_dim, hmL_deg, hq_card]
      -- Helper: `X^(q^D_tot) - X = ∏_{x : LF} (X - C x)` splits over `LF`:
      have hXqd_eq : (Polynomial.X ^ (q ^ D_tot) - Polynomial.X : Polynomial LF) =
          ∏ x : LF, (Polynomial.X - Polynomial.C x) := by
        rw [← hL_card]
        have hmon1 : (Polynomial.X ^ Fintype.card LF - Polynomial.X : Polynomial LF).Monic := by
          have hlt : (Polynomial.X : Polynomial LF).degree <
              (Polynomial.X ^ Fintype.card LF : Polynomial LF).degree := by
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]
            exact_mod_cast Fintype.one_lt_card (α := LF)
          exact (Polynomial.monic_X_pow (Fintype.card LF)).sub_of_left hlt
        have hmon2 : (∏ x : LF, (Polynomial.X - Polynomial.C x)).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
        have hdeg1 : (Polynomial.X ^ Fintype.card LF - Polynomial.X : Polynomial LF).natDegree =
            Fintype.card LF := by
          have hlt : (Polynomial.X : Polynomial LF).natDegree <
              (Polynomial.X ^ Fintype.card LF : Polynomial LF).natDegree := by
            rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
            exact Fintype.one_lt_card (α := LF)
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        have hdeg2 : (∏ x : LF, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card LF := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
          simp [Polynomial.natDegree_X_sub_C]
        have hdvd : (∏ x : LF, (Polynomial.X - Polynomial.C x)) ∣
            (Polynomial.X ^ Fintype.card LF - Polynomial.X : Polynomial LF) := by
          refine Finset.prod_dvd_of_coprime ?_ fun x _ => ?_
          · intro x _ y _ hxy
            exact (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hd =>
              hxy (by have h0 := Polynomial.dvd_iff_isRoot.mp hd; simp [Polynomial.IsRoot] at h0; exact sub_eq_zero.mp h0)
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, FiniteField.pow_card, sub_self]
        obtain ⟨w, hw⟩ := hdvd
        have hw_ne : w ≠ 0 := fun h0 => hmon1.ne_zero (by rw [hw, h0, mul_zero])
        have hw_deg : w.natDegree = 0 := by
          have h1 := congr_arg Polynomial.natDegree hw
          rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hw_ne, hdeg2] at h1; omega
        have hw_lc : w.leadingCoeff = 1 := by
          have h1 := congr_arg Polynomial.leadingCoeff hw
          rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at h1
          exact h1.symm
        rw [hw, Polynomial.eq_one_of_monic_natDegree_zero hw_lc hw_deg, mul_one]
      have hXqd_splits : (Polynomial.X ^ (q ^ D_tot) - Polynomial.X : Polynomial LF).Splits := by
        rw [hXqd_eq]; exact Polynomial.Splits.prod fun x _ => Polynomial.Splits.X_sub_C x
      have hXqd_ne : (Polynomial.X ^ (q ^ D_tot) - Polynomial.X : Polynomial LF) ≠ 0 := by
        rw [hXqd_eq]
        exact Finset.prod_ne_zero_iff.mpr fun x _ => (Polynomial.monic_X_sub_C x).ne_zero
      -- Helper: any polynomial `p` over a finite field of size `Q` whose root has `r^(Q^k) = r` divides `X^(Q^k) - X`:
      have hpow_iter : ∀ {R : Type _} [CommRing R] (x : R) (a b : ℕ), 1 ≤ b → x ^ a = x → x ^ (a ^ b) = x := by
        intro R _ x a b hb hx
        induction b with
        | zero => omega
        | succ b' ih =>
            cases b' with
            | zero => simpa using hx
            | succ b'' => rw [pow_succ, pow_mul, ih (by omega), hx]
      -- `mExt` splits in `LF`, so `u₀` is a root of `mExt` in `LF`:
      have hmExt_splits_L : ((M.polyToF mExt).map ιL).Splits := by
        have hrt_pow : (AdjoinRoot.root (M.polyToF mExt)) ^ (q ^ D_tot) = AdjoinRoot.root (M.polyToF mExt) := by
          have h1 : (AdjoinRoot.root (M.polyToF mExt)) ^ (q ^ e) = AdjoinRoot.root (M.polyToF mExt) := by
            rw [← hKExt_card]; exact FiniteField.pow_card _
          rw [show D_tot = e * dSplit from rfl, Nat.pow_mul]
          exact hpow_iter _ (q ^ e) dSplit hdSplit_pos h1
        have hdvd : M.polyToF mExt ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
          rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hrt_pow, sub_self]
        have hdvdL : (M.polyToF mExt).map ιL ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
          simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using Polynomial.map_dvd ιL hdvd
        exact Polynomial.Splits.of_dvd hXqd_splits hXqd_ne hdvdL
      set mExtL := mExt.map (polyC K)
      have hmExtL_v : ML.PolyValid mExtL := fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact ⟨M.polyValid_C (hmExt_v a ha),
          Or.inr (by rw [M.polyToF_C (hmExt_v a ha), Polynomial.natDegree_C, hmL_deg]; omega)⟩
      have hmExtL_eq : ML.polyToF mExtL = (M.polyToF mExt).map ιL := by
        have haux : ∀ l : Poly α, M.PolyValid l → ML.polyToF (l.map (polyC K)) = (M.polyToF l).map ιL := by
          intro l; induction l with
          | nil => intro _; simp [CompFieldModel.polyToF]
          | cons a as iha =>
              intro hl
              simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                iha (fun x hx => hl x (by simp [hx]))]
              have : ML.toF (polyC K a) = ιL (M.toF a) := by
                change AdjoinRoot.mk _ (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
                rw [M.polyToF_C (hl a (by simp)), AdjoinRoot.mk_C]
              rw [this]
        exact haux mExt hmExt_v
      have hex_u0 : ∃ r ∈ allL, L.isZero (polyEval L mExtL r) = true := by
        have hdeg_pos : ((M.polyToF mExt).map ιL).degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hmExt_irred.ne_zero),
            Polynomial.natDegree_map_eq_of_injective ιL.injective, hmExt_deg]
          exact_mod_cast (by omega : e ≠ 0)
        obtain ⟨x, hx⟩ := Polynomial.Splits.exists_eval_eq_zero hmExt_splits_L hdeg_pos
        obtain ⟨r, hr_mem, rfl⟩ := heL.surj x
        refine ⟨r, hr_mem, ?_⟩
        have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hmExtL_v (heL.valid r hr_mem)
        rw [ML.isZero_iff hev_v, hev_eq, hmExtL_eq]
        exact hx
      set u₀ := (allL.find? fun r => L.isZero (polyEval L mExtL r)).getD []
      have hu0_spec : ML.valid u₀ ∧ ((M.polyToF mExt).map ιL).eval (ML.toF u₀) = 0 := by
        cases hfind : allL.find? fun r => L.isZero (polyEval L mExtL r) with
        | none =>
            exfalso
            obtain ⟨r, hr_mem, hr_ok⟩ := hex_u0
            exact absurd ((List.find?_eq_none.mp hfind) r hr_mem) (by simp [hr_ok])
        | some r =>
            have hr_mem := List.mem_of_find?_eq_some hfind
            have hr_ok := List.find?_some hfind
            have hu0_eq : u₀ = r := by simp [u₀, hfind]
            rw [hu0_eq]
            have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hmExtL_v (heL.valid r hr_mem)
            have h0 := (ML.isZero_iff hev_v).mp hr_ok
            rw [hev_eq, hmExtL_eq] at h0
            exact ⟨heL.valid r hr_mem, h0⟩
      have hu0_root : (M.polyToF mExt).eval₂ ιL (ML.toF u₀) = 0 := by
        rw [← Polynomial.eval_map]; exact hu0_spec.2
      let embExt : KExtF →+* LF := AdjoinRoot.lift ιL (ML.toF u₀) hu0_root
      have hembExt_comp : embExt.comp ιExt = ιL := by
        ext c; exact AdjoinRoot.lift_of hu0_root
      -- `a₀L` models `embExt (MExt.toF a₀Ext)`:
      set a₀L := polyEval L (a₀Ext.map (polyC K)) u₀
      have ha₀Ext_L_v : ML.PolyValid (a₀Ext.map (polyC K)) := fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact ⟨M.polyValid_C (ha₀Ext_v.1 a ha),
          Or.inr (by rw [M.polyToF_C (ha₀Ext_v.1 a ha), Polynomial.natDegree_C, hmL_deg]; omega)⟩
      have ha₀L_spec := ML.polyToF_eval ha₀Ext_L_v hu0_spec.1
      have ha₀L_v : ML.valid a₀L := ha₀L_spec.2
      have ha₀L_eq : ML.toF a₀L = embExt (MExt.toF a₀Ext) := by
        have hmap : ML.polyToF (a₀Ext.map (polyC K)) = (M.polyToF a₀Ext).map ιL := by
          have haux : ∀ l : Poly α, M.PolyValid l → ML.polyToF (l.map (polyC K)) = (M.polyToF l).map ιL := by
            intro l; induction l with
            | nil => intro _; simp [CompFieldModel.polyToF]
            | cons a as iha =>
                intro hl
                simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                  Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                  iha (fun x hx => hl x (by simp [hx]))]
                have : ML.toF (polyC K a) = ιL (M.toF a) := by
                  change AdjoinRoot.mk _ (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
                  rw [M.polyToF_C (hl a (by simp)), AdjoinRoot.mk_C]
                rw [this]
          exact haux a₀Ext ha₀Ext_v.1
        rw [ha₀L_spec.1, hmap]
        change ((M.polyToF a₀Ext).map ιL).eval (ML.toF u₀) =
          embExt (AdjoinRoot.mk (M.polyToF mExt) (M.polyToF a₀Ext))
        rw [Polynomial.eval_map, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def,
          AdjoinRoot.algebraMap_eq, Polynomial.hom_eval₂, hembExt_comp, AdjoinRoot.lift_root hu0_root]
      -- `faExt.map embExt` splits completely in `LF`!
      have hfaExt_splits_L : ((MExt.polyToF faExt).map embExt).Splits := by
        have hu_splits : ∀ u : Polynomial KExtF, Irreducible u → u ∣ MExt.polyToF faExt →
            (u.map embExt).Splits := by
          intro u hu hud
          obtain ⟨g, hg_mem, hg_assoc⟩ := (hfacsExt_iff hfaExt_nz u hu).mp hud
          have ⟨_, hg_mon, hg_irred⟩ := hfacsExt_ok g hg_mem
          have hdvd_dS : (MExt.polyToF g).natDegree ∣ dSplit := hdSplit_dvd g hg_mem
          haveI : Fact (Irreducible (MExt.polyToF g)) := ⟨hg_irred⟩
          let K_g := AdjoinRoot (MExt.polyToF g)
          letI : Module.Finite KExtF K_g := PowerBasis.finite (AdjoinRoot.powerBasis hg_irred.ne_zero)
          letI : Fintype K_g := Module.fintypeOfFintype (AdjoinRoot.powerBasis hg_irred.ne_zero).basis
          have hKg_card : Fintype.card K_g = (q ^ e) ^ (MExt.polyToF g).natDegree := by
            rw [Module.card_eq_pow_finrank (K := KExtF) (V := K_g),
              (AdjoinRoot.powerBasis hg_irred.ne_zero).finrank,
              AdjoinRoot.powerBasis_dim, hKExt_card]
          have hrt_pow : (AdjoinRoot.root (MExt.polyToF g)) ^ (q ^ D_tot) =
              AdjoinRoot.root (MExt.polyToF g) := by
            obtain ⟨k, hk⟩ := hdvd_dS
            have hk_pos : 1 ≤ k := by
              by_contra hk0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; omega
            have h1 : (AdjoinRoot.root (MExt.polyToF g)) ^ ((q ^ e) ^ (MExt.polyToF g).natDegree) =
                AdjoinRoot.root (MExt.polyToF g) := by
              rw [← hKg_card]; exact FiniteField.pow_card _
            rw [show D_tot = e * dSplit from rfl, hk, ← mul_assoc, Nat.pow_mul, Nat.pow_mul]
            exact hpow_iter _ ((q ^ e) ^ (MExt.polyToF g).natDegree) k hk_pos h1
          have hg_dvd : MExt.polyToF g ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
            rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hrt_pow, sub_self]
          have hg_map_dvd : (MExt.polyToF g).map embExt ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
            simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
              Polynomial.map_dvd embExt hg_dvd
          have hg_splits : ((MExt.polyToF g).map embExt).Splits :=
            Polynomial.Splits.of_dvd hXqd_splits hXqd_ne hg_map_dvd
          obtain ⟨w, hw⟩ := hg_assoc
          have hu_map_dvd : u.map embExt ∣ (MExt.polyToF g).map embExt :=
            Polynomial.map_dvd embExt (by rw [← hw]; exact dvd_mul_right u (w : Polynomial KExtF))
          exact Polynomial.Splits.of_dvd hg_splits (Polynomial.map_ne_zero hg_irred.ne_zero) hu_map_dvd
        obtain ⟨w, hw⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hfaExt_nz
        rw [← hw, Polynomial.map_mul]
        refine Polynomial.Splits.mul ?_ ?_
        · rw [Polynomial.map_multiset_prod]
          refine Polynomial.Splits.multisetProd fun p hp => ?_
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hp
          exact hu_splits u (UniqueFactorizationMonoid.irreducible_of_normalized_factor u hu)
            (dvd_trans (Multiset.dvd_prod hu)
              (UniqueFactorizationMonoid.prod_normalizedFactors hfaExt_nz).dvd)
        · have hw_deg0 : (w : Polynomial KExtF).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
          rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg0, Polynomial.map_C]
          exact Polynomial.Splits.C _
      -- Build `FmonK`, `FmonL`, `FmonL_a0`, `rootsW`:
      set D := Fbiv.getLastD (polyOne K)
      have hD_mem : D ∈ Fbiv := by
        rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne]
        exact List.getLast_mem hFbiv_ne
      have hD_v : M.PolyValid D := hFbiv_v D hD_mem
      have hD_eq_lc : M.polyToF D = (M.bivToF Fbiv).leadingCoeff := by
        have hget : ∀ (l : Poly (Poly α)) (j : ℕ),
            (M.bivToF l).coeff j = match l[j]? with | some c => M.polyToF c | none => 0 := by
          intro l; induction l with
          | nil => intro j; simp [CompFieldModel.bivToF]
          | cons a rest ih =>
              intro j; cases j with
              | zero => simp [CompFieldModel.bivToF_cons]
              | succ j => simp [CompFieldModel.bivToF_cons, ih j]
        rw [Polynomial.leadingCoeff, hFbiv_deg, hget Fbiv df,
          List.getElem?_eq_getElem (by omega : df < Fbiv.length)]
        have hlast : Fbiv[df]'(by omega) = D := by
          have hidx : Fbiv.length - 1 = df := by omega
          rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne,
            List.getLast_eq_getElem]
          simp only [hidx]
        rw [hlast]
      set FmonK : Poly (Poly α) :=
        (Fbiv.zipIdx).map fun (c, j) =>
          if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
      obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_coeff⟩ :=
        buildFmonK_rf_spec M hFbiv_v (by omega) hFbiv_len rfl
      set FmonL : Poly (Poly (Poly α)) := FmonK.map fun cX => cX.map (polyC K)
      obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M hmL_v hmL_mon FmonK hFmonK_v
      set FmonL_a0 := rfEvalBase L FmonL a₀L
      obtain ⟨hFmonL_a0_v, hFmonL_a0_eq⟩ := rfEvalBase_spec ML hFmonL_v ha₀L_v
      -- Show `ML.polyToF FmonL_a0` is monic, separable, and splits in `LF` (via scaling of `faExt.map embExt`!):
      have hlc_c : (M.bivToF Fbiv).coeff df = M.polyToF D := by
        rw [← hFbiv_deg, ← Polynomial.leadingCoeff, ← hD_eq_lc]
      have hdL_ne : ((M.polyToF D).map ιL).eval (ML.toF a₀L) ≠ 0 := by
        have h1 : (MExt.polyToF faExt).coeff df = ((M.polyToF D).map ιExt).eval (MExt.toF a₀Ext) := by
          rw [hfaExt_eq, Polynomial.coeff_map, hFbivExt_eq, Polynomial.coeff_map,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, hlc_c]
        have hne_ext : ((M.polyToF D).map ιExt).eval (MExt.toF a₀Ext) ≠ 0 := by
          rw [← h1, ← hfaExt_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hfaExt_nz
        have h2 : ((M.polyToF D).map ιL).eval (ML.toF a₀L) =
            embExt (((M.polyToF D).map ιExt).eval (MExt.toF a₀Ext)) := by
          rw [ha₀L_eq, ← hembExt_comp, ← Polynomial.map_map, Polynomial.eval_map]
          have h3 := Polynomial.hom_eval₂ ((M.polyToF D).map ιExt) (RingHom.id _) embExt (MExt.toF a₀Ext)
          rw [RingHom.comp_id, Polynomial.eval₂_id] at h3
          exact h3.symm
        rw [h2]
        exact mt (fun h => embExt.injective (h.trans (map_zero _).symm)) hne_ext
      set dL := ((M.polyToF D).map ιL).eval (ML.toF a₀L)
      have hsc_FmonL_a0 : scaleZEquiv hdL_ne (ML.polyToF FmonL_a0) =
          Polynomial.C (dL ^ (df - 1)) * ((MExt.polyToF faExt).map embExt) := by
        ext j
        rw [scaleZEquiv_coeff, hFmonL_a0_eq, Polynomial.coeff_map, hFmonL_eq, Polynomial.coeff_map,
          Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, hFmonK_coeff j,
          Polynomial.coeff_C_mul, Polynomial.coeff_map, hfaExt_eq, Polynomial.coeff_map,
          hFbivExt_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
        have hev_eq : ∀ p : Polynomial F,
            (p.map ιL).eval (ML.toF a₀L) = embExt ((p.map ιExt).eval (MExt.toF a₀Ext)) := by
          intro p
          rw [ha₀L_eq, ← hembExt_comp, ← Polynomial.map_map, Polynomial.eval_map]
          have h3 := Polynomial.hom_eval₂ (p.map ιExt) (RingHom.id _) embExt (MExt.toF a₀Ext)
          rw [RingHom.comp_id, Polynomial.eval₂_id] at h3
          exact h3.symm
        by_cases hjdf : j = df
        · subst hjdf
          simp only [↓reduceIte, Polynomial.map_one, Polynomial.eval_one, one_mul]
          have hlc_F : (M.bivToF Fbiv).coeff df = M.polyToF D := by
            rw [← hFbiv_deg, ← Polynomial.leadingCoeff, ← hD_eq_lc]
          rw [hlc_F, ← hev_eq (M.polyToF D)]
          change dL ^ df = dL ^ (df - 1) * dL
          have : df = (df - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        · by_cases hjlt : j < df
          · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.eval_mul, Polynomial.eval_pow]
            rw [← hev_eq ((M.bivToF Fbiv).coeff j)]
            change _ * dL ^ (df - 1 - j) * dL ^ j = dL ^ (df - 1) * _
            have hexp : (df - 1 - j) + j = df - 1 := by omega
            rw [mul_assoc, ← pow_add, hexp, mul_comm]
          · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.map_zero, Polynomial.eval_zero, zero_mul]
            have hjgt : (M.bivToF Fbiv).natDegree < j :=
              hFbiv_deg ▸ lt_of_le_of_ne (Nat.le_of_not_lt hjlt) (Ne.symm hjdf)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, Polynomial.map_zero,
              Polynomial.eval_zero, map_zero, mul_zero]
      have hFmonL_a0_mon : (ML.polyToF FmonL_a0).Monic := by
        rw [hFmonL_a0_eq, hFmonL_eq]; exact (hFmonK_mon.map _).map _
      have ⟨hFmonL_a0_sep, hFmonL_a0_splits⟩ :=
        scaleZEquiv_sep_and_splits hdL_ne (pow_ne_zero (df - 1) hdL_ne) hsc_FmonL_a0
          (Polynomial.Separable.map hfaExt_cop) hfaExt_splits_L
      set rootsW := allL.filter fun r => L.isZero (polyEval L FmonL_a0 r)
      have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := fun r hr => heL.valid r (List.mem_of_mem_filter hr)
      have hrootsW_nd : (rootsW.map ML.toF).Nodup :=
        heL.nodup.sublist (List.Sublist.map ML.toF List.filter_sublist)
      have hrootsW_mem : ∀ x : LF, x ∈ rootsW.map ML.toF ↔ (ML.polyToF FmonL_a0).eval x = 0 := by
        intro x; constructor
        · intro hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_filter] at hr
          have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hFmonL_a0_v (heL.valid r hr.1)
          have h0 := (ML.isZero_iff hev_v).mp hr.2
          rwa [hev_eq] at h0
        · intro hx
          obtain ⟨r, hr_mem, rfl⟩ := heL.surj x
          refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr_mem, ?_⟩, rfl⟩
          have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hFmonL_a0_v (heL.valid r hr_mem)
          rw [ML.isZero_iff hev_v, hev_eq]; exact hx
      have hFmonL_eval : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF a₀L)) =
          (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
        rw [← hFmonL_a0_eq]
        have hprod_roots := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (p := ML.polyToF FmonL_a0) hFmonL_a0_splits.natDegree_eq_card_roots.symm
        rw [hFmonL_a0_mon.leadingCoeff, map_one, one_mul] at hprod_roots
        have hms_eq : (ML.polyToF FmonL_a0).roots = ↑(rootsW.map ML.toF) := by
          refine (Multiset.Nodup.ext (Polynomial.nodup_roots hFmonL_a0_sep)
            (Multiset.coe_nodup.mpr hrootsW_nd)).mpr fun x => ?_
          rw [Multiset.mem_coe, hrootsW_mem x, Polynomial.mem_roots hFmonL_a0_mon.ne_zero, Polynomial.IsRoot]
        rw [← hprod_roots, hms_eq, Multiset.map_coe, Multiset.prod_coe, List.map_map]
        rfl
      obtain ⟨hgal_v, hgal_split, hgal_nd, hgal_len⟩ :=
        frobGalElems_spec hmL_v hmL_mon hmL_irred hD_tot_pos hmL_deg
      rw [← he.length_eq] at hgal_v hgal_split hgal_nd hgal_len
      have hmain := rfGeomOrbitScale_spec M hsf_v hsf_mon hdf2 hsf_deg hsf_len hmL_v hmL_mon
        hgal_v hgal_split hgal_nd hgal_len ha₀L_v hrootsW_v hrootsW_nd hFmonL_eval
      change (∀ g ∈ factorPolyRatFuncOverFin K elems f,
          MF.PolyValid g ∧ (MF.polyToF g).Monic ∧ Irreducible (MF.polyToF g)) ∧
        ((factorPolyRatFuncOverFin K elems f).map MF.polyToF).prod =
          Polynomial.C (MF.polyToF f).leadingCoeff⁻¹ * MF.polyToF f
      rw [← hsf_eq]
      unfold factorPolyRatFuncOverFin
      dsimp only
      split_ifs with h0' h1'
      · exact absurd (beq_iff_eq.mp h0') hdf0
      · exact absurd (beq_iff_eq.mp h1') hdf1
      · exact hmain

/-! ## Section 5: `towerElemsFp_spec`, `towerInfElem_spec`, `factorTowerFp_spec`, `splitTowerFp_spec` -/

theorem towerElemsFp_spec (p : ℕ) [Fact p.Prime] :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower ℕ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field (fpField p)) F},
      TowerWF (fpFieldModel p) B F M → s.dim = 0 →
      ∃ (inst : Fintype F), FinFieldElems M (towerElemsFp p B) := by
  intro n s B F _ M hB
  induction hB with
  | base =>
      intro _; exact ⟨inferInstance, fpFieldElems p⟩
  | free _ _ =>
      intro hdim; simp [TowerShape.dim] at hdim
  | @alg _ s' B' F' _ M' _ g hg_v hg_mon hg_irred _ _ ih =>
      intro hdim
      have hdim' : s'.dim = 0 := hdim
      obtain ⟨inst', he'⟩ := ih hdim'
      letI : Fintype F' := inst'
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      letI : Module.Finite F' (AdjoinRoot (M'.polyToF g)) :=
        PowerBasis.finite (AdjoinRoot.powerBasis hg_irred.ne_zero)
      letI : Fintype (AdjoinRoot (M'.polyToF g)) :=
        Module.fintypeOfFintype (AdjoinRoot.powerBasis hg_irred.ne_zero).basis
      have hg_deg_pos : 1 ≤ (M'.polyToF g).natDegree := by
        by_contra hlt
        have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      refine ⟨inferInstance, ?_⟩
      change FinFieldElems (M'.extFieldModel g hg_v) (allPolysOver (B'.field (fpField p)) (towerElemsFp p B') (polyDeg (B'.field (fpField p)) g))
      rw [← M'.polyToF_natDegree hg_v]
      exact allPolysOver_finFieldElems he' hg_v hg_deg_pos

theorem towerInfElem_spec (p : ℕ) [Fact p.Prime] :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower ℕ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field (fpField p)) F},
      TowerWF (fpFieldModel p) B F M → 1 ≤ s.dim →
      (∀ k, M.valid (towerInfElem p B k)) ∧
      Function.Injective (fun k => M.toF (towerInfElem p B k)) := by
  intro n s B F _ M hB
  induction hB with
  | base =>
      intro hdim; simp [TowerShape.dim] at hdim
  | @free _ s' B' F' _ M' _ _ =>
      intro _
      constructor
      · intro k
        exact (rfOfPoly_spec M' (polyPow_spec M' M'.polyValid_X k).1).1
      · intro k₁ k₂ heq
        have h1 := (rfOfPoly_spec M' (polyPow_spec M' M'.polyValid_X k₁).1).2
        have h2 := (rfOfPoly_spec M' (polyPow_spec M' M'.polyValid_X k₂).1).2
        have hp1 := (polyPow_spec M' M'.polyValid_X k₁).2
        have hp2 := (polyPow_spec M' M'.polyValid_X k₂).2
        rw [M'.polyToF_X] at hp1 hp2
        have h3 : polyToRF F' (Polynomial.X ^ k₁) = polyToRF F' (Polynomial.X ^ k₂) := by
          rw [← hp1, ← hp2, ← h1, ← h2]; exact heq
        have h4 : (Polynomial.X ^ k₁ : Polynomial F') = Polynomial.X ^ k₂ := polyToRF_injective h3
        have h5 := congr_arg Polynomial.natDegree h4
        simpa [Polynomial.natDegree_X_pow] using h5
  | @alg _ s' B' F' _ M' _ g hg_v hg_mon hg_irred _ _ ih =>
      intro hdim
      obtain ⟨hv', hinj'⟩ := ih hdim
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      have hg_deg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra hlt
        have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      constructor
      · intro k
        change (M'.extFieldModel g hg_v).valid (polyC (B'.field (fpField p)) (towerInfElem p B' k))
        exact ⟨M'.polyValid_C (hv' k),
          Or.inr (by rw [M'.polyToF_C (hv' k), Polynomial.natDegree_C]; exact hg_deg_pos)⟩
      · intro k₁ k₂ heq
        change (M'.extFieldModel g hg_v).toF (polyC (B'.field (fpField p)) (towerInfElem p B' k₁)) =
          (M'.extFieldModel g hg_v).toF (polyC (B'.field (fpField p)) (towerInfElem p B' k₂)) at heq
        have h1 : (M'.extFieldModel g hg_v).toF (polyC (B'.field (fpField p)) (towerInfElem p B' k₁)) =
            AdjoinRoot.of (M'.polyToF g) (M'.toF (towerInfElem p B' k₁)) := by
          change AdjoinRoot.mk _ (M'.polyToF (polyC _ _)) = AdjoinRoot.of _ _
          rw [M'.polyToF_C (hv' k₁), AdjoinRoot.mk_C]
        have h2 : (M'.extFieldModel g hg_v).toF (polyC (B'.field (fpField p)) (towerInfElem p B' k₂)) =
            AdjoinRoot.of (M'.polyToF g) (M'.toF (towerInfElem p B' k₂)) := by
          change AdjoinRoot.mk _ (M'.polyToF (polyC _ _)) = AdjoinRoot.of _ _
          rw [M'.polyToF_C (hv' k₂), AdjoinRoot.mk_C]
        exact hinj' ((AdjoinRoot.of (M'.polyToF g)).injective (h1.symm.trans (heq.trans h2)))

private lemma factorPolyFin_sep_prod {α : Type} {K : CompField α} {F : Type*} [Field F] [Fintype F]
    {M : CompFieldModel K F} {elems : List α} (he : FinFieldElems M elems)
    {f : Poly α} (hf : M.PolyValid f) (hf_nz : M.polyToF f ≠ 0) (hf_sep : (M.polyToF f).Separable) :
    (∀ g ∈ factorPolyFin K elems f, M.PolyValid g ∧ (M.polyToF g).Monic ∧ Irreducible (M.polyToF g)) ∧
    ((factorPolyFin K elems f).map M.polyToF).prod = M.polyToF (polySqfreePart K f) := by
  obtain ⟨hok, hnd, hiff⟩ := factorPolyFin_spec he f hf
  refine ⟨hok, ?_⟩
  rw [(polySqfreePart_eq_monic_of_separable M hf hf_nz hf_sep).2]
  have hlist_mon : ((factorPolyFin K elems f).map M.polyToF).prod.Monic := by
    have hgen : ∀ l : List (Poly α), (∀ g ∈ l, (M.polyToF g).Monic) → (l.map M.polyToF).prod.Monic := by
      intro l; induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons a as iha =>
          intro hl; rw [List.map_cons, List.prod_cons]
          exact (hl a (by simp)).mul (iha fun x hx => hl x (by simp [hx]))
    exact hgen _ fun g hg => (hok g hg).2.1
  have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
  have hmon_f : (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hsep_f : (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f).Separable := by
    change IsCoprime _ _; rw [Polynomial.derivative_C_mul]
    obtain ⟨u, v, huv⟩ := hf_sep
    refine ⟨Polynomial.C (M.polyToF f).leadingCoeff * u, Polynomial.C (M.polyToF f).leadingCoeff * v, ?_⟩
    calc Polynomial.C (M.polyToF f).leadingCoeff * u *
          (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f) +
        Polynomial.C (M.polyToF f).leadingCoeff * v *
          (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * Polynomial.derivative (M.polyToF f))
        = (Polynomial.C (M.polyToF f).leadingCoeff * Polynomial.C (M.polyToF f).leadingCoeff⁻¹) *
            (u * M.polyToF f + v * Polynomial.derivative (M.polyToF f)) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]; exact huv
  have hprod_dvd : ((factorPolyFin K elems f).map M.polyToF).prod ∣ M.polyToF f := by
    have hgen : ∀ l : List (Polynomial F), l.Nodup →
        (∀ p ∈ l, p.Monic ∧ Irreducible p ∧ p ∣ M.polyToF f) → l.prod ∣ M.polyToF f := by
      intro l; induction l with
      | nil => intro _ _; exact one_dvd _
      | cons a as iha =>
          intro hnd' hl
          rw [List.nodup_cons] at hnd'
          have ⟨ha_mon, ha_irred, ha_dvd⟩ := hl a (by simp)
          have has_dvd := iha hnd'.2 (fun x hx => hl x (by simp [hx]))
          have hcop : IsCoprime a as.prod := by
            refine ha_irred.coprime_iff_not_dvd.mpr fun hd => ?_
            have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha_irred
            have hex : ∀ r : List (Polynomial F), a ∣ r.prod → ∃ q ∈ r, a ∣ q := by
              intro r; induction r with
              | nil => intro h; exact absurd (isUnit_of_dvd_one h) hprime.not_isUnit
              | cons b bs ihb =>
                  intro h; rw [List.prod_cons] at h
                  rcases hprime.dvd_or_dvd h with hb | hbs
                  · exact ⟨b, by simp, hb⟩
                  · obtain ⟨q, hq, hqd⟩ := ihb hbs; exact ⟨q, by simp [hq], hqd⟩
            obtain ⟨q, hq_mem, hq_dvd⟩ := hex as hd
            have ⟨hq_mon, hq_irred, _⟩ := hl q (by simp [hq_mem])
            have heq : a = q := Polynomial.eq_of_monic_of_associated ha_mon hq_mon
              (ha_irred.associated_of_dvd hq_irred hq_dvd)
            exact hnd'.1 (heq ▸ hq_mem)
          rw [List.prod_cons]
          exact hcop.mul_dvd ha_dvd has_dvd
    refine hgen _ hnd fun p hp => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    have ⟨_, gmon, girred⟩ := hok g hg
    exact ⟨gmon, girred, (hiff hf_nz _ girred).mpr ⟨g, hg, Associated.refl _⟩⟩
  have hprod_sep : ((factorPolyFin K elems f).map M.polyToF).prod.Separable :=
    Polynomial.Separable.of_dvd hf_sep hprod_dvd
  exact eq_of_monic_of_separable_of_irred_dvd hlist_mon hmon_f hprod_sep hsep_f fun u hu => by
    constructor
    · intro hdu
      have hdu' : u ∣ M.polyToF f := dvd_trans hdu hprod_dvd
      have hunit : IsUnit (Polynomial.C (M.polyToF f).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
      exact hunit.dvd_mul_left.mpr hdu'
    · intro hdu
      have hunit : IsUnit (Polynomial.C (M.polyToF f).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
      have hdu' : u ∣ M.polyToF f := hunit.dvd_mul_left.mp hdu
      obtain ⟨g, hg, hassoc⟩ := (hiff hf_nz u hu).mp hdu'
      exact dvd_trans hassoc.dvd (List.dvd_prod (List.mem_map_of_mem hg))

theorem factorTowerFp_spec (p : ℕ) [Fact p.Prime] :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower ℕ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field (fpField p)) F},
      TowerWF (fpFieldModel p) B F M →
      IsSepFactorizer M (factorTowerFp p B) := by
  intro n s B F _ M hB
  induction hB with
  | base =>
      intro f hf hf_nz hf_sep
      exact factorPolyFin_sep_prod (fpFieldElems p) hf hf_nz hf_sep
  | @free _ s' B' F' _ M' hB' ih =>
      intro f hf hf_nz hf_sep
      unfold factorTowerFp
      by_cases hdim0 : s'.dim = 0
      · simp only [hdim0, beq_self_eq_true, ↓reduceIte]
        obtain ⟨inst', he'⟩ := towerElemsFp_spec p hB' hdim0
        letI : Fintype F' := inst'
        have hfac := factorPolyRatFuncOverFin_spec he' hf hf_nz hf_sep
        exact ⟨hfac.1, hfac.2.trans (polySqfreePart_eq_monic_of_separable (ratFuncModel M') hf hf_nz hf_sep).2.symm⟩
      · have hbeq : (s'.dim == 0) = false := beq_false_of_ne hdim0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hinf_v, hinf_inj⟩ := towerInfElem_spec p hB' (by omega)
        have hsh_v : ∀ N, ∀ a ∈ (List.range N).map (towerInfElem p B'), M'.valid a := by
          intro N a ha; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hinf_v k
        have hsh_nd : ∀ N, (((List.range N).map (towerInfElem p B')).map M'.toF).Nodup := by
          intro N; rw [List.map_map]
          exact List.nodup_range.map hinf_inj
        have hsh_len : ∀ N, ((List.range N).map (towerInfElem p B')).length = N := by
          intro N; simp
        let K' := B'.field (fpField p)
        let F := ratFuncField K'
        let sf := polySepPartCharP F f
        let df := polyDeg F sf
        let Fbiv := rfClearDenom K' sf
        let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K' c)) 0
        let Npts := 2 * df * (maxDegX + 1) + 4
        have hfac := factorPolyRatFuncWithPts_spec M'
          (fun g => splittingFieldList K' (factorTowerFp p B')
            (fun N => (List.range N).map (towerInfElem p B')) g)
          (fun g hg hg_nz hg_sep =>
              splittingFieldList_spec M' (factorTowerFp p B') ih
                (fun N => (List.range N).map (towerInfElem p B')) hsh_v hsh_nd hsh_len hg hg_nz hg_sep)
          (hsh_v Npts) (hsh_nd Npts) hf hf_nz hf_sep (by
            rw [hsh_len Npts]
            change 2 * df * maxDegX < 2 * df * (maxDegX + 1) + 4
            nlinarith)
        exact ⟨hfac.1, hfac.2.trans (polySqfreePart_eq_monic_of_separable (ratFuncModel M') hf hf_nz hf_sep).2.symm⟩
  | @alg _ s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep e ih =>
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro f hf hf_nz hf_sep
      unfold factorTowerFp
      by_cases hdim0 : s'.dim = 0
      · simp only [hdim0, beq_self_eq_true, ↓reduceIte]
        obtain ⟨inst, he⟩ := towerElemsFp_spec p (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e) hdim0
        letI : Fintype (AdjoinRoot (M'.polyToF g)) := inst
        exact factorPolyFin_sep_prod he hf hf_nz hf_sep
      · have hbeq : (s'.dim == 0) = false := beq_false_of_ne hdim0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hinf_v, hinf_inj⟩ := towerInfElem_spec p hB' (by omega)
        let Nsh := polyDeg (B'.field (fpField p)) g * polyDeg (B'.field (fpField p)) g *
            polyDeg (extField (B'.field (fpField p)) g) f * polyDeg (extField (B'.field (fpField p)) g) f + 4
        have hsh_v : ∀ a ∈ (List.range Nsh).map (towerInfElem p B'), M'.valid a := by
          intro a ha; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hinf_v k
        have hsh_nd : (((List.range Nsh).map (towerInfElem p B')).map M'.toF).Nodup := by
          rw [List.map_map]; exact List.nodup_range.map hinf_inj
        have hlen : (M'.polyToF g).natDegree * (M'.polyToF g).natDegree *
            ((M'.extFieldModel g hg_v).polyToF f).natDegree *
            ((M'.extFieldModel g hg_v).polyToF f).natDegree <
            ((List.range Nsh).map (towerInfElem p B')).length := by
          rw [List.length_map, List.length_range]
          dsimp only [Nsh]
          rw [← M'.polyToF_natDegree hg_v, ← (M'.extFieldModel g hg_v).polyToF_natDegree hf]
          omega
        have hfac := factorPolyExtList_spec M' (factorTowerFp p B') ih hg_v hg_mon hg_sep hsh_v hsh_nd hf hf_nz hf_sep hlen
        exact hfac

/-! ## Section 6: `engineFp_model` (including `base_chebotarev` in characteristic `p`) -/

noncomputable def zmodToField {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (hchar : ringChar K = p) : ZMod p →+* K :=
  haveI : CharP K p := ringChar.of_eq hchar
  ZMod.castHom (dvd_refl p) K

noncomputable def buildPolySpecFp {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (hchar : ringChar K = p) : Poly ℕ → Polynomial K
  | [] => 0
  | c :: cs =>
      Polynomial.C (zmodToField hchar (c : ZMod p)) +
        Polynomial.X * buildPolySpecFp hchar cs

lemma buildPolySpecFp_eq {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (hchar : ringChar K = p) (l : Poly ℕ) :
    buildPolySpecFp hchar l =
      ((fpFieldModel p).polyToF l).map (zmodToField hchar) := by
  induction l with
  | nil => simp [buildPolySpecFp, CompFieldModel.polyToF]
  | cons c cs ih =>
      simp [buildPolySpecFp, CompFieldModel.polyToF_cons, fpFieldModel, ih]

set_option maxHeartbeats 1600000 in
/-- `engineFp p` satisfies `TowerEngineModel` over `ZMod p` with `fpFieldModel p`. -/
noncomputable def engineFp_model (p : ℕ) [Fact p.Prime] :
    TowerEngineModel (engineFp p) (ZMod p) (fpFieldModel p) where
  validFinField K _ _ bound := ringChar K = p ∧ bound < Fintype.card K
  baseSubring _ := ⊤
  mem_baseSubring _ _ := trivial
  specHom K _ _ _ hK := (zmodToField hK.1).comp (Subring.subtype ⊤)
  specHom_ne_zero := by
    intro K _ _ bound hK c _ _ hne
    change zmodToField hK.1 ((fpFieldModel p).toF c) ≠ 0
    exact mt (fun h => (zmodToField hK.1).injective (h.trans (map_zero _).symm)) hne
  validFinField_mono := fun hle hK => ⟨hK.1, lt_of_le_of_lt hle hK.2⟩
  baseSubring_mono := fun _ _ hx => hx
  specHom_mono := fun _ _ _ _ _ _ _ _ _ => rfl
  card_gt_bound := fun hK => hK.2
  charP_spec := Or.inr ⟨(Fact.out : p.Prime), ZMod.charP p, fun _ _ _ _ hK => hK.1⟩
  specHom_frob := fun K _ _ bound hK x _ => by
    change (zmodToField hK.1 x.1) ^ p = zmodToField hK.1 x.1
    rw [← map_pow, ZMod.pow_card]
  factorTower_spec := by
    intro n s B F _ M hB f hf hf_nz hf_sep
    have h := factorTowerFp_spec p hB f hf hf_nz hf_sep
    exact ⟨h.1, h.2.trans (polySqfreePart_eq_monic_of_separable M hf hf_nz hf_sep).2⟩
  splitTower_spec := by
    intro n s B F _ M hB f hf hf_nz hf_sep
    have h_eq : (engineFp p).splitTower B f = splitTowerFp p B f := rfl
    generalize hsd : (engineFp p).splitTower B f = sd
    dsimp only
    rw [h_eq] at hsd
    unfold splitTowerFp at hsd
    by_cases hdim0 : s.dim = 0
    · simp only [hdim0, beq_self_eq_true, ↓reduceIte] at hsd
      subst hsd
      obtain ⟨inst, he⟩ := towerElemsFp_spec p hB hdim0
      letI : Fintype F := inst
      obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_nd, _, hroots_split,
        hgal_v, hgal_split, hgal_nd, hgal_len⟩ := splitPolyFin_spec he hf hf_nz
      exact ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split hf_sep, hroots_nd,
        hgal_v, hgal_split, hgal_nd, hgal_len⟩
    · have hbeq : (s.dim == 0) = false := beq_false_of_ne hdim0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsd
      subst hsd
      obtain ⟨hinf_v, hinf_inj⟩ := towerInfElem_spec p hB (by omega)
      have hsh_v : ∀ N, ∀ a ∈ (List.range N).map (towerInfElem p B), M.valid a := by
        intro N a ha; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hinf_v k
      have hsh_nd : ∀ N, (((List.range N).map (towerInfElem p B)).map M.toF).Nodup := by
        intro N; rw [List.map_map]; exact List.nodup_range.map hinf_inj
      have hsh_len : ∀ N, ((List.range N).map (towerInfElem p B)).length = N := by
        intro N; simp
      exact splittingFieldList_spec M (factorTowerFp p B) (factorTowerFp_spec p hB)
        (fun N => (List.range N).map (towerInfElem p B)) hsh_v hsh_nd hsh_len hf hf_nz hf_sep
  geomSplit_spec := by
    intro n s B F _ M hB coverPoly hcov_v hcov_mon hcov_irred hcov_sep hcov_deg2
    -- Helper: any polynomial splitting into `Nodup` linear factors over an extension is separable:
    have hsep_of_splits : ∀ {m : Polynomial F} {L : Type _} [Field L] (ι : F →+* L) (rs : List L),
        m.map ι = (rs.map fun r => Polynomial.X - Polynomial.C r).prod →
        rs.Nodup → m.Separable := by
      intro m L _ ι rs hsp hnd
      have hmap_sep : (m.map ι).Separable := by
        rw [hsp]
        clear hsp m
        induction rs with
        | nil => simp [Polynomial.separable_one]
        | cons r rest ih =>
            simp only [List.map_cons, List.prod_cons, List.nodup_cons] at hnd ⊢
            refine Polynomial.Separable.mul (Polynomial.separable_X_sub_C) (ih hnd.2) ?_
            set P := (rest.map fun r' => Polynomial.X - Polynomial.C r').prod
            have hPr_ne : P.eval r ≠ 0 := by
              rw [Polynomial.eval_list_prod]
              intro h0
              obtain ⟨q, hq, hq0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hq
              simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
              exact hnd.1 (hq0 ▸ hr')
            set c := P.eval r
            have hc_ne : c ≠ 0 := hPr_ne
            obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
              (show (P - Polynomial.C c).IsRoot r by
                change Polynomial.eval r (P - Polynomial.C c) = 0
                rw [Polynomial.eval_sub, Polynomial.eval_C, sub_self])
            refine ⟨-Polynomial.C c⁻¹ * Q, Polynomial.C c⁻¹, ?_⟩
            have hP_eq : P = (Polynomial.X - Polynomial.C r) * Q + Polynomial.C c :=
              eq_add_of_sub_eq hQ
            calc -Polynomial.C c⁻¹ * Q * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C c⁻¹ * P
                = Polynomial.C c⁻¹ * Polynomial.C c := by rw [hP_eq]; ring
              _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      exact (Polynomial.separable_map ι).mp hmap_sep
    let K := B.field (engineFp p).K₀
    let RF := ratFuncField K
    let MF := ratFuncModel M
    set sf := polyTrim RF coverPoly
    have hsf_v : MF.PolyValid sf := MF.polyValid_trim hcov_v
    have hsf_eq : MF.polyToF sf = MF.polyToF coverPoly := MF.polyToF_trim hcov_v
    have hsf_mon : (MF.polyToF sf).Monic := hsf_eq ▸ hcov_mon
    have hsf_sep : (MF.polyToF sf).Separable := hsf_eq ▸ hcov_sep
    have hsf_nz : MF.polyToF sf ≠ 0 := hsf_mon.ne_zero
    set df := polyDeg RF sf
    have hsf_deg : (MF.polyToF sf).natDegree = df := MF.polyToF_natDegree hsf_v
    have hsf_len : sf.length = (MF.polyToF sf).natDegree + 1 := by
      rw [hsf_eq]; exact polyTrim_length_eq MF hcov_v hcov_mon.ne_zero
    have hdf2 : 2 ≤ df := by rw [← hsf_deg, hsf_eq]; exact hcov_deg2
    set Fbiv := rfClearDenom K sf
    obtain ⟨hFbiv_v, hFbiv_len_eq, D_clear, hD_clear_ne, hFbiv_map⟩ := rfClearDenom_spec M hsf_v
    have hFbiv_len : Fbiv.length = df + 1 := by rw [hFbiv_len_eq, hsf_len, hsf_deg]
    have hFbiv_ne : Fbiv ≠ [] := by intro h; rw [h] at hFbiv_len; simp at hFbiv_len
    have hD_clear_rf_ne : polyToRF F D_clear ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hD_clear_ne
    have hFbiv_map_deg : ((M.bivToF Fbiv).map (polyToRF F)).natDegree = df := by
      rw [hFbiv_map, Polynomial.natDegree_C_mul hD_clear_rf_ne, hsf_deg]
    have hFbiv_deg : (M.bivToF Fbiv).natDegree = df := by
      rwa [Polynomial.natDegree_map_eq_of_injective polyToRF_injective] at hFbiv_map_deg
    have hFbiv_sep : IsCoprime ((M.bivToF Fbiv).map (polyToRF F))
        (Polynomial.derivative ((M.bivToF Fbiv).map (polyToRF F))) := by
      rw [hFbiv_map, Polynomial.derivative_C_mul]
      obtain ⟨u, v, huv⟩ := hsf_sep
      refine ⟨Polynomial.C (polyToRF F D_clear)⁻¹ * u, Polynomial.C (polyToRF F D_clear)⁻¹ * v, ?_⟩
      calc Polynomial.C (polyToRF F D_clear)⁻¹ * u * (Polynomial.C (polyToRF F D_clear) * MF.polyToF sf) +
            Polynomial.C (polyToRF F D_clear)⁻¹ * v *
              (Polynomial.C (polyToRF F D_clear) * Polynomial.derivative (MF.polyToF sf))
          = (Polynomial.C (polyToRF F D_clear)⁻¹ * Polynomial.C (polyToRF F D_clear)) *
              (u * MF.polyToF sf + v * Polynomial.derivative (MF.polyToF sf)) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD_clear_rf_ne, map_one, huv, mul_one]
    set maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
    set D := Fbiv.getLastD (polyOne K)
    have hD_mem : D ∈ Fbiv := by
      rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne]
      exact List.getLast_mem hFbiv_ne
    have hD_v : M.PolyValid D := hFbiv_v D hD_mem
    have hD_eq_lc : M.polyToF D = (M.bivToF Fbiv).leadingCoeff := by
      have hget : ∀ (l : Poly (Poly (s.Elem ℕ))) (j : ℕ),
          (M.bivToF l).coeff j = match l[j]? with | some c => M.polyToF c | none => 0 := by
        intro l; induction l with
        | nil => intro j; simp [CompFieldModel.bivToF]
        | cons a rest ih =>
            intro j; cases j with
            | zero => simp [CompFieldModel.bivToF_cons]
            | succ j => simp [CompFieldModel.bivToF_cons, ih j]
      rw [Polynomial.leadingCoeff, hFbiv_deg, hget Fbiv df,
        List.getElem?_eq_getElem (by omega : df < Fbiv.length)]
      have hlast : Fbiv[df]'(by omega) = D := by
        have hidx : Fbiv.length - 1 = df := by omega
        rw [show D = Fbiv.getLastD (polyOne K) from rfl, getLastD_eq_getLast hFbiv_ne,
          List.getLast_eq_getElem]
        simp only [hidx]
      rw [hlast]
    have hlc_c : (M.bivToF Fbiv).coeff df = M.polyToF D := by
      rw [← hFbiv_deg, ← Polynomial.leadingCoeff, ← hD_eq_lc]
    set FmonK : Poly (Poly (s.Elem ℕ)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_coeff⟩ :=
      buildFmonK_rf_spec M hFbiv_v (by omega) hFbiv_len rfl
    set FmonL := FmonK.map fun cX => cX.map (polyC K)
    by_cases hdim0 : s.dim = 0
    · -- Finite-field base `F` (`s.dim = 0`):
      obtain ⟨inst, he⟩ := towerElemsFp_spec p hB hdim0
      letI : Fintype F := inst
      set elems := towerElemsFp p B
      have he' : @FinFieldElems _ K F _ inst M elems := he
      set target := 2 * df * (maxDegX + 1) + 4
      set q := elems.length
      have hq_card : q = Fintype.card F := he'.length_eq
      have hq_ge2 : 2 ≤ q := by rw [hq_card]; exact Fintype.one_lt_card
      have hq_pow_target : target ≤ q ^ (1 + (target + 1)) := by
        have h1 : 1 + (target + 1) < 2 ^ (1 + (target + 1)) := Nat.lt_two_pow_self
        have h2 : 2 ^ (1 + (target + 1)) ≤ q ^ (1 + (target + 1)) := Nat.pow_le_pow_left hq_ge2 _
        exact le_trans (by omega : target ≤ 1 + (target + 1)) (le_trans (le_of_lt h1) h2)
      set e := findExtDegFuel q target (target + 1) 1 q
      obtain ⟨he_pos, hqe_ge⟩ := findExtDegFuel_spec q target hq_ge2 (target + 1) 1 q le_rfl (pow_one q).symm hq_pow_target
      set mExt := findIrredOver K elems e
      obtain ⟨hmExt_v, hmExt_mon, hmExt_irred, hmExt_deg⟩ := findIrredOver_spec he' he_pos
      haveI : Fact (Irreducible (M.polyToF mExt)) := ⟨hmExt_irred⟩
      let KExtF := AdjoinRoot (M.polyToF mExt)
      letI : Module.Finite F KExtF := PowerBasis.finite (AdjoinRoot.powerBasis hmExt_irred.ne_zero)
      letI : Fintype KExtF := Module.fintypeOfFintype (AdjoinRoot.powerBasis hmExt_irred.ne_zero).basis
      let KExt := extField K mExt
      let MExt := M.extFieldModel mExt hmExt_v
      set elemsExt := allPolysOver K elems e
      have heExt : FinFieldElems MExt elemsExt := by
        have h := allPolysOver_finFieldElems he' hmExt_v (by omega)
        rwa [hmExt_deg] at h
      have hKExt_card : Fintype.card KExtF = q ^ e := by
        rw [Module.card_eq_pow_finrank (K := F) (V := KExtF),
          (AdjoinRoot.powerBasis hmExt_irred.ne_zero).finrank,
          AdjoinRoot.powerBasis_dim, hmExt_deg, ← hq_card]
      have helemsExt_len : elemsExt.length = q ^ e := heExt.length_eq.trans hKExt_card
      set FbivExt : Poly (Poly (Poly (s.Elem ℕ))) := Fbiv.map fun cX => cX.map (polyC K)
      obtain ⟨hFbivExt_v, hFbivExt_eq⟩ := liftBivToExt_spec M hmExt_v hmExt_mon Fbiv hFbiv_v
      let ιExt : F →+* KExtF := AdjoinRoot.of (M.polyToF mExt)
      have hFbivExt_deg : (MExt.bivToF FbivExt).natDegree = df := by
        rw [hFbivExt_eq, Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective ιExt ιExt.injective),
          hFbiv_deg]
      have hFbivExt_sep : IsCoprime ((MExt.bivToF FbivExt).map (polyToRF KExtF))
          (Polynomial.derivative ((MExt.bivToF FbivExt).map (polyToRF KExtF))) := by
        have hinj_map : Function.Injective ((polyToRF KExtF).comp (Polynomial.mapRingHom ιExt)) :=
          polyToRF_injective.comp (Polynomial.map_injective ιExt ιExt.injective)
        let ιRF : RatFunc F →+* RatFunc KExtF := IsFractionRing.lift hinj_map
        have hcomm : (polyToRF KExtF).comp (Polynomial.mapRingHom ιExt) = ιRF.comp (polyToRF F) := by
          apply Polynomial.ringHom_ext'
          · ext c; exact (IsFractionRing.lift_algebraMap hinj_map (Polynomial.C c)).symm
          · exact (IsFractionRing.lift_algebraMap hinj_map Polynomial.X).symm
        have hmap_eq : (MExt.bivToF FbivExt).map (polyToRF KExtF) =
            ((M.bivToF Fbiv).map (polyToRF F)).map ιRF := by
          rw [hFbivExt_eq, Polynomial.map_map, Polynomial.map_map, hcomm]
        rw [hmap_eq, Polynomial.derivative_map]
        exact hFbiv_sep.map (Polynomial.mapRingHom ιRF)
      have hmaxDegX_ext : FbivExt.foldl (fun acc c => max acc (polyDeg KExt c)) 0 ≤ maxDegX := by
        have hgen : ∀ (l : Poly (Poly (s.Elem ℕ))) (init : ℕ), M.BivValid l →
            (l.map fun cX => cX.map (polyC K)).foldl (fun acc c => max acc (polyDeg KExt c)) init =
            l.foldl (fun acc c => max acc (polyDeg K c)) init := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons c cs ih =>
              intro init hl
              have hc := hl c (by simp)
              have hc_ext_v : MExt.PolyValid (c.map (polyC K)) := fun x hx => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                exact ⟨M.polyValid_C (hc a ha),
                  Or.inr (by rw [M.polyToF_C (hc a ha), Polynomial.natDegree_C, hmExt_deg]; omega)⟩
              have hc_deg : polyDeg KExt (c.map (polyC K)) = polyDeg K c := by
                rw [← MExt.polyToF_natDegree hc_ext_v, ← M.polyToF_natDegree hc]
                have hmap : MExt.polyToF (c.map (polyC K)) = (M.polyToF c).map ιExt := by
                  clear ih hl hc_ext_v
                  induction c with
                  | nil => simp [CompFieldModel.polyToF]
                  | cons a as iha =>
                      simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                        Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                        iha (fun x hx => hc x (by simp [hx]))]
                      have : MExt.toF (polyC K a) = ιExt (M.toF a) := by
                        change AdjoinRoot.mk _ (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
                        rw [M.polyToF_C (hc a (by simp)), AdjoinRoot.mk_C]
                      rw [this]
                rw [hmap, Polynomial.natDegree_map_eq_of_injective ιExt.injective]
              simp only [List.map_cons, List.foldl_cons, hc_deg]
              exact ih _ (fun x hx => hl x (by simp [hx]))
        rw [hgen Fbiv 0 hFbiv_v]
      have hpts_len_ext : 2 * df * (FbivExt.foldl (fun acc c => max acc (polyDeg KExt c)) 0) < elemsExt.length := by
        rw [helemsExt_len]
        have h1 : 2 * df * (FbivExt.foldl (fun acc c => max acc (polyDeg KExt c)) 0) ≤ 2 * df * maxDegX :=
          Nat.mul_le_mul_left _ hmaxDegX_ext
        have h2 : 2 * df * maxDegX < target := by dsimp only [target]; nlinarith
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hqe_ge)
      set a₀Ext := rfFindGoodBasePtList KExt FbivExt df elemsExt
      obtain ⟨ha₀Ext_v, hfaExt_deg, hfaExt_nz, hfaExt_cop⟩ :=
        rfFindGoodBasePtList_spec MExt hFbivExt_v hdf2 hFbivExt_deg hFbivExt_sep
          heExt.valid heExt.nodup hpts_len_ext
      set faExt := rfEvalBase KExt FbivExt a₀Ext
      obtain ⟨hfaExt_v, hfaExt_eq⟩ := rfEvalBase_spec MExt hFbivExt_v ha₀Ext_v
      set facsExt := factorPolyFin KExt elemsExt faExt
      obtain ⟨hfacsExt_ok, _, hfacsExt_iff⟩ := factorPolyFin_spec heExt faExt hfaExt_v
      set dSplit := facsExt.foldl (fun acc g => natLcm acc (polyDeg KExt g)) 1
      have hdSplit_pos_dvd : 1 ≤ dSplit ∧ ∀ g ∈ facsExt, (MExt.polyToF g).natDegree ∣ dSplit := by
        have hfold : ∀ (l : List (Poly (Poly (s.Elem ℕ)))) (init : ℕ), 1 ≤ init →
            (∀ g ∈ l, MExt.PolyValid g ∧ 1 ≤ (MExt.polyToF g).natDegree) →
            let res := l.foldl (fun acc g => natLcm acc (polyDeg KExt g)) init
            1 ≤ res ∧ init ∣ res ∧ ∀ g ∈ l, (MExt.polyToF g).natDegree ∣ res := by
          intro l; induction l with
          | nil => intro init hi _; exact ⟨hi, dvd_refl _, by intro g hg; simp at hg⟩
          | cons g gs ih =>
              intro init hi hok
              have ⟨hg_v, hg_pos⟩ := hok g (by simp)
              have hdg : polyDeg KExt g = (MExt.polyToF g).natDegree := (MExt.polyToF_natDegree hg_v).symm
              have hlcm_eq : natLcm init (polyDeg KExt g) = Nat.lcm init (MExt.polyToF g).natDegree := by
                unfold natLcm
                have h0 : (init == 0 || polyDeg KExt g == 0) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by omega⟩
                rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, hdg, Nat.lcm]
              have hlcm_pos : 1 ≤ natLcm init (polyDeg KExt g) := by
                rw [hlcm_eq]; exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
              obtain ⟨hpos, hdvd_init, hdvd_gs⟩ :=
                ih (natLcm init (polyDeg KExt g)) hlcm_pos (fun x hx => hok x (by simp [hx]))
              refine ⟨hpos, dvd_trans (by rw [hlcm_eq]; exact Nat.dvd_lcm_left _ _) hdvd_init, ?_⟩
              intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact dvd_trans (by rw [hlcm_eq]; exact Nat.dvd_lcm_right _ _) hdvd_init
              · exact hdvd_gs x hx'
        have hok : ∀ g ∈ facsExt, MExt.PolyValid g ∧ 1 ≤ (MExt.polyToF g).natDegree := by
          intro g hg; obtain ⟨gv, gmon, girred⟩ := hfacsExt_ok g hg
          refine ⟨gv, ?_⟩; by_contra hlt
          have hd0 : (MExt.polyToF g).natDegree = 0 := by omega
          exact girred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero gmon hd0]; exact isUnit_one)
        have h := hfold facsExt 1 le_rfl hok
        exact ⟨h.1, h.2.2⟩
      obtain ⟨hdSplit_pos, hdSplit_dvd⟩ := hdSplit_pos_dvd
      set D_tot := e * dSplit
      have hD_tot_pos : 1 ≤ D_tot := Nat.mul_pos he_pos hdSplit_pos
      set mL := findIrredOver K elems D_tot
      obtain ⟨hmL_v, hmL_mon, hmL_irred, hmL_deg⟩ := findIrredOver_spec he' hD_tot_pos
      haveI : Fact (Irreducible (M.polyToF mL)) := ⟨hmL_irred⟩
      let LF := AdjoinRoot (M.polyToF mL)
      letI : Module.Finite F LF := PowerBasis.finite (AdjoinRoot.powerBasis hmL_irred.ne_zero)
      letI : Fintype LF := Module.fintypeOfFintype (AdjoinRoot.powerBasis hmL_irred.ne_zero).basis
      let L := extField K mL
      let ML := M.extFieldModel mL hmL_v
      let ιL : F →+* LF := AdjoinRoot.of (M.polyToF mL)
      set allL := allPolysOver K elems D_tot
      have heL : FinFieldElems ML allL := by
        have h := allPolysOver_finFieldElems he' hmL_v (by omega)
        rwa [hmL_deg] at h
      have hL_card : Fintype.card LF = q ^ D_tot := by
        rw [Module.card_eq_pow_finrank (K := F) (V := LF),
          (AdjoinRoot.powerBasis hmL_irred.ne_zero).finrank,
          AdjoinRoot.powerBasis_dim, hmL_deg, hq_card]
      have hXqd_eq : (Polynomial.X ^ (q ^ D_tot) - Polynomial.X : Polynomial LF) =
          ∏ x : LF, (Polynomial.X - Polynomial.C x) := by
        rw [← hL_card]
        have hmon1 : (Polynomial.X ^ Fintype.card LF - Polynomial.X : Polynomial LF).Monic := by
          have hlt : (Polynomial.X : Polynomial LF).degree <
              (Polynomial.X ^ Fintype.card LF : Polynomial LF).degree := by
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]
            exact_mod_cast Fintype.one_lt_card (α := LF)
          exact (Polynomial.monic_X_pow (Fintype.card LF)).sub_of_left hlt
        have hmon2 : (∏ x : LF, (Polynomial.X - Polynomial.C x)).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
        have hdeg1 : (Polynomial.X ^ Fintype.card LF - Polynomial.X : Polynomial LF).natDegree =
            Fintype.card LF := by
          have hlt : (Polynomial.X : Polynomial LF).natDegree <
              (Polynomial.X ^ Fintype.card LF : Polynomial LF).natDegree := by
            rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
            exact Fintype.one_lt_card (α := LF)
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        have hdeg2 : (∏ x : LF, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card LF := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
          simp [Polynomial.natDegree_X_sub_C]
        have hdvd : (∏ x : LF, (Polynomial.X - Polynomial.C x)) ∣
            (Polynomial.X ^ Fintype.card LF - Polynomial.X : Polynomial LF) := by
          refine Finset.prod_dvd_of_coprime ?_ fun x _ => ?_
          · intro x _ y _ hxy
            exact (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hd =>
              hxy (by have h0 := Polynomial.dvd_iff_isRoot.mp hd; simp [Polynomial.IsRoot] at h0; exact sub_eq_zero.mp h0)
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, FiniteField.pow_card, sub_self]
        obtain ⟨w, hw⟩ := hdvd
        have hw_ne : w ≠ 0 := fun h0 => hmon1.ne_zero (by rw [hw, h0, mul_zero])
        have hw_deg : w.natDegree = 0 := by
          have h1 := congr_arg Polynomial.natDegree hw
          rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hw_ne, hdeg2] at h1; omega
        have hw_lc : w.leadingCoeff = 1 := by
          have h1 := congr_arg Polynomial.leadingCoeff hw
          rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at h1
          exact h1.symm
        rw [hw, Polynomial.eq_one_of_monic_natDegree_zero hw_lc hw_deg, mul_one]
      have hXqd_splits : (Polynomial.X ^ (q ^ D_tot) - Polynomial.X : Polynomial LF).Splits := by
        rw [hXqd_eq]; exact Polynomial.Splits.prod fun x _ => Polynomial.Splits.X_sub_C x
      have hXqd_ne : (Polynomial.X ^ (q ^ D_tot) - Polynomial.X : Polynomial LF) ≠ 0 := by
        rw [hXqd_eq]
        exact Finset.prod_ne_zero_iff.mpr fun x _ => (Polynomial.monic_X_sub_C x).ne_zero
      have hpow_iter : ∀ {R : Type _} [CommRing R] (x : R) (a b : ℕ), 1 ≤ b → x ^ a = x → x ^ (a ^ b) = x := by
        intro R _ x a b hb hx
        induction b with
        | zero => omega
        | succ b' ih =>
            cases b' with
            | zero => simpa using hx
            | succ b'' => rw [pow_succ, pow_mul, ih (by omega), hx]
      have hmExt_splits_L : ((M.polyToF mExt).map ιL).Splits := by
        have hrt_pow : (AdjoinRoot.root (M.polyToF mExt)) ^ (q ^ D_tot) = AdjoinRoot.root (M.polyToF mExt) := by
          have h1 : (AdjoinRoot.root (M.polyToF mExt)) ^ (q ^ e) = AdjoinRoot.root (M.polyToF mExt) := by
            rw [← hKExt_card]; exact FiniteField.pow_card _
          rw [show D_tot = e * dSplit from rfl, Nat.pow_mul]
          exact hpow_iter _ (q ^ e) dSplit hdSplit_pos h1
        have hdvd : M.polyToF mExt ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
          rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hrt_pow, sub_self]
        have hdvdL : (M.polyToF mExt).map ιL ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
          simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using Polynomial.map_dvd ιL hdvd
        exact Polynomial.Splits.of_dvd hXqd_splits hXqd_ne hdvdL
      set mExtL := mExt.map (polyC K)
      have hmExtL_v : ML.PolyValid mExtL := fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact ⟨M.polyValid_C (hmExt_v a ha),
          Or.inr (by rw [M.polyToF_C (hmExt_v a ha), Polynomial.natDegree_C, hmL_deg]; omega)⟩
      have hmExtL_eq : ML.polyToF mExtL = (M.polyToF mExt).map ιL := by
        have haux : ∀ l : Poly (s.Elem ℕ), M.PolyValid l → ML.polyToF (l.map (polyC K)) = (M.polyToF l).map ιL := by
          intro l; induction l with
          | nil => intro _; simp [CompFieldModel.polyToF]
          | cons a as iha =>
              intro hl
              simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                iha (fun x hx => hl x (by simp [hx]))]
              have : ML.toF (polyC K a) = ιL (M.toF a) := by
                change AdjoinRoot.mk _ (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
                rw [M.polyToF_C (hl a (by simp)), AdjoinRoot.mk_C]
              rw [this]
        exact haux mExt hmExt_v
      have hex_u0 : ∃ r ∈ allL, L.isZero (polyEval L mExtL r) = true := by
        have hdeg_pos : ((M.polyToF mExt).map ιL).degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hmExt_irred.ne_zero),
            Polynomial.natDegree_map_eq_of_injective ιL.injective, hmExt_deg]
          exact_mod_cast (by omega : e ≠ 0)
        obtain ⟨x, hx⟩ := Polynomial.Splits.exists_eval_eq_zero hmExt_splits_L hdeg_pos
        obtain ⟨r, hr_mem, rfl⟩ := heL.surj x
        refine ⟨r, hr_mem, ?_⟩
        have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hmExtL_v (heL.valid r hr_mem)
        rw [ML.isZero_iff hev_v, hev_eq, hmExtL_eq]
        exact hx
      set u₀ := (allL.find? fun r => L.isZero (polyEval L mExtL r)).getD []
      have hu0_spec : ML.valid u₀ ∧ ((M.polyToF mExt).map ιL).eval (ML.toF u₀) = 0 := by
        cases hfind : allL.find? fun r => L.isZero (polyEval L mExtL r) with
        | none =>
            exfalso
            obtain ⟨r, hr_mem, hr_ok⟩ := hex_u0
            exact absurd ((List.find?_eq_none.mp hfind) r hr_mem) (by simp [hr_ok])
        | some r =>
            have hr_mem := List.mem_of_find?_eq_some hfind
            have hr_ok := List.find?_some hfind
            have hu0_eq : u₀ = r := by simp [u₀, hfind]
            rw [hu0_eq]
            have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hmExtL_v (heL.valid r hr_mem)
            have h0 := (ML.isZero_iff hev_v).mp hr_ok
            rw [hev_eq, hmExtL_eq] at h0
            exact ⟨heL.valid r hr_mem, h0⟩
      have hu0_root : (M.polyToF mExt).eval₂ ιL (ML.toF u₀) = 0 := by
        rw [← Polynomial.eval_map]; exact hu0_spec.2
      let embExt : KExtF →+* LF := AdjoinRoot.lift ιL (ML.toF u₀) hu0_root
      have hembExt_comp : embExt.comp ιExt = ιL := by
        ext c; exact AdjoinRoot.lift_of hu0_root
      set a₀L := polyEval L (a₀Ext.map (polyC K)) u₀
      have ha₀Ext_L_v : ML.PolyValid (a₀Ext.map (polyC K)) := fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact ⟨M.polyValid_C (ha₀Ext_v.1 a ha),
          Or.inr (by rw [M.polyToF_C (ha₀Ext_v.1 a ha), Polynomial.natDegree_C, hmL_deg]; omega)⟩
      have ha₀L_spec := ML.polyToF_eval ha₀Ext_L_v hu0_spec.1
      have ha₀L_v : ML.valid a₀L := ha₀L_spec.2
      have ha₀L_eq : ML.toF a₀L = embExt (MExt.toF a₀Ext) := by
        have hmap : ML.polyToF (a₀Ext.map (polyC K)) = (M.polyToF a₀Ext).map ιL := by
          have haux : ∀ l : Poly (s.Elem ℕ), M.PolyValid l → ML.polyToF (l.map (polyC K)) = (M.polyToF l).map ιL := by
            intro l; induction l with
            | nil => intro _; simp [CompFieldModel.polyToF]
            | cons a as iha =>
                intro hl
                simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                  Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                  iha (fun x hx => hl x (by simp [hx]))]
                have : ML.toF (polyC K a) = ιL (M.toF a) := by
                  change AdjoinRoot.mk _ (M.polyToF (polyC K a)) = AdjoinRoot.of _ _
                  rw [M.polyToF_C (hl a (by simp)), AdjoinRoot.mk_C]
                rw [this]
          exact haux a₀Ext ha₀Ext_v.1
        rw [ha₀L_spec.1, hmap]
        change ((M.polyToF a₀Ext).map ιL).eval (ML.toF u₀) =
          embExt (AdjoinRoot.mk (M.polyToF mExt) (M.polyToF a₀Ext))
        rw [Polynomial.eval_map, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def,
          AdjoinRoot.algebraMap_eq, Polynomial.hom_eval₂, hembExt_comp, AdjoinRoot.lift_root hu0_root]
      have hfaExt_splits_L : ((MExt.polyToF faExt).map embExt).Splits := by
        have hu_splits : ∀ u : Polynomial KExtF, Irreducible u → u ∣ MExt.polyToF faExt →
            (u.map embExt).Splits := by
          intro u hu hud
          obtain ⟨g, hg_mem, hg_assoc⟩ := (hfacsExt_iff hfaExt_nz u hu).mp hud
          have ⟨_, hg_mon, hg_irred⟩ := hfacsExt_ok g hg_mem
          have hdvd_dS : (MExt.polyToF g).natDegree ∣ dSplit := hdSplit_dvd g hg_mem
          haveI : Fact (Irreducible (MExt.polyToF g)) := ⟨hg_irred⟩
          let K_g := AdjoinRoot (MExt.polyToF g)
          letI : Module.Finite KExtF K_g := PowerBasis.finite (AdjoinRoot.powerBasis hg_irred.ne_zero)
          letI : Fintype K_g := Module.fintypeOfFintype (AdjoinRoot.powerBasis hg_irred.ne_zero).basis
          have hKg_card : Fintype.card K_g = (q ^ e) ^ (MExt.polyToF g).natDegree := by
            rw [Module.card_eq_pow_finrank (K := KExtF) (V := K_g),
              (AdjoinRoot.powerBasis hg_irred.ne_zero).finrank,
              AdjoinRoot.powerBasis_dim, hKExt_card]
          have hrt_pow : (AdjoinRoot.root (MExt.polyToF g)) ^ (q ^ D_tot) =
              AdjoinRoot.root (MExt.polyToF g) := by
            obtain ⟨k, hk⟩ := hdvd_dS
            have hk_pos : 1 ≤ k := by
              by_contra hk0; have : k = 0 := by omega
              rw [this, mul_zero] at hk; omega
            have h1 : (AdjoinRoot.root (MExt.polyToF g)) ^ ((q ^ e) ^ (MExt.polyToF g).natDegree) =
                AdjoinRoot.root (MExt.polyToF g) := by
              rw [← hKg_card]; exact FiniteField.pow_card _
            rw [show D_tot = e * dSplit from rfl, hk, ← mul_assoc, Nat.pow_mul, Nat.pow_mul]
            exact hpow_iter _ ((q ^ e) ^ (MExt.polyToF g).natDegree) k hk_pos h1
          have hg_dvd : MExt.polyToF g ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
            rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hrt_pow, sub_self]
          have hg_map_dvd : (MExt.polyToF g).map embExt ∣ Polynomial.X ^ (q ^ D_tot) - Polynomial.X := by
            simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
              Polynomial.map_dvd embExt hg_dvd
          have hg_splits : ((MExt.polyToF g).map embExt).Splits :=
            Polynomial.Splits.of_dvd hXqd_splits hXqd_ne hg_map_dvd
          obtain ⟨w, hw⟩ := hg_assoc
          have hu_map_dvd : u.map embExt ∣ (MExt.polyToF g).map embExt :=
            Polynomial.map_dvd embExt (by rw [← hw]; exact dvd_mul_right u (w : Polynomial KExtF))
          exact Polynomial.Splits.of_dvd hg_splits (Polynomial.map_ne_zero hg_irred.ne_zero) hu_map_dvd
        obtain ⟨w, hw⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hfaExt_nz
        rw [← hw, Polynomial.map_mul]
        refine Polynomial.Splits.mul ?_ ?_
        · rw [Polynomial.map_multiset_prod]
          refine Polynomial.Splits.multisetProd fun p hp => ?_
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hp
          exact hu_splits u (UniqueFactorizationMonoid.irreducible_of_normalized_factor u hu)
            (dvd_trans (Multiset.dvd_prod hu)
              (UniqueFactorizationMonoid.prod_normalizedFactors hfaExt_nz).dvd)
        · have hw_deg0 : (w : Polynomial KExtF).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
          rw [Polynomial.eq_C_of_natDegree_eq_zero hw_deg0, Polynomial.map_C]
          exact Polynomial.Splits.C _
      obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M hmL_v hmL_mon FmonK hFmonK_v
      set FmonL_a0 := rfEvalBase L FmonL a₀L
      obtain ⟨hFmonL_a0_v, hFmonL_a0_eq⟩ := rfEvalBase_spec ML hFmonL_v ha₀L_v
      have hdL_ne : ((M.polyToF D).map ιL).eval (ML.toF a₀L) ≠ 0 := by
        have h1 : (MExt.polyToF faExt).coeff df = ((M.polyToF D).map ιExt).eval (MExt.toF a₀Ext) := by
          rw [hfaExt_eq, Polynomial.coeff_map, hFbivExt_eq, Polynomial.coeff_map,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, hlc_c]
        have hne_ext : ((M.polyToF D).map ιExt).eval (MExt.toF a₀Ext) ≠ 0 := by
          rw [← h1, ← hfaExt_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hfaExt_nz
        have h2 : ((M.polyToF D).map ιL).eval (ML.toF a₀L) =
            embExt (((M.polyToF D).map ιExt).eval (MExt.toF a₀Ext)) := by
          rw [ha₀L_eq, ← hembExt_comp, ← Polynomial.map_map, Polynomial.eval_map]
          have h3 := Polynomial.hom_eval₂ ((M.polyToF D).map ιExt) (RingHom.id _) embExt (MExt.toF a₀Ext)
          rw [RingHom.comp_id, Polynomial.eval₂_id] at h3
          exact h3.symm
        rw [h2]
        exact mt (fun h => embExt.injective (h.trans (map_zero _).symm)) hne_ext
      set dL := ((M.polyToF D).map ιL).eval (ML.toF a₀L)
      have hsc_FmonL_a0 : scaleZEquiv hdL_ne (ML.polyToF FmonL_a0) =
          Polynomial.C (dL ^ (df - 1)) * ((MExt.polyToF faExt).map embExt) := by
        ext j
        rw [scaleZEquiv_coeff, hFmonL_a0_eq, Polynomial.coeff_map, hFmonL_eq, Polynomial.coeff_map,
          Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, hFmonK_coeff j,
          Polynomial.coeff_C_mul, Polynomial.coeff_map, hfaExt_eq, Polynomial.coeff_map,
          hFbivExt_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
        have hev_eq : ∀ q0 : Polynomial F,
            (q0.map ιL).eval (ML.toF a₀L) = embExt ((q0.map ιExt).eval (MExt.toF a₀Ext)) := by
          intro q0
          rw [ha₀L_eq, ← hembExt_comp, ← Polynomial.map_map, Polynomial.eval_map]
          have h3 := Polynomial.hom_eval₂ (q0.map ιExt) (RingHom.id _) embExt (MExt.toF a₀Ext)
          rw [RingHom.comp_id, Polynomial.eval₂_id] at h3
          exact h3.symm
        by_cases hjdf : j = df
        · subst hjdf
          simp only [↓reduceIte, Polynomial.map_one, Polynomial.eval_one, one_mul]
          rw [hlc_c, ← hev_eq (M.polyToF D)]
          change dL ^ df = dL ^ (df - 1) * dL
          have : df = (df - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        · by_cases hjlt : j < df
          · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.eval_mul, Polynomial.eval_pow]
            rw [← hev_eq ((M.bivToF Fbiv).coeff j)]
            change _ * dL ^ (df - 1 - j) * dL ^ j = dL ^ (df - 1) * _
            have hexp : (df - 1 - j) + j = df - 1 := by omega
            rw [mul_assoc, ← pow_add, hexp, mul_comm]
          · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.map_zero, Polynomial.eval_zero, zero_mul]
            have hjgt : (M.bivToF Fbiv).natDegree < j :=
              hFbiv_deg ▸ lt_of_le_of_ne (Nat.le_of_not_lt hjlt) (Ne.symm hjdf)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, Polynomial.map_zero,
              Polynomial.eval_zero, map_zero, mul_zero]
      have hFmonL_a0_mon : (ML.polyToF FmonL_a0).Monic := by
        rw [hFmonL_a0_eq, hFmonL_eq]; exact (hFmonK_mon.map _).map _
      have ⟨hFmonL_a0_sep, hFmonL_a0_splits⟩ :=
        scaleZEquiv_sep_and_splits hdL_ne (pow_ne_zero (df - 1) hdL_ne) hsc_FmonL_a0
          (Polynomial.Separable.map hfaExt_cop) hfaExt_splits_L
      set rootsW := allL.filter fun r => L.isZero (polyEval L FmonL_a0 r)
      have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := fun r hr => heL.valid r (List.mem_of_mem_filter hr)
      have hrootsW_nd : (rootsW.map ML.toF).Nodup :=
        heL.nodup.sublist (List.Sublist.map ML.toF List.filter_sublist)
      have hrootsW_mem : ∀ x : LF, x ∈ rootsW.map ML.toF ↔ (ML.polyToF FmonL_a0).eval x = 0 := by
        intro x; constructor
        · intro hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_filter] at hr
          have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hFmonL_a0_v (heL.valid r hr.1)
          have h0 := (ML.isZero_iff hev_v).mp hr.2
          rwa [hev_eq] at h0
        · intro hx
          obtain ⟨r, hr_mem, rfl⟩ := heL.surj x
          refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr_mem, ?_⟩, rfl⟩
          have ⟨hev_eq, hev_v⟩ := ML.polyToF_eval hFmonL_a0_v (heL.valid r hr_mem)
          rw [ML.isZero_iff hev_v, hev_eq]; exact hx
      have hFmonL_eval : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF a₀L)) =
          (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
        rw [← hFmonL_a0_eq]
        have hprod_roots := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (p := ML.polyToF FmonL_a0) hFmonL_a0_splits.natDegree_eq_card_roots.symm
        rw [hFmonL_a0_mon.leadingCoeff, map_one, one_mul] at hprod_roots
        have hms_eq : (ML.polyToF FmonL_a0).roots = ↑(rootsW.map ML.toF) := by
          refine (Multiset.Nodup.ext (Polynomial.nodup_roots hFmonL_a0_sep)
            (Multiset.coe_nodup.mpr hrootsW_nd)).mpr fun x => ?_
          rw [Multiset.mem_coe, hrootsW_mem x, Polynomial.mem_roots hFmonL_a0_mon.ne_zero, Polynomial.IsRoot]
        rw [← hprod_roots, hms_eq, Multiset.map_coe, Multiset.prod_coe, List.map_map]
        rfl
      have hrootsW_len : rootsW.length = df := by
        have h1 := congr_arg Polynomial.natDegree hFmonL_eval
        have hdeg_lhs : ((ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF a₀L))).natDegree = df := by
          rw [hFmonL_eq, (hFmonK_mon.map _).natDegree_map, hFmonK_mon.natDegree_map, hFmonK_deg]
        have hdeg_rhs : (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod.natDegree = rootsW.length := by
          have hmeq : (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)) =
              (rootsW.map ML.toF).map (fun x => Polynomial.X - Polynomial.C x) := by
            rw [List.map_map]; rfl
          rw [hmeq, natDegree_prod_X_sub_C, List.length_map]
        omega
      obtain ⟨hgal_v, hgal_split, hgal_nd, hgal_len⟩ :=
        frobGalElems_spec hmL_v hmL_mon hmL_irred hD_tot_pos hmL_deg
      rw [← he.length_eq] at hgal_v hgal_split hgal_nd hgal_len
      have hmL_sep : (M.polyToF mL).Separable :=
        hsep_of_splits ιL _ (by rw [hgal_split, List.map_map]; rfl) hgal_nd
      have hgs_eq : (engineFp p).geomSplit B coverPoly = {
          basePt := a₀L
          minpoly := mL
          galElems := frobGalElems K mL q D_tot (polyMod K (polyX K) mL)
          rootsW := rootsW
          geomFactors := geomFactor L FmonL a₀L rootsW
          witnesses := match (geomFactor L FmonL a₀L rootsW).head? with
            | some G1 => ostrowskiWitnesses L G1 a₀L rootsW
            | none => [] } := by
        change geomSplitFp p B coverPoly = _
        unfold geomSplitFp
        simp only [hdim0, beq_self_eq_true, ↓reduceIte]
        congr 1
      dsimp only
      rw [hgs_eq]
      dsimp only
      exact ⟨hmL_v, hmL_irred, hmL_mon, hmL_sep, hgal_v, hgal_split, hgal_nd, hgal_len,
        ha₀L_v, hrootsW_v, hrootsW_nd, hrootsW_len, hdL_ne, hFmonL_eval, rfl,
        by cases (geomFactor L FmonL a₀L rootsW).head? <;> rfl⟩
    · -- Infinite-field base `F` (`s.dim > 0`):
      have hbeq : (s.dim == 0) = false := beq_false_of_ne hdim0
      obtain ⟨hinf_v, hinf_inj⟩ := towerInfElem_spec p hB (by omega)
      set pts := (List.range (2 * df * (maxDegX + 1) + 4)).map (towerInfElem p B)
      have hpts_v : ∀ a ∈ pts, M.valid a := by
        intro a ha; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hinf_v k
      have hpts_nd : (pts.map M.toF).Nodup := by
        rw [List.map_map]; exact List.nodup_range.map hinf_inj
      have hpts_len : 2 * df * maxDegX < pts.length := by
        have hlen : pts.length = 2 * df * (maxDegX + 1) + 4 := by simp [pts]
        rw [hlen]; nlinarith
      set a₀ := rfFindGoodBasePtList K Fbiv df pts
      obtain ⟨ha₀_v, hfa_deg, hfa_nz, hfa_cop⟩ :=
        rfFindGoodBasePtList_spec M hFbiv_v hdf2 hFbiv_deg hFbiv_sep hpts_v hpts_nd hpts_len
      set fa := rfEvalBase K Fbiv a₀
      obtain ⟨hfa_v, hfa_eq⟩ := rfEvalBase_spec M hFbiv_v ha₀_v
      set sd := splitTowerFp p B fa
      have hsh_v : ∀ N, ∀ a ∈ (List.range N).map (towerInfElem p B), M.valid a := by
        intro N a ha; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hinf_v k
      have hsh_nd : ∀ N, (((List.range N).map (towerInfElem p B)).map M.toF).Nodup := by
        intro N; rw [List.map_map]; exact List.nodup_range.map hinf_inj
      have hsh_len : ∀ N, ((List.range N).map (towerInfElem p B)).length = N := fun N => by simp
      have hsd_eq : sd = splittingFieldList K (factorTowerFp p B)
          (fun N => (List.range N).map (towerInfElem p B)) fa := by
        change splitTowerFp p B fa = _
        unfold splitTowerFp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hsd_spec := splittingFieldList_spec M (factorTowerFp p B) (by exact factorTowerFp_spec p hB)
          (fun N => (List.range N).map (towerInfElem p B)) hsh_v hsh_nd hsh_len hfa_v hfa_nz hfa_cop
      rw [← hsd_eq] at hsd_spec
      obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split, hroots_nd,
        hgal_v, hgal_split, hgal_nd, hgal_len⟩ := hsd_spec
      set m := sd.minpoly
      have : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
      let L := extField K m
      let ML := M.extFieldModel m hm_v
      let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
      have hι_inj : Function.Injective ι := ι.injective
      have hm_sep : (M.polyToF m).Separable :=
        hsep_of_splits ι _ (by rw [hgal_split, List.map_map]; rfl) hgal_nd
      have hD_a₀_ne : (M.polyToF D).eval (M.toF a₀) ≠ 0 := by
        have h1 : (M.polyToF fa).coeff df = (M.polyToF D).eval (M.toF a₀) := by
          rw [hfa_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom, hlc_c]
        rw [← h1, ← hfa_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hfa_nz
      obtain ⟨_, hFmonL_eq⟩ := liftBivToExt_spec M hm_v hm_mon FmonK hFmonK_v
      have hm_deg_pos : 0 < (M.polyToF m).natDegree := by
        by_contra h0
        have h0' : (M.polyToF m).natDegree = 0 := by omega
        exact hm_irred.not_isUnit
          (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
      have ha₀L_v : ML.valid (polyC K a₀) :=
        ⟨M.polyValid_C ha₀_v,
          Or.inr (by rw [M.polyToF_C ha₀_v, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
      have ha₀L_eq : ML.toF (polyC K a₀) = ι (M.toF a₀) := by
        change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K a₀)) = AdjoinRoot.of _ _
        rw [M.polyToF_C ha₀_v, AdjoinRoot.mk_C]
      set D_a₀ := polyEval K D a₀
      have hDa₀_spec := M.polyToF_eval hD_v ha₀_v
      have hDa₀_L_v : ML.valid (polyC K D_a₀) :=
        ⟨M.polyValid_C hDa₀_spec.2,
          Or.inr (by rw [M.polyToF_C hDa₀_spec.2, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
      have hDa₀_L_eq : ML.toF (polyC K D_a₀) = ι ((M.polyToF D).eval (M.toF a₀)) := by
        change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K D_a₀)) = AdjoinRoot.of _ _
        rw [M.polyToF_C hDa₀_spec.2, hDa₀_spec.1, AdjoinRoot.mk_C]
      have hDa₀_L_ne : ML.toF (polyC K D_a₀) ≠ 0 := by
        rw [hDa₀_L_eq]; exact mt (fun h => hι_inj (by rwa [map_zero])) hD_a₀_ne
      set rootsW := sd.roots.map fun r => L.mul (polyC K D_a₀) r
      have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := by
        intro r hr; obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact ML.valid_mul hDa₀_L_v (hroots_v r0 hr0)
      have hrootsW_nd : (rootsW.map ML.toF).Nodup := by
        have hmapW : rootsW.map ML.toF =
            (sd.roots.map ML.toF).map (fun x => ML.toF (polyC K D_a₀) * x) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun r hr => ML.toF_mul hDa₀_L_v (hroots_v r hr)
        rw [hmapW]
        exact hroots_nd.map (mul_right_injective₀ hDa₀_L_ne)
      have hfa_lc : (M.polyToF fa).leadingCoeff = (M.polyToF D).eval (M.toF a₀) := by
        rw [Polynomial.leadingCoeff, hfa_deg, hfa_eq, Polynomial.coeff_map,
          Polynomial.coe_evalRingHom, hlc_c]
      have hroots_len : sd.roots.length = df := by
        have h1 : ((M.polyToF fa).map ι).natDegree = df := by
          rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hfa_deg]
        rw [hroots_split, Polynomial.natDegree_C_mul (by rw [hfa_lc, ← hDa₀_L_eq]; exact hDa₀_L_ne)] at h1
        have hdeg_p : (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod.natDegree =
            sd.roots.length := by
          have hmeq : (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)) =
              (sd.roots.map ML.toF).map (fun x => Polynomial.X - Polynomial.C x) := by
            rw [List.map_map]; rfl
          rw [hmeq, natDegree_prod_X_sub_C, List.length_map]
        exact hdeg_p.symm.trans h1
      have hFmonL_eval : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀))) =
          (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
        set dL := ML.toF (polyC K D_a₀)
        have hdL_ne : dL ≠ 0 := hDa₀_L_ne
        have hsc_lhs : scaleZEquiv hdL_ne ((ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀)))) =
            Polynomial.C (dL ^ (df - 1)) * ((M.polyToF fa).map ι) := by
          ext j
          rw [scaleZEquiv_coeff, Polynomial.coeff_map, hFmonL_eq, Polynomial.coeff_map,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, ha₀L_eq,
            Polynomial.eval_map_apply, hFmonK_coeff j, Polynomial.coeff_C_mul, Polynomial.coeff_map,
            hfa_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
          by_cases hjdf : j = df
          · subst hjdf
            simp only [↓reduceIte, Polynomial.eval_one, map_one, one_mul]
            rw [hlc_c, ← hDa₀_L_eq]
            change dL ^ df = dL ^ (df - 1) * dL
            have : df = (df - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          · by_cases hjlt : j < df
            · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow,
                map_mul, map_pow]
              have hd_eq : ι (Polynomial.eval (M.toF a₀) (M.polyToF D)) = dL := hDa₀_L_eq.symm
              rw [show Polynomial.eval (M.toF a₀) (M.polyToF (Fbiv.getLastD (polyOne K))) =
                  Polynomial.eval (M.toF a₀) (M.polyToF D) from rfl, hd_eq]
              have hexp : (df - 1 - j) + j = df - 1 := by omega
              rw [mul_assoc, ← pow_add, hexp, mul_comm]
            · simp only [hjdf, hjlt, ↓reduceIte, Polynomial.eval_zero, map_zero, zero_mul]
              have hjgt : (M.bivToF Fbiv).natDegree < j := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, Polynomial.eval_zero, map_zero, mul_zero]
        have hsc_rhs : scaleZEquiv hdL_ne (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod =
            Polynomial.C (dL ^ df) * (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
          have hprod : ∀ l : List (Poly (s.Elem ℕ)), (∀ r ∈ l, ML.valid r) →
              scaleZEquiv hdL_ne ((l.map fun r => L.mul (polyC K D_a₀) r).map fun r =>
                Polynomial.X - Polynomial.C (ML.toF r)).prod =
              Polynomial.C (dL ^ l.length) * (l.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons r rs ihr =>
                intro hl
                have hr := hl r (by simp)
                have hrs := ihr (fun x hx => hl x (by simp [hx]))
                simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, hrs]
                have h1 : scaleZEquiv hdL_ne (Polynomial.X - Polynomial.C (ML.toF (L.mul (polyC K D_a₀) r))) =
                    Polynomial.C dL * (Polynomial.X - Polynomial.C (ML.toF r)) := by
                  rw [ML.toF_mul hDa₀_L_v hr, map_sub]
                  change Polynomial.X.comp _ - (Polynomial.C (dL * ML.toF r)).comp _ = _
                  rw [Polynomial.X_comp, Polynomial.C_comp, map_mul]
                  ring
                rw [h1, pow_succ, map_mul]; ring
          have := hprod sd.roots hroots_v
          rwa [hroots_len] at this
        have hsc_eq : scaleZEquiv hdL_ne ((ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀)))) =
            scaleZEquiv hdL_ne (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
          rw [hsc_lhs, hsc_rhs, hroots_split, hfa_lc, ← hDa₀_L_eq]
          change Polynomial.C (dL ^ (df - 1)) * (Polynomial.C dL * _) = _
          rw [← mul_assoc, ← map_mul]
          have : dL ^ (df - 1) * dL = dL ^ df := by
            have h : df = (df - 1) + 1 := by omega
            conv_rhs => rw [h, pow_succ]
          rw [this]
        exact (scaleZEquiv hdL_ne).injective hsc_eq
      have hD_eval_ne : ((M.polyToF D).map ι).eval (ML.toF (polyC K a₀)) ≠ 0 := by
        rw [ha₀L_eq, Polynomial.eval_map_apply, ← hDa₀_L_eq]
        exact hDa₀_L_ne
      have hgs_eq : (engineFp p).geomSplit B coverPoly = {
          basePt := polyC K a₀
          minpoly := sd.minpoly
          galElems := sd.galElems
          rootsW := rootsW
          geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
          witnesses := match (geomFactor L FmonL (polyC K a₀) rootsW).head? with
            | some G1 => ostrowskiWitnesses L G1 (polyC K a₀) rootsW
            | none => [] } := by
        change geomSplitFp p B coverPoly = _
        unfold geomSplitFp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rfl
      dsimp only
      rw [hgs_eq]
      dsimp only
      have hrootsW_len : rootsW.length = df := by rw [List.length_map, hroots_len]
      exact ⟨hm_v, hm_irred, hm_mon, hm_sep, hgal_v, hgal_split, hgal_nd, hgal_len,
        ha₀L_v, hrootsW_v, hrootsW_nd, hrootsW_len,
        hD_eval_ne, hFmonL_eval, rfl,
        by cases (geomFactor L FmonL (polyC K a₀) rootsW).head? <;> rfl⟩
  base_chebotarev := by
    classical
    intro bound m hm_v hm_mon hm_irred hm_sep
    haveI : Fact (Irreducible ((fpFieldModel p).polyToF m)) := ⟨hm_irred⟩
    dsimp only
    intro galElems hgal_v hgal_split hgal_nd hgal_len g₀ hg₀
    let ML := (fpFieldModel p).extFieldModel m hm_v
    set d := ((fpFieldModel p).polyToF m).natDegree
    have hd_pos : 1 ≤ d := by
      by_contra hlt
      have hd0 : d = 0 := by omega
      exact hm_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon hd0]; exact isUnit_one)
    have hm_irred' : Irreducible ((fpFieldModel p).polyToF m) := hm_irred
    letI : Module.Finite (ZMod p) (AdjoinRoot ((fpFieldModel p).polyToF m)) :=
      PowerBasis.finite (AdjoinRoot.powerBasis hm_irred'.ne_zero)
    letI : Fintype (AdjoinRoot ((fpFieldModel p).polyToF m)) :=
      Module.fintypeOfFintype (AdjoinRoot.powerBasis hm_irred'.ne_zero).basis
    have hL0_card : Fintype.card (AdjoinRoot ((fpFieldModel p).polyToF m)) = p ^ d := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot ((fpFieldModel p).polyToF m))
      have h2 := (AdjoinRoot.powerBasis hm_irred'.ne_zero).finrank
      rw [AdjoinRoot.powerBasis_dim] at h2
      rw [h1]; erw [h2]; rw [ZMod.card]
    -- Every root of `m` in `AdjoinRoot m` equals `(AdjoinRoot.root m) ^ (p ^ i)` for some `i < d`:
    set θ : AdjoinRoot ((fpFieldModel p).polyToF m) := AdjoinRoot.root ((fpFieldModel p).polyToF m)
    have hθ_pow_d : θ ^ (p ^ d) = θ := by rw [← hL0_card]; exact FiniteField.pow_card θ
    have hfrob_root : ∀ i : ℕ,
        (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).eval (θ ^ (p ^ i)) = 0 := by
      intro i
      haveI : CharP (AdjoinRoot ((fpFieldModel p).polyToF m)) p :=
        charP_of_injective_algebraMap (AdjoinRoot.of ((fpFieldModel p).polyToF m)).injective p
      have hmap_frob : ∀ q : Polynomial (ZMod p),
          (q.map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).eval (θ ^ (p ^ i)) =
          ((q.map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).eval θ) ^ (p ^ i) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add f₁ f₂ ih₁ ih₂ =>
            simp only [Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂, add_pow_char_pow]
        | monomial k c =>
            simp only [Polynomial.map_monomial, Polynomial.eval_monomial, mul_pow, ← pow_mul, mul_comm]
            congr 1
            have hc : c ^ (p ^ i) = c := by
              induction i with
              | zero => simp
              | succ i' ih' => rw [pow_succ, pow_mul, ih', ZMod.pow_card]
            rw [← map_pow, hc]
      rw [hmap_frob]
      have h0 : (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).eval θ = 0 := by
        rw [Polynomial.eval_map]; exact AdjoinRoot.eval₂_root _
      rw [h0, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]
    have hfrob_nd : ((List.range d).map fun i => θ ^ (p ^ i)).Nodup := by
      haveI : CharP (AdjoinRoot ((fpFieldModel p).polyToF m)) p :=
        charP_of_injective_algebraMap (AdjoinRoot.of ((fpFieldModel p).polyToF m)).injective p
      have hfrob_inj : ∀ n : ℕ, ∀ x y : AdjoinRoot ((fpFieldModel p).polyToF m),
          x ^ (p ^ n) = y ^ (p ^ n) → x = y := by
        intro n x y hxy
        have hsub0 : (x - y) ^ (p ^ n) = 0 := by rw [sub_pow_char_pow, hxy, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
      have hlt_contra : ∀ i j : ℕ, i < j → j < d → θ ^ (p ^ i) = θ ^ (p ^ j) → False := by
        intro i j hij hjd heq
        have hba_pos : 1 ≤ j - i := by omega
        have hba_lt : j - i < d := by omega
        have hθ_fix : θ ^ (p ^ (j - i)) = θ := by
          have h1 : (θ ^ (p ^ (j - i))) ^ (p ^ i) = θ ^ (p ^ i) := by
            rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hij)]; exact heq.symm
          exact hfrob_inj i _ _ h1
        have hall_fix : ∀ x : AdjoinRoot ((fpFieldModel p).polyToF m), x ^ (p ^ (j - i)) = x := by
          intro x
          obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
          induction q using Polynomial.induction_on' with
          | add f₁ f₂ ih₁ ih₂ =>
              rw [map_add, add_pow_char_pow, ih₁, ih₂]
          | monomial k c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
                mul_pow, ← pow_mul, mul_comm k, pow_mul, hθ_fix]
              congr 1
              have hc : c ^ (p ^ (j - i)) = c := by
                generalize j - i = m'
                induction m' with
                | zero => simp
                | succ m'' ih' => rw [pow_succ, pow_mul, ih', ZMod.pow_card]
              rw [← map_pow, hc]
        have hsub : (Finset.univ : Finset (AdjoinRoot ((fpFieldModel p).polyToF m))) ⊆
            (Polynomial.X ^ (p ^ (j - i)) - Polynomial.X :
              Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).roots.toFinset := by
          intro x _
          have hne_poly : (Polynomial.X ^ (p ^ (j - i)) - Polynomial.X :
              Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))) ≠ 0 := by
            intro h0
            have hdeg : (Polynomial.X ^ (p ^ (j - i)) - Polynomial.X :
                Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).natDegree = p ^ (j - i) := by
              have h1 : (Polynomial.X : Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).natDegree <
                  (Polynomial.X ^ (p ^ (j - i)) :
                    Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).natDegree := by
                rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
                exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
              rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
            rw [h0, Polynomial.natDegree_zero] at hdeg
            have : 1 < p ^ (j - i) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
            omega
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_poly, Polynomial.IsRoot,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hall_fix x, sub_self]
        have hcard_le : Fintype.card (AdjoinRoot ((fpFieldModel p).polyToF m)) ≤ p ^ (j - i) := by
          calc Fintype.card (AdjoinRoot ((fpFieldModel p).polyToF m)) = (Finset.univ : Finset _).card := rfl
            _ ≤ (Polynomial.X ^ (p ^ (j - i)) - Polynomial.X :
                  Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).roots.toFinset.card :=
              Finset.card_le_card hsub
            _ ≤ (Polynomial.X ^ (p ^ (j - i)) - Polynomial.X :
                  Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).roots.card :=
              Multiset.toFinset_card_le _
            _ ≤ (Polynomial.X ^ (p ^ (j - i)) - Polynomial.X :
                  Polynomial (AdjoinRoot ((fpFieldModel p).polyToF m))).natDegree :=
              Polynomial.card_roots' _
            _ ≤ p ^ (j - i) := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
              rw [Polynomial.natDegree_X]
              exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        rw [hL0_card] at hcard_le
        have hlt_pow : p ^ (j - i) < p ^ d :=
          Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hba_lt
        omega
      rw [List.nodup_iff_injective_get]
      intro a b hab
      have ha : a.val < d := by simpa using a.isLt
      have hb : b.val < d := by simpa using b.isLt
      have heq : θ ^ (p ^ a.val) = θ ^ (p ^ b.val) := by
        simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using hab
      rcases lt_trichotomy a.val b.val with hlt | heq_v | hgt
      · exact absurd (hlt_contra a.val b.val hlt hb heq) id
      · exact Fin.ext heq_v
      · exact absurd (hlt_contra b.val a.val hgt ha heq.symm) id
    -- Therefore `ML.toF g₀ = θ ^ (p ^ i)` for some `i < d`:
    have hg0_root : (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).eval
        (ML.toF g₀) = 0 := by
      have hgs : ((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m)) =
          (galElems.map fun g => Polynomial.X - Polynomial.C (ML.toF g)).prod := hgal_split
      rw [hgs]
      obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hg₀
        (f := fun g => Polynomial.X - Polynomial.C (ML.toF g)))
      rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    have hm_map_ne : ((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (AdjoinRoot.of ((fpFieldModel p).polyToF m)).injective).mpr hm_irred.ne_zero
    have hg0_frob : ∃ i < d, ML.toF g₀ = θ ^ (p ^ i) := by
      have hsub : ((List.range d).map fun i => θ ^ (p ^ i)).toFinset ⊆
          (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).roots.toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hm_map_ne, Polynomial.IsRoot]
        exact hfrob_root i
      have hcard_eq : ((List.range d).map fun i => θ ^ (p ^ i)).toFinset.card =
          (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).roots.toFinset.card := by
        have h1 : ((List.range d).map fun i => θ ^ (p ^ i)).toFinset.card = d := by
          rw [List.toFinset_card_of_nodup hfrob_nd, List.length_map, List.length_range]
        have h2 : (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).roots.toFinset.card ≤ d := by
          calc _ ≤ (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).roots.card :=
                Multiset.toFinset_card_le _
            _ ≤ (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).natDegree :=
                Polynomial.card_roots' _
            _ = d := Polynomial.natDegree_map_eq_of_injective (AdjoinRoot.of ((fpFieldModel p).polyToF m)).injective _
        exact le_antisymm (Finset.card_le_card hsub) (by rw [h1]; exact h2)
      have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hmem_roots : ML.toF g₀ ∈
          (((fpFieldModel p).polyToF m).map (AdjoinRoot.of ((fpFieldModel p).polyToF m))).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hm_map_ne, Polynomial.IsRoot]
        exact hg0_root
      rw [← heq_set, List.mem_toFinset] at hmem_roots
      obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem_roots
      exact ⟨i, List.mem_range.mp hi, heq.symm⟩
    obtain ⟨i, hi, hg0_eq⟩ := hg0_frob
    -- Take `K = GaloisField p (i + d * (bound + 1))` and `L = AlgebraicClosure K`:
    set k_exp := i + d * (bound + 1)
    have hk_pos : 0 < k_exp := by dsimp only [k_exp]; nlinarith
    haveI : NeZero k_exp := ⟨by omega⟩
    let K := GaloisField p k_exp
    letI : Fintype K := Fintype.ofFinite K
    have hK_char : ringChar K = p := by
      haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
      exact ringChar.eq K p
    have hK_card : Fintype.card K = p ^ k_exp := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k_exp (by omega)
    have hK_gt : bound < Fintype.card K := by
      rw [hK_card]
      have h1 : k_exp < 2 ^ k_exp := Nat.lt_two_pow_self
      have h2 : 2 ^ k_exp ≤ p ^ k_exp := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le k_exp
      have h3 : bound < k_exp := by dsimp only [k_exp]; nlinarith
      omega
    have hK_valid : ringChar K = p ∧ bound < Fintype.card K := ⟨hK_char, hK_gt⟩
    let L := AlgebraicClosure K
    let ιK : ZMod p →+* K := zmodToField hK_char
    let ιL : ZMod p →+* L := (algebraMap K L).comp ιK
    have hm_deg_ne0 : (((fpFieldModel p).polyToF m).map ιL).degree ≠ 0 := by
      have hm_map_ne : ((fpFieldModel p).polyToF m).map ιL ≠ 0 :=
        (Polynomial.map_ne_zero_iff ιL.injective).mpr hm_irred.ne_zero
      rw [Polynomial.degree_eq_natDegree hm_map_ne,
        Polynomial.natDegree_map_eq_of_injective ιL.injective]
      exact_mod_cast (by omega : d ≠ 0)
    obtain ⟨α_root, hα_root⟩ := IsAlgClosed.exists_root (((fpFieldModel p).polyToF m).map ιL) hm_deg_ne0
    have hα_eval2 : ((fpFieldModel p).polyToF m).eval₂ ιL α_root = 0 := by
      rw [← Polynomial.eval_map]; exact hα_root
    let φ : AdjoinRoot ((fpFieldModel p).polyToF m) →+* L := AdjoinRoot.lift ιL α_root hα_eval2
    refine ⟨K, inferInstance, inferInstance, hK_valid, L, inferInstance, inferInstance, α_root, ?_⟩
    intro _
    refine ⟨buildPolySpecFp hK_char m, buildPolySpecFp hK_char g₀, ?_, ?_, ?_, ?_⟩
    · intro j _
      rw [buildPolySpecFp_eq, Polynomial.coeff_map]; rfl
    · intro j _
      rw [buildPolySpecFp_eq, Polynomial.coeff_map]; rfl
    · rw [buildPolySpecFp_eq, Polynomial.map_map]; exact hα_root
    · rw [buildPolySpecFp_eq, Polynomial.map_map, hK_card]
      have hθ_pow_k : θ ^ (p ^ k_exp) = ML.toF g₀ := by
        rw [hg0_eq]
        have hstep : ∀ t : ℕ, θ ^ (p ^ (i + d * t)) = θ ^ (p ^ i) := by
          intro t; induction t with
          | zero => simp
          | succ t' iht =>
              rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, pow_mul, iht,
                ← pow_mul, mul_comm (p ^ i), pow_mul, hθ_pow_d]
        exact hstep (bound + 1)
      have hφ_θ : φ θ = α_root := AdjoinRoot.lift_root hα_eval2
      have hφ_g0 : φ (ML.toF g₀) = (((fpFieldModel p).polyToF g₀).map ιL).eval α_root := by
        change φ (AdjoinRoot.mk _ ((fpFieldModel p).polyToF g₀)) = _
        rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq,
          Polynomial.hom_eval₂]
        have hcomp : φ.comp (AdjoinRoot.of ((fpFieldModel p).polyToF m)) = ιL := by
          ext c; exact AdjoinRoot.lift_of hα_eval2
        rw [hcomp, AdjoinRoot.lift_root hα_eval2, Polynomial.eval_map]
      rw [← hφ_g0, ← hθ_pow_k, map_pow, hφ_θ]

end FODecide.FinFields
