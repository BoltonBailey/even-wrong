/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElim
public import NotWrong.Tactics.Procedures.FinFieldsTowerElimAlgNontrivProof
public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeTrivProof
public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeNontrivBwd
public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeNontrivFwd
public import NotWrong.Tactics.Procedures.FinFieldsEngineQProof
public import NotWrong.Tactics.Procedures.FinFieldsCharPProof
public import NotWrong.Tactics.Procedures.FinFieldsEvalProof

/-!
# Soundness and Completeness of Tower Galois Stratification & `decideFinFieldsTower'`

Proves:
1. `elimExTowerStratumFuel'_spec`: quantifier elimination on a single `TowerStratum α₀ (n + 1)`.
2. `towerElimEx'_modelsCov` & `towerStratify'_modelsCov`: full stratification correctness for any
   `RingForm` over any `TowerEngineModel`.
3. `decideFinFieldsCharP'_iff` & `decideFinFieldsTower'_iff`: soundness and completeness of the
   computable decision procedure for the theory of finite fields (Ax 1968).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

private lemma concatWithH_height_le' {α : Type} (xs : List (ℕ × List α)) :
    ∀ x ∈ xs, x.1 ≤ (concatWithH xs).1 := by
  simpa [concatWithH] using (foldl_max_le (Prod.fst : ℕ × List α → ℕ) xs 1).2

private lemma frobPowK_add' {p : ℕ} {K : Type*} [Field K]
    (hchar : p = 0 ∨ (p.Prime ∧ CharP K p)) (a b : ℕ) (x : K) :
    frobPowK p a (frobPowK p b x) = frobPowK p (a + b) x := by
  dsimp only [frobPowK]
  rcases hchar with rfl | ⟨hp, _⟩
  · simp
  · simp only [hp.ne_zero, ↓reduceIte, ← pow_mul, ← pow_add, add_comm]

private lemma frobPowK_zero_eq {p : ℕ} {K : Type*} [Field K] (x : K) :
    frobPowK p 0 x = x := by
  dsimp only [frobPowK]; split_ifs <;> simp

private lemma polyMapSubring_frobPow_eval_eq {F K : Type*} [Field F] [Field K]
    {R : Subring F} (φ : R →+* K) {p : ℕ} (hchar : p = 0 ∨ (p.Prime ∧ CharP K p)) (m : ℕ)
    (q : Polynomial F) (hq : ∀ j, q.coeff j ∈ R) (x : K) :
    (polyMapSubring ((frobPowHom hchar m).comp φ) q hq).eval (frobPowK p m x) =
      frobPowK p m ((polyMapSubring φ q hq).eval x) := by
  have hmap : polyMapSubring ((frobPowHom hchar m).comp φ) q hq =
      (polyMapSubring φ q hq).map (frobPowHom hchar m) := by
    ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]; rfl
  rw [hmap, ← frobPowHom_apply hchar m x, Polynomial.eval_map_apply, frobPowHom_apply]

/-! ## Section 1: Bad-Locus Helpers for `.free` and `.alg` Quantifier Elimination -/

/-- Shared bad-locus helper for `.free` strata (both trivial and nontrivial covers). -/
private lemma elimExFreeBadBranch_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
    (hB' : TowerWF M₀ B' F' M')
    {nonzeros : List (RatFuncPoly (s'.Elem α₀))}
    {coverPoly : Poly (RatFuncPoly (s'.Elem α₀))}
    {galElems : List (Poly (RatFuncPoly (s'.Elem α₀)))}
    {con : List Bool}
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con)
      (RatFunc F') (ratFuncModel M'))
    (hcov : CoverDefinedOfNZ engM
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con))
    (elimRec : TowerStratum α₀ (n + 1) → TowerStrat α₀ n)
    (helim : ∀ st' : TowerStratum α₀ (n + 1),
      TowerStratumWF M₀ st' → CoverDefinedOfNZ engM st' → st'.shape.dim < s'.dim + 1 →
      (elimRec st').ModelsCovRange engM
        (fun K _ _ _ hK a => ∃ x₀ : K, st'.PointOn engM hK (Fin.cons x₀ a) ∧
          TowerDefinedAt engM hK st'.tower (Fin.cons x₀ a) ∧ st'.Holds engM hK (Fin.cons x₀ a))
        (fun K _ _ _ hK a => ∃ x₀ : K, st'.PointOn engM hK (Fin.cons x₀ a) ∧
          st'.Holds engM hK (Fin.cons x₀ a)))
    (badList : List (s'.Elem α₀))
    (hbad_v : ∀ b ∈ badList, M'.valid b ∧ M'.toF b ≠ 0) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
    let res := concatWithH <|
      badList.map fun b =>
        let (hR, recBs) := restrictBaseTowerZero eng B' b
        let (hS, sStrats) := concatWithH <|
          recBs.map fun ⟨_, B'', nz''⟩ =>
            let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
            (hSp, spSts.map elimRec)
        (max hR hS, sStrats)
    ∃ (P_lo : TowerStrat α₀ n → (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
        engM.validFinField K bound → (Fin n → K) → Prop),
      (∀ S' ∈ res.2, S'.ModelsCovRange engM (P_lo S')
        (fun K _ _ bound hK a => res.1 ≤ bound → ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
          st.Holds engM hK (Fin.cons x₀ a))) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        res.1 ≤ bound →
        ∀ (a : Fin n → K) (x₀ : K),
          st.PointOn engM hK (Fin.cons x₀ a) →
          TowerDefinedAt engM hK (.free B') (Fin.cons x₀ a) →
          st.Holds engM hK (Fin.cons x₀ a) →
          ∀ {R' : Subring F'} {φ' : R' →+* K}, TowerSpec engM hK hB' a R' φ' →
          ∀ b ∈ badList, ElemDefinedAt engM hK B' a b →
          (∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ = 0) →
          ∃ S' ∈ res.2, P_lo S' K hK a) := by
  intro st res
  have hbr_spec : ∀ (b : s'.Elem α₀) (hb : b ∈ badList)
      (br : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))
      (hbr : br ∈ (restrictBaseTowerZero eng B' b).2),
      let sp := specializeStratum eng (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) st
      (∀ stSpec ∈ sp.2, TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
        stSpec.shape.dim < s'.dim + 1 ∧
        (elimRec stSpec).ModelsCovRange engM
          (fun K _ _ _ hK a => ∃ x₀ : K, stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
            TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a) ∧ stSpec.Holds engM hK (Fin.cons x₀ a))
          (fun K _ _ _ hK a => ∃ x₀ : K, stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
            stSpec.Holds engM hK (Fin.cons x₀ a))) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max (restrictBaseTowerZero eng B' b).1 sp.1 ≤ bound →
        ∀ (a : Fin n → K) (x₀ : K),
          (∀ stSpec ∈ sp.2, stSpec.PointOn engM hK (Fin.cons x₀ a) →
            st.PointOn engM hK (Fin.cons x₀ a) ∧ (stSpec.Holds engM hK (Fin.cons x₀ a) ↔ st.Holds engM hK (Fin.cons x₀ a))) ∧
          (∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
              (hB'' : TowerWF M₀ br.2.1 F'' M'') {R'' : Subring F''} {φ'' : R'' →+* K},
              TowerSpec engM hK hB'' a R'' φ'' →
              TowerDefinedAt engM hK br.2.1 a →
              (∀ u ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a u ∧ ∃ hu : M''.toF u ∈ R'', φ'' ⟨M''.toF u, hu⟩ ≠ 0) →
              st.PointOn engM hK (Fin.cons x₀ a) →
              ∃ stSpec ∈ sp.2, stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
                TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a))) := by
    intro b hb br hbr
    have hrec_sp := restrictBaseTowerZero_spec engM n B' hB' b (hbad_v b hb).1
    have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n B' hB' b (hbad_v b hb).1
    obtain ⟨_, hdim_lt, F'', instF'', M'', hB'', hnz_v⟩ := hrec_sp.1 br hbr
    have hdim_br : br.1.dim < s'.dim := hdim_lt (hbad_v b hb).2
    have hanc_wf : AncestorsWF M₀ [⟨.free br.1, .free br.2.1, br.2.2.map (br.2.1.liftFree eng.K₀)⟩] := by
      intro anc hanc
      rcases List.mem_singleton.mp hanc with rfl
      refine ⟨RatFunc F'', inferInstance, ratFuncModel M'', .free hB'', fun u hu => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact liftFree_valid hB'' v (hnz_v v hv).1
    have hsp_fuel := specializeStratumFuel_spec engM hF₀_frob st hwf hcov
      ((TowerShape.free br.1).dim + 1) (.free br.2.1) (TowerWF.free hB'')
      [⟨.free br.1, .free br.2.1, br.2.2.map (br.2.1.liftFree eng.K₀)⟩] hanc_wf
      (Nat.lt_succ_self _) (restrictBaseTowerZero eng B' b).1
      (fun {Ω} _ hchar {ι₀} {p} {R_d} {φ_d} hsp_d hanc_nz => by
        obtain ⟨R_b, φ_b, hsp_b, rfl, hφ_eq⟩ := towerGenSpec_free_inv hsp_d
        cases hφ_eq
        have hnz_b : ∀ u ∈ br.2.2, ∃ hu : M''.toF u ∈ R_b, φ_b ⟨M''.toF u, hu⟩ ≠ 0 := by
          intro u hu
          have h1 := hanc_nz _ (List.mem_singleton_self _) (TowerGenSpec.free hsp_b)
            (br.2.1.liftFree eng.K₀ u) (List.mem_map_of_mem hu)
          obtain ⟨hmem, hne⟩ := h1
          have htoF := liftFree_toF hB'' u (hnz_v u hu).1
          have hC_mem : algebraMap F'' (RatFunc F'') (M''.toF u) ∈ ratFuncSpecSubring φ_b (p 0) := htoF ▸ hmem
          have hC_ne : ratFuncSpecHom φ_b (p 0) ⟨algebraMap F'' (RatFunc F'') (M''.toF u), hC_mem⟩ ≠ 0 := by
            have hs : (⟨algebraMap F'' (RatFunc F'') (M''.toF u), hC_mem⟩ : ratFuncSpecSubring φ_b (p 0)) = ⟨_, hmem⟩ :=
              Subtype.ext htoF.symm
            rw [hs]; exact hne
          exact ratFuncSpecSubring_C_extract φ_b hsp_b.inv_mem (p 0) hC_mem hC_ne
        obtain ⟨R', φ', hsp', _⟩ := hrec_gen br hbr hB'' hchar hsp_b hnz_b
        exact ⟨_, _, TowerGenSpec.free hsp'⟩)
      (fun {K} _ _ {bound} hK hb0 {p} {R_d} {φ_d} hsp_d hanc_nz => by
        obtain ⟨R_b, φ_b, hsp_b⟩ := towerSpec_free_inv (hB' := hB'') hsp_d
        have hnz_b : ∀ u ∈ br.2.2, ElemDefinedAt engM hK br.2.1 (p ∘ Fin.succ) u ∧
            ∃ hu : M''.toF u ∈ R_b, φ_b ⟨M''.toF u, hu⟩ ≠ 0 := by
          intro u hu
          obtain ⟨hdef_l, hmem_l, hne_l⟩ := hanc_nz _ (List.mem_singleton_self _)
            (TowerSpec.free hsp_b) (br.2.1.liftFree eng.K₀ u) (List.mem_map_of_mem hu)
          have hdef_u : ElemDefinedAt engM hK br.2.1 (p ∘ Fin.succ) u := by
            rcases hdef_l with ⟨hnum, _, _⟩
            exact hnum u (by simp [BaseTower.liftFree, rfC, rfOfPoly, polyC, (M''.isZero_iff (hnz_v u hu).1).not.mpr (hnz_v u hu).2])
          have htoF := liftFree_toF hB'' u (hnz_v u hu).1
          have hC_mem : algebraMap F'' (RatFunc F'') (M''.toF u) ∈ ratFuncSpecSubring φ_b (p 0) := htoF ▸ hmem_l
          have hC_ne : ratFuncSpecHom φ_b (p 0) ⟨algebraMap F'' (RatFunc F'') (M''.toF u), hC_mem⟩ ≠ 0 := by
            have hs : (⟨algebraMap F'' (RatFunc F'') (M''.toF u), hC_mem⟩ : ratFuncSpecSubring φ_b (p 0)) = ⟨_, hmem_l⟩ :=
              Subtype.ext htoF.symm
            rw [hs]; exact hne_l
          exact ⟨hdef_u, ratFuncSpecSubring_C_extract φ_b hsp_b.inv_mem (p 0) hC_mem hC_ne⟩
        obtain ⟨R', φ', hsp', _⟩ := (hrec_sp.2 K bound hK hb0 (p ∘ Fin.succ)).1 br hbr hsp_b (fun u hu => (hnz_b u hu).2)
        exact ⟨_, _, TowerSpec.free hsp'⟩)
    refine ⟨fun stSpec hstSpec => ?_, fun K _ _ bound hK hbnd a x₀ => ?_⟩
    · obtain ⟨hwf', hcov', _, hdim_le⟩ := hsp_fuel.1 stSpec hstSpec
      have hdim_s : stSpec.shape.dim < s'.dim + 1 := by
        have : (TowerShape.free br.1).dim = br.1.dim + 1 := rfl
        omega
      exact ⟨hwf', hcov', hdim_s, helim stSpec hwf' hcov' hdim_s⟩
    · refine ⟨fun stSpec hstSpec hpt => ?_, fun {F2} _ {M2} hB2 {R2} {φ2} hsp2 hdef2 hnz2 hpt_st => ?_⟩
      · have h1 := (hsp_fuel.2 K hK hbnd (Fin.cons x₀ a)).1 stSpec hstSpec hpt
        exact ⟨h1.1, h1.2.1⟩
      · obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB'' hB2; cases hinst; cases hM
        have hsp_f : TowerSpec engM hK (TowerWF.free hB'') (Fin.cons x₀ a) _ _ := TowerSpec.free hsp2
        have hdef_f : TowerDefinedAt engM hK (.free br.2.1) (Fin.cons x₀ a) := hdef2
        have hanc_ex : ∀ anc ∈ ([⟨.free br.1, .free br.2.1, br.2.2.map (br.2.1.liftFree eng.K₀)⟩] :
            List (Σ s_a : TowerShape (n + 1), BaseTower α₀ s_a × List (s_a.Elem α₀))),
            ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
              (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
              TowerSpec engM hK hB_a (Fin.cons x₀ a) R_a φ_a ∧
              ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 (Fin.cons x₀ a) u ∧
                ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
          intro anc hanc
          rcases List.mem_singleton.mp hanc with rfl
          refine ⟨RatFunc F'', inferInstance, ratFuncModel M'', TowerWF.free hB'', _, _, hsp_f, fun u hu => ?_⟩
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hv_def, hv_R, hv_ne⟩ := hnz2 v hv
          have hl_R : (ratFuncModel M'').toF (br.2.1.liftFree eng.K₀ v) ∈ ratFuncSpecSubring φ2 x₀ :=
            (liftFree_toF hB'' v (hnz_v v hv).1).symm ▸ (ratFuncSpecHom_C φ2 x₀ hv_R).1
          have hl_eq := liftFree_spec_eq hsp2 x₀ v (hnz_v v hv).1 hv_R hl_R
          refine ⟨⟨fun c hc => ?_, fun c hc => ?_, fun F3 _ M3 hB3 R3 φ3 hsp3 => ?_⟩, hl_R, hl_eq.symm ▸ hv_ne⟩
          · simp only [BaseTower.liftFree, rfC, polyC] at hc
            split_ifs at hc
            · cases hc
            · rcases List.mem_singleton.mp hc with rfl; exact hv_def
          · simp only [BaseTower.liftFree, rfC, polyOne, List.mem_singleton] at hc
            subst hc; exact (zero_one_elemDefinedAt hsp2).2
          · obtain ⟨rfl, hinst3, hM3⟩ := TowerWF.det hB'' hB3; cases hinst3; cases hM3
            obtain ⟨rfl, hφ3⟩ := TowerSpec.det hsp2 hsp3; subst hφ3
            refine ⟨fun j => ?_, ?_⟩
            · change (M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j ∈ R2
              rw [M''.polyToF_one, Polynomial.coeff_one]; split_ifs <;> simp [R2.one_mem, R2.zero_mem]
            · have hp1 : M''.polyToF (polyOne (br.2.1.field eng.K₀)) = 1 := M''.polyToF_one
              have h1 : ∀ (hR1 : ∀ j, (M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j ∈ R2),
                  polyMapSubring φ2 (M''.polyToF (polyOne (br.2.1.field eng.K₀))) hR1 = 1 := by
                intro hR1; ext j
                rw [polyMapSubring_coeff]
                have hc : (M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j = if j = 0 then 1 else 0 := by
                  rw [hp1, Polynomial.coeff_one]
                rw [Polynomial.coeff_one]
                split_ifs with hj
                · have hs : (⟨(M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j, hR1 j⟩ : R2) = 1 :=
                    Subtype.ext (by change (M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j = 1; rw [hc]; simp [hj])
                  rw [hs, map_one]
                · have hs : (⟨(M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j, hR1 j⟩ : R2) = 0 :=
                    Subtype.ext (by change (M''.polyToF (polyOne (br.2.1.field eng.K₀))).coeff j = 0; rw [hc]; simp [hj])
                  rw [hs, map_zero]
              exact Eq.ndrec (motive := fun q => q.eval x₀ ≠ 0)
                (by rw [Polynomial.eval_one]; exact one_ne_zero) (h1 _).symm
        exact (hsp_fuel.2 K hK hbnd (Fin.cons x₀ a)).2 ⟨_, _, hsp_f, hdef_f⟩ hanc_ex hpt_st
  let P_lo : TowerStrat α₀ n → (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop :=
    fun S' K _ _ _ hK a =>
      ∃ (b : s'.Elem α₀) (_ : b ∈ badList)
        (br : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))
        (_ : br ∈ (restrictBaseTowerZero eng B' b).2)
        (stSpec : TowerStratum α₀ (n + 1))
        (_ : stSpec ∈ (specializeStratum eng (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) st).2),
        S' = elimRec stSpec ∧
        ∃ x₀ : K, stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
          TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a) ∧ stSpec.Holds engM hK (Fin.cons x₀ a)
  refine ⟨P_lo, fun S' hS' => ?_, fun K _ _ bound hK hres_le a x₀ hpt_st hdef_st hholds_st {R'} {φ'} hsp' b hb hb_def ⟨hb_R, hb_0⟩ => ?_⟩
  · rw [concatWithH_mem] at hS'
    obtain ⟨p, hp_mem, hS'_in⟩ := hS'
    have hp_le := concatWithH_height_le' _ p hp_mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp_mem
    rw [concatWithH_mem] at hS'_in
    obtain ⟨q, hq_mem, hS'_in2⟩ := hS'_in
    have hq_le := concatWithH_height_le' _ q hq_mem
    obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hq_mem
    obtain ⟨stSpec, hstSpec, rfl⟩ := List.mem_map.mp hS'_in2
    have hsp_br := hbr_spec b hb br hbr
    have hmod := (hsp_br.1 stSpec hstSpec).2.2.2
    refine ⟨hmod.1, fun K _ _ bound hK hth a => ⟨(hmod.2 K hK hth a).1, fun st' hst' hpt' => ⟨?_, ?_⟩⟩⟩
    · rintro ⟨b2, hb2, br2, hbr2, stSpec2, hstSpec2, heqS, hex2⟩
      have hmod2 := ((hbr_spec b2 hb2 br2 hbr2).1 stSpec2 hstSpec2).2.2.2
      rw [← heqS] at hmod2
      exact ((hmod2.2 K hK hth a).2 st' hst' hpt').1 hex2
    · intro hholds' hres_le
      obtain ⟨x₀, hpt_sp, hholds_sp⟩ := ((hmod.2 K hK hth a).2 st' hst' hpt').2 hholds'
      have hbnd : max (restrictBaseTowerZero eng B' b).1
          (specializeStratum eng (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) st).1 ≤ bound :=
        max_le (le_trans (le_max_left _ _) (le_trans hp_le hres_le))
          (le_trans hq_le (le_trans (le_max_right _ _) (le_trans hp_le hres_le)))
      obtain ⟨hpt_orig, hiff_orig⟩ := (hsp_br.2 K hK hbnd a x₀).1 stSpec hstSpec hpt_sp
      exact ⟨x₀, hpt_orig, hiff_orig.mp hholds_sp⟩
  · have hrec_sp := restrictBaseTowerZero_spec engM n B' hB' b (hbad_v b hb).1
    have hp_mem : (max (restrictBaseTowerZero eng B' b).1
        (concatWithH ((restrictBaseTowerZero eng B' b).2.map fun ⟨_, B'', nz''⟩ =>
          let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
          (hSp, spSts.map elimRec))).1,
        (concatWithH ((restrictBaseTowerZero eng B' b).2.map fun ⟨_, B'', nz''⟩ =>
          let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
          (hSp, spSts.map elimRec))).2) ∈
        badList.map (fun b =>
          let (hR, recBs) := restrictBaseTowerZero eng B' b
          let (hS, sStrats) := concatWithH <| recBs.map fun ⟨_, B'', nz''⟩ =>
            let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
            (hSp, spSts.map elimRec)
          (max hR hS, sStrats)) := List.mem_map.mpr ⟨b, hb, rfl⟩
    have hp_le := concatWithH_height_le' _ _ hp_mem
    have hR_le : (restrictBaseTowerZero eng B' b).1 ≤ bound := le_trans (le_max_left _ _) (le_trans hp_le hres_le)
    obtain ⟨br, hbr, F'', _, M'', hB'', R'', φ'', hsp'', hdef'', hnz''⟩ :=
      (hrec_sp.2 K bound hK hR_le a).2 hsp' hdef_st hb_def ⟨hb_R, hb_0⟩
    have hq_mem : ((specializeStratum eng (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) st).1,
        (specializeStratum eng (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) st).2.map elimRec) ∈
        (restrictBaseTowerZero eng B' b).2.map (fun ⟨_, B'', nz''⟩ =>
          let (hSp, spSts) := specializeStratum eng (.free B'') (nz''.map (B''.liftFree eng.K₀)) st
          (hSp, spSts.map elimRec)) := List.mem_map.mpr ⟨br, hbr, rfl⟩
    have hq_le := concatWithH_height_le' _ _ hq_mem
    have hbnd : max (restrictBaseTowerZero eng B' b).1
        (specializeStratum eng (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) st).1 ≤ bound :=
      max_le hR_le (le_trans hq_le (le_trans (le_max_right _ _) (le_trans hp_le hres_le)))
    obtain ⟨stSpec, hstSpec, hpt_sp, hdef_sp⟩ :=
      (hbr_spec b hb br hbr).2 K hK hbnd a x₀ |>.2 hB'' hsp'' hdef'' hnz'' hpt_st
    have hholds_sp : stSpec.Holds engM hK (Fin.cons x₀ a) :=
      ((hbr_spec b hb br hbr).2 K hK hbnd a x₀ |>.1 stSpec hstSpec hpt_sp).2.mpr hholds_st
    have hS'_mem : elimRec stSpec ∈ res.2 :=
      concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, List.mem_map_of_mem hstSpec⟩⟩
    exact ⟨elimRec stSpec, hS'_mem, b, hb, br, hbr, stSpec, hstSpec, rfl, x₀, hpt_sp, hdef_sp, hholds_sp⟩

set_option maxHeartbeats 1600000 in
/-- Bad-locus helper for `.alg` strata (`elimExAlgBadBranchFuel`). -/
private lemma elimExAlgBadBranchFuel_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
    (hB' : TowerWF M₀ B' F' M')
    {g : Poly (s'.Elem α₀)} (hg_v : M'.PolyValid g) (hg_mon : (M'.polyToF g).Monic)
    [hFactG : Fact (Irreducible (M'.polyToF g))] (hg_sep : (M'.polyToF g).Separable) (e_old : ℕ)
    {nonzeros : List (Poly (s'.Elem α₀))}
    {coverPoly : Poly (Poly (s'.Elem α₀))}
    {galElems : List (Poly (Poly (s'.Elem α₀)))}
    {con : List Bool}
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con)
      (AdjoinRoot (M'.polyToF g)) (M'.extFieldModel g hg_v))
    (hcov : CoverDefinedOfNZ engM
      (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con))
    (elimRec : TowerStratum α₀ (n + 1) → TowerStrat α₀ n) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con
    ∀ (subFuel : ℕ) {s'' : TowerShape n} (B'' : BaseTower α₀ s'')
      {F'' : Type} [Field F''] {M'' : CompFieldModel (B''.field eng.K₀) F''}
      (hB'' : TowerWF M₀ B'' F'' M'')
      (ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)))
      (hanc_wf : AncestorsWF M₀ ancestors)
      (hdim_sub : s''.dim < subFuel) (hdim_lt : s''.dim < s'.dim) (bound0 : ℕ)
      (hsubGen : ∀ {Ω : Type} [Field Ω]
        (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_d : Subring F''} {φ_d : R_d →+* Ω},
        TowerGenSpec eng.charP ι₀ hB'' a R_d φ_d →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R' : Subring F') (φ' : R' →+* Ω), TowerGenSpec eng.charP ι₀ hB' a R' φ')
      (hsubPt : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        bound0 ≤ bound →
        ∀ {a : Fin n → K} {R_d : Subring F''} {φ_d : R_d →+* K},
        TowerSpec engM hK hB'' a R_d φ_d →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
            TowerSpec engM hK hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R' : Subring F') (φ' : R' →+* K), TowerSpec engM hK hB' a R' φ'),
      let res := elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel B'' ancestors
      (∀ S' ∈ res.2, ∃ stSpec : TowerStratum α₀ (n + 1),
        S' = elimRec stSpec ∧ TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
        stSpec.shape.dim < s'.dim ∧
        ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
          max bound0 res.1 ≤ bound → ∀ (a : Fin n → K) (x₀ : K),
            stSpec.PointOn engM hK (Fin.cons x₀ a) →
            st.PointOn engM hK (Fin.cons x₀ a) ∧
              (stSpec.Holds engM hK (Fin.cons x₀ a) ↔ st.Holds engM hK (Fin.cons x₀ a))) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max bound0 res.1 ≤ bound → ∀ (a : Fin n → K) (x₀ : K),
          st.PointOn engM hK (Fin.cons x₀ a) →
          TowerDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) →
          st.Holds engM hK (Fin.cons x₀ a) →
          (∃ (R_d : Subring F'') (φ_d : R_d →+* K),
            TowerSpec engM hK hB'' a R_d φ_d ∧ TowerDefinedAt engM hK B'' a) →
          (∀ anc ∈ ancestors,
            ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
              (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
              TowerSpec engM hK hB_a a R_a φ_a ∧
              ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
          ∃ S' ∈ res.2, ∃ stSpec : TowerStratum α₀ (n + 1),
            S' = elimRec stSpec ∧ TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
            stSpec.shape.dim < s'.dim ∧
            stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
            TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a) ∧
            stSpec.Holds engM hK (Fin.cons x₀ a)) := by
  intro st subFuel
  induction subFuel with
  | zero => intro _ _ _ _ _ _ _ _ hdim; omega
  | succ subFuel ih =>
      intro s'' B'' F'' _ M'' hB'' ancestors hanc_wf hdim_sub hdim_lt bound0 hsubGen hsubPt
      dsimp only [elimExAlgBadBranchFuel]
      let K'' := B''.field eng.K₀
      let vars'' := B'.varsForSrc eng.K₀ eng.charP B''
      let M_exp := if eng.charP == 0 then 0 else B''.maxFrobPow
      have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
      cases hgev : evalPolyInTower eng.K₀ B'' vars'' g with
      | none =>
          refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hbnd a x₀ _ hdef_st _ ⟨R_d, φ_d, hsp_d, _⟩ hanc_pt => ?_⟩
          have hb0 : bound0 ≤ bound := le_trans (le_max_left _ _) hbnd
          have hanc_for_sub : ∀ anc ∈ ancestors,
              ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                TowerSpec engM hK hB_a a R_a φ_a →
                ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                  ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
            intro anc hanc F_a _ M_a hB_a R_a φ_a hsp_a
            obtain ⟨F_a', _, M_a', hB_a', R_a', φ_a', hsp_a', hnz_a'⟩ := hanc_pt anc hanc
            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_a' hB_a; cases hinst; cases hM
            obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp_a' hsp_a; subst hφ; exact hnz_a'
          obtain ⟨R', φ', hsp'⟩ := hsubPt hK hb0 hsp_d hanc_for_sub
          obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec B' hsp_d
          obtain ⟨_, _, hsome, _⟩ := evalPolyInTower_defined_some hsp_d M_exp hM0 hsp'
            hlen_v hvars_sp g hg_v hdef_st.2
          rw [hgev] at hsome; cases hsome
      | some gPair =>
          rcases gPair with ⟨gD, dg⟩
          cases hancEv : evalAncestorsNZ eng B'' ancestors with
          | none =>
              refine ⟨fun _ h => by simp at h, fun K _ _ bound hK _ a x₀ _ _ _ ⟨R_d, φ_d, hsp_d, _⟩ hanc_pt => ?_⟩
              obtain ⟨_, _, hsome, _, _⟩ := evalAncestorsNZ_defined_some hsp_d ancestors hanc_wf hanc_pt
              rw [hancEv] at hsome; cases hsome
          | some ancPair =>
              rcases ancPair with ⟨ancD, dAnc⟩
              by_cases hbad0 : (ancD.any (B''.field eng.K₀).isZero || polyIsZero (B''.field eng.K₀) gD) = true
              · simp only [hbad0, ↓reduceIte]
                refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hbnd a x₀ _ hdef_st _ ⟨R_d, φ_d, hsp_d, _⟩ hanc_pt => ?_⟩
                obtain ⟨ancD', dAnc', hsomeA, hancD_nz, _⟩ := evalAncestorsNZ_defined_some hsp_d ancestors hanc_wf hanc_pt
                rw [hancEv] at hsomeA; cases hsomeA
                have hanc_v := (evalAncestorsNZ_valid_wf hB'' hanc_wf hancEv).1
                have hanc_false : ancD.any (B''.field eng.K₀).isZero = false := by
                  rw [List.any_eq_false]; intro y hy h0
                  have hy0 : M''.toF y = 0 := (M''.isZero_iff (hanc_v y hy)).mp h0
                  obtain ⟨hy_R, hy_ne⟩ := hancD_nz y hy
                  exact hy_ne (by rw [show (⟨M''.toF y, hy_R⟩ : R_d) = 0 from Subtype.ext hy0, map_zero])
                have hgD_z : polyIsZero (B''.field eng.K₀) gD = true := by simpa [hanc_false] using hbad0
                have hb0 : bound0 ≤ bound := le_trans (le_max_left _ _) hbnd
                have hanc_for_sub : ∀ anc ∈ ancestors,
                    ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                      {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                      TowerSpec engM hK hB_a a R_a φ_a →
                      ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                        ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
                  intro anc hanc F_a _ M_a hB_a R_a φ_a hsp_a
                  obtain ⟨F_a', _, M_a', hB_a', R_a', φ_a', hsp_a', hnz_a'⟩ := hanc_pt anc hanc
                  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_a' hB_a; cases hinst; cases hM
                  obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp_a' hsp_a; subst hφ; exact hnz_a'
                obtain ⟨R', φ', hsp'⟩ := hsubPt hK hb0 hsp_d hanc_for_sub
                obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec B' hsp_d
                obtain ⟨gD', dg', hsomeG, hdg_nz⟩ := evalPolyInTower_defined_some hsp_d M_exp hM0 hsp'
                  hlen_v hvars_sp g hg_v hdef_st.2
                rw [hgev] at hsomeG; cases hsomeG
                have hgs := evalPolyInTower_sound hsp_d M_exp hM0 hsp' hlen_v hvars_sp g hg_v gD dg hgev
                obtain ⟨hgD_R, hg_R, hgD_eq⟩ := hgs.2.2.2 hdg_nz hdef_st.2
                have hgD_0 : M''.polyToF gD = 0 := (M''.polyIsZero_iff hgs.1).mp hgD_z
                have hmap0 : polyMapSubring φ_d (M''.polyToF gD) hgD_R = 0 := by
                  ext j; rw [polyMapSubring_coeff, Polynomial.coeff_zero]
                  have : (⟨(M''.polyToF gD).coeff j, hgD_R j⟩ : R_d) = 0 :=
                    Subtype.ext (by change (M''.polyToF gD).coeff j = 0; rw [hgD_0, Polynomial.coeff_zero])
                  rw [this, map_zero]
                have hmon_nz := (polyMapSubring_monic ((frobPowHom (engM.charP_K hK) M_exp).comp φ') hg_R hg_mon).1.ne_zero
                exact False.elim (hmon_nz (hgD_eq.symm.trans hmap0))
              · have hbad0_f : (ancD.any (B''.field eng.K₀).isZero || polyIsZero (B''.field eng.K₀) gD) = false :=
                  Bool.eq_false_iff.mpr hbad0
                simp only [hbad0_f, Bool.false_eq_true, ↓reduceIte]
                have hanc_false : ancD.any K''.isZero = false := by simp only [Bool.or_eq_false_iff] at hbad0_f; exact hbad0_f.1
                have hgD_ne_b : polyIsZero K'' gD = false := by simp only [Bool.or_eq_false_iff] at hbad0_f; exact hbad0_f.2
                have hgD_wf := evalPolyInTower_valid_wf hB'' hB' (varsForSrc_valid eng.charP B' hB'') hg_v hgev
                have hancD_wf := evalAncestorsNZ_valid_wf hB'' hanc_wf hancEv
                have hgD_nz : M''.polyToF gD ≠ 0 := (M''.polyIsZero_iff hgD_wf.1).not.mp (by rw [hgD_ne_b]; decide)
                let facs := sepDecompTower eng B'' gD
                let coreNZ := ancD ++ dg ++ dAnc
                let facDens := (facs.flatMap (fun (g', _) => polyDenoms eng.K₀ B'' g') ++
                  polyDenoms eng.K₀ B'' gD ++
                  coreNZ.flatMap (elemDenoms eng.K₀ B'')).filter fun d => !K''.isZero d
                let hHere := max (max (towerHeight eng.elemHeight B'') (max (polyHeightTower eng.elemHeight g) (polyHeightTower eng.elemHeight gD)))
                  (max (max (listHeightTower eng.elemHeight facDens) (ancestorsHeight eng.elemHeight ancestors))
                    (max (listHeightTower eng.elemHeight coreNZ)
                      (facs.foldl (fun acc (g', _) => max acc (polyHeightTower eng.elemHeight g')) 1)))
                have hsep := sepDecompTower_spec engM hB'' hgD_wf.1 hgD_nz
                have hcoreNZ_v : ∀ u ∈ coreNZ, M''.valid u := by
                  intro u hu; simp only [coreNZ, List.mem_append] at hu
                  rcases hu with (h1 | h2) | h3
                  · exact hancD_wf.1 u h1
                  · exact (hgD_wf.2 u h2).1
                  · exact (hancD_wf.2 u h3).1
                have hfacDens_v : ∀ d ∈ facDens, M''.valid d ∧ M''.toF d ≠ 0 := by
                  intro d hd
                  obtain ⟨hd1, hd_nz⟩ := List.mem_filter.mp hd
                  have hdv : M''.valid d := by
                    simp only [List.mem_append, List.mem_flatMap, polyDenoms] at hd1
                    rcases hd1 with (⟨ge, hge, c, hc, hcd⟩ | ⟨c, hc, hcd⟩) | ⟨u, hu, hcd⟩
                    · exact (elemDenoms_valid hB'' c ((hsep.1 ge hge).1 c hc) d hcd).1
                    · exact (elemDenoms_valid hB'' c (hgD_wf.1 c hc) d hcd).1
                    · exact (elemDenoms_valid hB'' u (hcoreNZ_v u hu) d hcd).1
                  exact ⟨hdv, (M''.isZero_iff hdv).not.mp (by simpa using hd_nz)⟩
                -- Helper: for each `(g', fpow) ∈ facs`, `specializeStratum` satisfies `specializeStratumFuel_spec`:
                have hfac_sp : ∀ ge ∈ facs,
                    let sp := specializeStratum eng (.alg B'' ge.1 (e_old + M_exp + ge.2))
                      ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st
                    (∀ stSpec ∈ sp.2, TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
                      stSpec.shape.dim < s'.dim) ∧
                    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                      max (max bound0 hHere) sp.1 ≤ bound → ∀ (a : Fin n → K) (x₀ : K),
                        (∀ stSpec ∈ sp.2, stSpec.PointOn engM hK (Fin.cons x₀ a) →
                          st.PointOn engM hK (Fin.cons x₀ a) ∧
                            (stSpec.Holds engM hK (Fin.cons x₀ a) ↔ st.Holds engM hK (Fin.cons x₀ a))) ∧
                        (∀ {R_d : Subring F''} {φ_d : R_d →+* K},
                          TowerSpec engM hK hB'' a R_d φ_d →
                          TowerDefinedAt engM hK B'' a →
                          (∀ c ∈ ge.1, ElemDefinedAt engM hK B'' a c) →
                          (∀ hg'_R : ∀ j, (M''.polyToF ge.1).coeff j ∈ R_d,
                            (polyMapSubring φ_d (M''.polyToF ge.1) hg'_R).eval
                              (frobPowK eng.charP (e_old + M_exp + ge.2) x₀) = 0) →
                          (∀ u ∈ facDens ++ coreNZ, ElemDefinedAt engM hK B'' a u ∧
                            ∃ hu : M''.toF u ∈ R_d, φ_d ⟨M''.toF u, hu⟩ ≠ 0) →
                          st.PointOn engM hK (Fin.cons x₀ a) →
                          ∃ stSpec ∈ sp.2, stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
                            TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a))) := by
                  intro ge hge
                  obtain ⟨hg'_v, hg'_mon, hg'_irred, hg'_sep⟩ := hsep.1 ge hge
                  haveI : Fact (Irreducible (M''.polyToF ge.1)) := ⟨hg'_irred⟩
                  have hB_alg : TowerWF M₀ (.alg B'' ge.1 (e_old + M_exp + ge.2))
                      (AdjoinRoot (M''.polyToF ge.1)) (M''.extFieldModel ge.1 hg'_v) :=
                    TowerWF.alg hB'' hg'_v hg'_mon hg'_irred hg'_sep (e_old + M_exp + ge.2)
                  have hanc_alg_wf : AncestorsWF M₀
                      [⟨.alg s'', .alg B'' ge.1 (e_old + M_exp + ge.2),
                        (facDens ++ coreNZ).map (B''.liftAlg eng.K₀)⟩] := by
                    intro anc hanc
                    rcases List.mem_singleton.mp hanc with rfl
                    refine ⟨AdjoinRoot (M''.polyToF ge.1), inferInstance, M''.extFieldModel ge.1 hg'_v,
                      hB_alg, fun u hu => ?_⟩
                    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
                    rcases List.mem_append.mp hv with hv1 | hv2
                    · exact liftAlg_valid hB'' hg'_v hg'_irred v (hfacDens_v v hv1).1
                    · exact liftAlg_valid hB'' hg'_v hg'_irred v (hcoreNZ_v v hv2)
                  have hsp_f := specializeStratumFuel_spec engM hF₀_frob st hwf hcov
                    ((TowerShape.alg s'').dim + 1) (.alg B'' ge.1 (e_old + M_exp + ge.2)) hB_alg
                    [⟨.alg s'', .alg B'' ge.1 (e_old + M_exp + ge.2),
                      (facDens ++ coreNZ).map (B''.liftAlg eng.K₀)⟩] hanc_alg_wf
                    (Nat.lt_succ_self _) (max bound0 hHere)
                    (fun {Ω} _ hchar {ι₀} {p} {R_d} {φ_d} hsp_d hanc_nz => by
                      obtain ⟨R_b, φ_b, hg'_R, hroot_g', hsp_b, _, _⟩ :=
                        towerGenSpec_alg_inv (hB' := hB'') (hg_mon := hg'_mon) (hg_irred := hg'_irred) (hg_sep := hg'_sep) hsp_d
                      have hnz_b : ∀ u ∈ facDens ++ coreNZ, ∃ hu : M''.toF u ∈ R_b, φ_b ⟨M''.toF u, hu⟩ ≠ 0 := by
                        intro u hu
                        obtain ⟨hmem_l, hne_l⟩ := hanc_nz _ (List.mem_singleton_self _)
                          (TowerGenSpec.alg (hg_mon := hg'_mon) (hg_irred := hg'_irred) (hg_sep := hg'_sep) hsp_b hg'_R hroot_g')
                          (B''.liftAlg eng.K₀ u) (List.mem_map_of_mem hu)
                        have hu_v : M''.valid u := by
                          rcases List.mem_append.mp hu with h1 | h2
                          · exact (hfacDens_v u h1).1
                          · exact hcoreNZ_v u h2
                        have htoF := liftAlg_toF hB'' hg'_v u hu_v
                        let ψ_l := adjoinRootSpecHom φ_b hg'_mon hg'_R hroot_g'
                        have hof_mem : AdjoinRoot.of (M''.polyToF ge.1) (M''.toF u) ∈ specLocSubring ψ_l := htoF ▸ hmem_l
                        have hof_ne : specLocHom ψ_l ⟨AdjoinRoot.of (M''.polyToF ge.1) (M''.toF u), hof_mem⟩ ≠ 0 := by
                          have hs : (⟨AdjoinRoot.of (M''.polyToF ge.1) (M''.toF u), hof_mem⟩ : specLocSubring ψ_l) = ⟨_, hmem_l⟩ :=
                            Subtype.ext htoF.symm
                          rw [hs]; exact hne_l
                        exact adjoinRootSpecSubring_of_extract φ_b hsp_b.inv_mem hg'_mon hg'_R hroot_g' hof_mem hof_ne
                      have hanc_gen := evalAncestorsNZ_genSound hF₀_frob hB'' hchar hsp_b ancestors ancD dAnc
                        hanc_wf hancEv
                        (fun u hu => hnz_b u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hu))))
                        (fun d hd => hnz_b d (List.mem_append_right _ (List.mem_append_right _ hd)))
                      obtain ⟨R', φ', hsp'⟩ := hsubGen hchar hsp_b hanc_gen
                      obtain ⟨R_sh, φ_sh, hsp_sh, hR_sh_sub, hφ_sh_eq⟩ :=
                        hsp'.comp_frobPowK hchar hF₀_frob M_exp
                      obtain ⟨hlen_v, hval_v, hvars_eq⟩ := varsForSrc_genSpec B' hsp_b
                      obtain ⟨hg_R_sh, hgD_R_b, hg_eq_b⟩ := evalPolyInTower_genSound hsp_b hsp_sh
                        vars'' hlen_v hval_v hvars_eq g gD dg hg_v hgev
                        (fun d hd => hnz_b d (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hd))))
                      have hgD_root : (polyMapSubring φ_b (M''.polyToF gD) hgD_R_b).eval
                          (frobPowK eng.charP (e_old + M_exp) (p 0)) = 0 := by
                        obtain ⟨Q, hQ⟩ := hsep.2.1 ge hge
                        let pExp : ℕ := if eng.charP = 0 then 1 else eng.charP ^ ge.2
                        have hpExp_pos : 0 < pExp := by
                          dsimp only [pExp]; rcases hchar with h0 | ⟨hp, _⟩
                          · simp [h0]
                          · simp [hp.ne_zero, pow_pos hp.pos]
                        have hcomp_mon : ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)).Monic :=
                          hg'_mon.comp (Polynomial.monic_X_pow pExp) (by rw [Polynomial.natDegree_X_pow]; exact hpExp_pos.ne')
                        have hcomp_R : ∀ j, ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)).coeff j ∈ R_b := by
                          have heq : (M''.polyToF ge.1).comp (Polynomial.X ^ pExp) =
                              ((polyLiftSubring (M''.polyToF ge.1) hg'_R).comp (Polynomial.X ^ pExp)).map R_b.subtype := by
                            rw [Polynomial.map_comp, polyLiftSubring_map_subtype, Polynomial.map_pow, Polynomial.map_X]
                          intro j; rw [heq, Polynomial.coeff_map]; exact (((polyLiftSubring _ hg'_R).comp _).coeff j).2
                        have hcomp_mon_R : (polyLiftSubring _ hcomp_R).Monic := by
                          rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply Subtype.ext
                          have hdeg : (polyLiftSubring _ hcomp_R).natDegree = ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)).natDegree := by
                            have := Polynomial.natDegree_map_eq_of_injective R_b.subtype_injective (polyLiftSubring _ hcomp_R)
                            rw [polyLiftSubring_map_subtype] at this; exact this.symm
                          rw [hdeg, polyLiftSubring_coeff]; exact hcomp_mon.leadingCoeff
                        have hQ_R : ∀ j, Q.coeff j ∈ R_b := by
                          have hQ_eq : Q = ((polyLiftSubring (M''.polyToF gD) hgD_R_b) /ₘ (polyLiftSubring _ hcomp_R)).map R_b.subtype := by
                            rw [Polynomial.map_divByMonic _ hcomp_mon_R, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
                                hQ, Polynomial.mul_divByMonic_cancel_left _ hcomp_mon]
                          intro j; rw [hQ_eq, Polynomial.coeff_map]; exact (((polyLiftSubring _ hgD_R_b) /ₘ _).coeff j).2
                        have hgD_mul : polyMapSubring φ_b (M''.polyToF gD) hgD_R_b =
                            polyMapSubring φ_b ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)) hcomp_R *
                              polyMapSubring φ_b Q hQ_R := by
                          rw [← polyMapSubring_mul φ_b hcomp_R hQ_R]
                          ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
                          exact Subtype.ext (congrArg (fun q => q.coeff j) hQ)
                        have hcomp_map : polyMapSubring φ_b ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)) hcomp_R =
                            (polyMapSubring φ_b (M''.polyToF ge.1) hg'_R).comp (Polynomial.X ^ pExp) := by
                          have hl : polyLiftSubring _ hcomp_R = (polyLiftSubring _ hg'_R).comp (Polynomial.X ^ pExp) := by
                            apply Polynomial.map_injective R_b.subtype Subtype.val_injective
                            rw [polyLiftSubring_map_subtype, Polynomial.map_comp, polyLiftSubring_map_subtype,
                                Polynomial.map_pow, Polynomial.map_X]
                          unfold polyMapSubring; rw [hl, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
                        rw [hgD_mul, Polynomial.eval_mul, hcomp_map, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
                        have hpow_eq : (frobPowK eng.charP (e_old + M_exp) (p 0)) ^ pExp =
                            frobPowK eng.charP (e_old + M_exp + ge.2) (p 0) := by
                          have h1 : (frobPowK eng.charP (e_old + M_exp) (p 0)) ^ pExp =
                              frobPowK eng.charP ge.2 (frobPowK eng.charP (e_old + M_exp) (p 0)) := by
                            dsimp only [pExp, frobPowK]; split_ifs <;> simp
                          rw [h1, frobPowK_add' hchar, add_comm]
                        rw [hpow_eq, hroot_g', zero_mul]
                      have hg_R' : ∀ j, (M'.polyToF g).coeff j ∈ R' := fun j => (hR_sh_sub _).mp (hg_R_sh j)
                      have hg_root' : (polyMapSubring φ' (M'.polyToF g) hg_R').eval (frobPowK eng.charP e_old (p 0)) = 0 := by
                        have h1 : (polyMapSubring φ_sh (M'.polyToF g) hg_R_sh).eval
                            (frobPowK eng.charP (e_old + M_exp) (p 0)) = 0 := by
                          rw [hg_eq_b]; exact hgD_root
                        have h2 : polyMapSubring φ_sh (M'.polyToF g) hg_R_sh =
                            polyMapSubring ((frobPowHom hchar M_exp).comp φ') (M'.polyToF g) hg_R' := by
                          ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
                          exact (hφ_sh_eq (hg_R' j)).choose_spec.trans (frobPowHom_apply hchar M_exp _).symm
                        rw [h2, show e_old + M_exp = M_exp + e_old by omega, ← frobPowK_add' hchar,
                            polyMapSubring_frobPow_eval_eq φ' hchar M_exp _ hg_R'] at h1
                        exact (frobPowK_eq_zero_iff hchar M_exp _).mp h1
                      have hts : TowerGenSpec eng.charP ι₀ hwf.towerWF p _ _ :=
                        TowerGenSpec.alg (hg_mon := hg_mon) (hg_irred := hFactG.out) (hg_sep := hg_sep) hsp' hg_R' hg_root'
                      exact ⟨_, _, hts⟩)
                    (fun {K} _ _ {bound} hK hbnd {p} {R_d} {φ_d} hsp_d hanc_nz => by
                      obtain ⟨R_b, φ_b, hsp_b, hg'_R, hroot_g'⟩ :=
                        towerSpec_alg_inv (hB' := hB'') (hg_mon := hg'_mon) (hg_irred := hg'_irred) (hg_sep := hg'_sep) hsp_d
                      have hnz_b : ∀ u ∈ facDens ++ coreNZ, ElemDefinedAt engM hK B'' (p ∘ Fin.succ) u ∧
                          ∃ hu : M''.toF u ∈ R_b, φ_b ⟨M''.toF u, hu⟩ ≠ 0 := by
                        intro u hu
                        obtain ⟨hdef_l, hmem_l, hne_l⟩ := hanc_nz _ (List.mem_singleton_self _)
                          (TowerSpec.alg (hg_mon := hg'_mon) (hg_irred := hg'_irred) (hg_sep := hg'_sep) hsp_b hg'_R hroot_g')
                          (B''.liftAlg eng.K₀ u) (List.mem_map_of_mem hu)
                        have hu_v : M''.valid u := by
                          rcases List.mem_append.mp hu with h1 | h2
                          · exact (hfacDens_v u h1).1
                          · exact hcoreNZ_v u h2
                        have htoF := liftAlg_toF hB'' hg'_v u hu_v
                        let ψ_l := adjoinRootSpecHom φ_b hg'_mon hg'_R hroot_g'
                        have hof_mem : AdjoinRoot.of (M''.polyToF ge.1) (M''.toF u) ∈ specLocSubring ψ_l := htoF ▸ hmem_l
                        have hof_ne : specLocHom ψ_l ⟨AdjoinRoot.of (M''.polyToF ge.1) (M''.toF u), hof_mem⟩ ≠ 0 := by
                          have hs : (⟨AdjoinRoot.of (M''.polyToF ge.1) (M''.toF u), hof_mem⟩ : specLocSubring ψ_l) = ⟨_, hmem_l⟩ :=
                            Subtype.ext htoF.symm
                          rw [hs]; exact hne_l
                        have hres := adjoinRootSpecSubring_of_extract φ_b hsp_b.inv_mem hg'_mon hg'_R hroot_g' hof_mem hof_ne
                        have hdef_u : ElemDefinedAt engM hK B'' (p ∘ Fin.succ) u := by
                          have h0 : B''.liftAlg eng.K₀ u = polyC (B''.field eng.K₀) u := rfl
                          by_cases hu0 : (B''.field eng.K₀).isZero u = true
                          · obtain ⟨hu_R, hu_ne⟩ := hres
                            exact absurd ((M''.isZero_iff hu_v).mp hu0) fun hz =>
                              hu_ne (by
                                have hs : (⟨M''.toF u, hu_R⟩ : R_b) = 0 := Subtype.ext hz
                                rw [hs, map_zero])
                          · exact hdef_l u (by simp [h0, polyC, hu0])
                        exact ⟨hdef_u, hres⟩
                      have hanc_h : ∀ anc ∈ ancestors, listHeightTower eng.elemHeight anc.2.2 ≤ bound := by
                        intro anc hanc
                        have h1 : listHeightTower eng.elemHeight anc.2.2 ≤ ancestorsHeight eng.elemHeight ancestors :=
                          (foldl_max_le (fun a : Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀) =>
                            listHeightTower eng.elemHeight a.2.2) ancestors 1).2 anc hanc
                        exact le_trans h1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
                          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbnd))))
                      have hanc_pt_b := evalAncestorsNZ_sound_pt hsp_b ancestors hanc_wf hanc_h hancEv
                        (fun u hu => (hnz_b u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hu)))).2)
                        (fun d hd => (hnz_b d (List.mem_append_right _ (List.mem_append_right _ hd))).2)
                      obtain ⟨R', φ', hsp'⟩ := hsubPt hK (le_trans (le_max_left _ _) hbnd) hsp_b hanc_pt_b
                      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec B' hsp_b
                      have hg_h : ∀ c ∈ g, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                        le_trans (polyHeightTower_spec hc)
                          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbnd))))
                      have hg_def_b : ∀ c ∈ g, ElemDefinedAt engM hK B' (p ∘ Fin.succ) c :=
                        evalPolyInTower_elemDefinedAt hsp_b M_exp hM0 hsp' hlen_v hvars_sp hg_v hg_h hgev
                          (fun d hd => (hnz_b d (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hd)))).2)
                      have hgs_b := evalPolyInTower_sound hsp_b M_exp hM0 hsp' hlen_v hvars_sp g hg_v gD dg hgev
                      obtain ⟨hgD_R_b, hg_R', hg_eq_b⟩ := hgs_b.2.2.2
                        (fun d hd => (hnz_b d (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hd)))).2)
                        hg_def_b
                      have hgD_root : (polyMapSubring φ_b (M''.polyToF gD) hgD_R_b).eval
                          (frobPowK eng.charP (e_old + M_exp) (p 0)) = 0 := by
                        obtain ⟨Q, hQ⟩ := hsep.2.1 ge hge
                        let pExp : ℕ := if eng.charP = 0 then 1 else eng.charP ^ ge.2
                        have hpExp_pos : 0 < pExp := by
                          dsimp only [pExp]; rcases engM.charP_K hK with h0 | ⟨hp, _⟩
                          · simp [h0]
                          · simp [hp.ne_zero, pow_pos hp.pos]
                        have hcomp_mon : ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)).Monic :=
                          hg'_mon.comp (Polynomial.monic_X_pow pExp) (by rw [Polynomial.natDegree_X_pow]; exact hpExp_pos.ne')
                        have hcomp_R : ∀ j, ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)).coeff j ∈ R_b := by
                          have heq : (M''.polyToF ge.1).comp (Polynomial.X ^ pExp) =
                              ((polyLiftSubring (M''.polyToF ge.1) hg'_R).comp (Polynomial.X ^ pExp)).map R_b.subtype := by
                            rw [Polynomial.map_comp, polyLiftSubring_map_subtype, Polynomial.map_pow, Polynomial.map_X]
                          intro j; rw [heq, Polynomial.coeff_map]; exact (((polyLiftSubring _ hg'_R).comp _).coeff j).2
                        have hcomp_mon_R : (polyLiftSubring _ hcomp_R).Monic := by
                          rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply Subtype.ext
                          have hdeg : (polyLiftSubring _ hcomp_R).natDegree = ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)).natDegree := by
                            have := Polynomial.natDegree_map_eq_of_injective R_b.subtype_injective (polyLiftSubring _ hcomp_R)
                            rw [polyLiftSubring_map_subtype] at this; exact this.symm
                          rw [hdeg, polyLiftSubring_coeff]; exact hcomp_mon.leadingCoeff
                        have hQ_R : ∀ j, Q.coeff j ∈ R_b := by
                          have hQ_eq : Q = ((polyLiftSubring (M''.polyToF gD) hgD_R_b) /ₘ (polyLiftSubring _ hcomp_R)).map R_b.subtype := by
                            rw [Polynomial.map_divByMonic _ hcomp_mon_R, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
                                hQ, Polynomial.mul_divByMonic_cancel_left _ hcomp_mon]
                          intro j; rw [hQ_eq, Polynomial.coeff_map]; exact (((polyLiftSubring _ hgD_R_b) /ₘ _).coeff j).2
                        have hgD_mul : polyMapSubring φ_b (M''.polyToF gD) hgD_R_b =
                            polyMapSubring φ_b ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)) hcomp_R *
                              polyMapSubring φ_b Q hQ_R := by
                          rw [← polyMapSubring_mul φ_b hcomp_R hQ_R]
                          ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
                          exact Subtype.ext (congrArg (fun q => q.coeff j) hQ)
                        have hcomp_map : polyMapSubring φ_b ((M''.polyToF ge.1).comp (Polynomial.X ^ pExp)) hcomp_R =
                            (polyMapSubring φ_b (M''.polyToF ge.1) hg'_R).comp (Polynomial.X ^ pExp) := by
                          have hl : polyLiftSubring _ hcomp_R = (polyLiftSubring _ hg'_R).comp (Polynomial.X ^ pExp) := by
                            apply Polynomial.map_injective R_b.subtype Subtype.val_injective
                            rw [polyLiftSubring_map_subtype, Polynomial.map_comp, polyLiftSubring_map_subtype,
                                Polynomial.map_pow, Polynomial.map_X]
                          unfold polyMapSubring; rw [hl, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
                        rw [hgD_mul, Polynomial.eval_mul, hcomp_map, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
                        have hpow_eq : (frobPowK eng.charP (e_old + M_exp) (p 0)) ^ pExp =
                            frobPowK eng.charP (e_old + M_exp + ge.2) (p 0) := by
                          have h1 : (frobPowK eng.charP (e_old + M_exp) (p 0)) ^ pExp =
                              frobPowK eng.charP ge.2 (frobPowK eng.charP (e_old + M_exp) (p 0)) := by
                            dsimp only [pExp, frobPowK]; split_ifs <;> simp
                          rw [h1, frobPowK_add' (engM.charP_K hK), add_comm]
                        rw [hpow_eq, hroot_g', zero_mul]
                      have hg_root' : (polyMapSubring φ' (M'.polyToF g) hg_R').eval (frobPowK eng.charP e_old (p 0)) = 0 := by
                        rw [hg_eq_b, show e_old + M_exp = M_exp + e_old by omega, ← frobPowK_add' (engM.charP_K hK),
                            polyMapSubring_frobPow_eval_eq φ' (engM.charP_K hK) M_exp _ hg_R'] at hgD_root
                        exact (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp hgD_root
                      have hts : TowerSpec engM hK hwf.towerWF p _ _ :=
                        TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hFactG.out) (hg_sep := hg_sep) hsp' hg_R' hg_root'
                      exact ⟨_, _, hts⟩)
                  refine ⟨fun stSpec hstSpec => ?_, fun K _ _ bound hK hbnd a x₀ => ?_⟩
                  · obtain ⟨hwf', hcov', _, hdim_le⟩ := hsp_f.1 stSpec hstSpec
                    have hdim_s : stSpec.shape.dim < s'.dim := lt_of_le_of_lt hdim_le hdim_lt
                    exact ⟨hwf', hcov', hdim_s⟩
                  · refine ⟨fun stSpec hstSpec hpt => ?_, fun {R_d} {φ_d} hsp_d hdef_d hg'_def hroot_g' hnz_all hpt_st => ?_⟩
                    · have h1 := (hsp_f.2 K hK hbnd (Fin.cons x₀ a)).1 stSpec hstSpec hpt
                      exact ⟨h1.1, h1.2.1⟩
                    · have hg'_R := poly_mem_subring_of_defined hsp_d hg'_def
                      have hsp_a : TowerSpec engM hK hB_alg (Fin.cons x₀ a) _ _ :=
                        TowerSpec.alg (hg_mon := hg'_mon) (hg_irred := hg'_irred) (hg_sep := hg'_sep)
                          hsp_d hg'_R (hroot_g' hg'_R)
                      have hdef_a : TowerDefinedAt engM hK (.alg B'' ge.1 (e_old + M_exp + ge.2)) (Fin.cons x₀ a) :=
                        ⟨hdef_d, hg'_def⟩
                      have hanc_ex : ∀ anc ∈ ([⟨.alg s'', .alg B'' ge.1 (e_old + M_exp + ge.2),
                          (facDens ++ coreNZ).map (B''.liftAlg eng.K₀)⟩] :
                          List (Σ s_a : TowerShape (n + 1), BaseTower α₀ s_a × List (s_a.Elem α₀))),
                          ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                            (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                            TowerSpec engM hK hB_a (Fin.cons x₀ a) R_a φ_a ∧
                            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 (Fin.cons x₀ a) u ∧
                              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
                        intro anc hanc
                        rcases List.mem_singleton.mp hanc with rfl
                        refine ⟨AdjoinRoot (M''.polyToF ge.1), inferInstance, M''.extFieldModel ge.1 hg'_v,
                          hB_alg, _, _, hsp_a, fun u hu => ?_⟩
                        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
                        obtain ⟨hv_def, hv_R, hv_ne⟩ := hnz_all v hv
                        have hv_v : M''.valid v := by
                          rcases List.mem_append.mp hv with h1 | h2
                          · exact (hfacDens_v v h1).1
                          · exact hcoreNZ_v v h2
                        obtain ⟨hl_R, hl_eq⟩ := liftAlg_spec_mem_eq hB'' φ_d (hroot_g' hg'_R) v hv_v hv_R
                        refine ⟨fun c hc => ?_, hl_R, hl_eq.symm ▸ hv_ne⟩
                        simp only [BaseTower.liftAlg, polyC] at hc
                        split_ifs at hc
                        · cases hc
                        · rcases List.mem_singleton.mp hc with rfl; exact hv_def
                      exact (hsp_f.2 K hK hbnd (Fin.cons x₀ a)).2 ⟨_, _, hsp_a, hdef_a⟩ hanc_ex hpt_st
                -- Helper: for each `d ∈ facDens` and `br ∈ restrictBaseTowerZero eng B'' d`, `ih` applies!
                have hbad_ih : ∀ d ∈ facDens,
                    ∀ br ∈ (restrictBaseTowerZero eng B'' d).2,
                    let res' := elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel br.2.1 (br :: ancestors)
                    (∀ S' ∈ res'.2, ∃ stSpec : TowerStratum α₀ (n + 1),
                      S' = elimRec stSpec ∧ TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
                      stSpec.shape.dim < s'.dim ∧
                      ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                        max (max bound0 (restrictBaseTowerZero eng B'' d).1) res'.1 ≤ bound →
                        ∀ (a : Fin n → K) (x₀ : K),
                          stSpec.PointOn engM hK (Fin.cons x₀ a) →
                          st.PointOn engM hK (Fin.cons x₀ a) ∧
                            (stSpec.Holds engM hK (Fin.cons x₀ a) ↔ st.Holds engM hK (Fin.cons x₀ a))) ∧
                    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                      max (max bound0 (restrictBaseTowerZero eng B'' d).1) res'.1 ≤ bound →
                      ∀ (a : Fin n → K) (x₀ : K),
                        st.PointOn engM hK (Fin.cons x₀ a) →
                        TowerDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) →
                        st.Holds engM hK (Fin.cons x₀ a) →
                        (∃ (F''' : Type) (_ : Field F''') (M''' : CompFieldModel (br.2.1.field eng.K₀) F''')
                            (hB''' : TowerWF M₀ br.2.1 F''' M''') (R''' : Subring F''') (φ''' : R''' →+* K),
                          TowerSpec engM hK hB''' a R''' φ''' ∧ TowerDefinedAt engM hK br.2.1 a ∧
                          ∀ u ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a u ∧
                            ∃ hu : M'''.toF u ∈ R''', φ''' ⟨M'''.toF u, hu⟩ ≠ 0) →
                        (∀ anc ∈ ancestors,
                          ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                            (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                            TowerSpec engM hK hB_a a R_a φ_a ∧
                            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                        ∃ S' ∈ res'.2, ∃ stSpec : TowerStratum α₀ (n + 1),
                          S' = elimRec stSpec ∧ TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
                          stSpec.shape.dim < s'.dim ∧
                          stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
                          TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a) ∧
                          stSpec.Holds engM hK (Fin.cons x₀ a)) := by
                  intro d hd br hbr
                  have hrec_sp := restrictBaseTowerZero_spec engM n B'' hB'' d (hfacDens_v d hd).1
                  have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n B'' hB'' d (hfacDens_v d hd).1
                  obtain ⟨_, hdim_d, F''', _, M''', hB''', hnz'''⟩ := hrec_sp.1 br hbr
                  have hdim_br : br.1.dim < s''.dim := hdim_d (hfacDens_v d hd).2
                  have hanc_wf' : AncestorsWF M₀ (br :: ancestors) := by
                    intro anc hanc
                    rcases List.mem_cons.mp hanc with rfl | hanc'
                    · exact ⟨F''', inferInstance, M''', hB''', fun u hu => (hnz''' u hu).1⟩
                    · exact hanc_wf anc hanc'
                  have hih := ih br.2.1 hB''' (br :: ancestors) hanc_wf'
                    (by omega) (lt_trans hdim_br hdim_lt) (max bound0 (restrictBaseTowerZero eng B'' d).1)
                    (fun {Ω} _ hchar {ι₀} {a} {R'''} {φ'''} hsp''' hanc_nz => by
                      have hnz_b := hanc_nz br (List.mem_cons_self ..) hsp'''
                      obtain ⟨R_d, φ_d, hsp_d, _⟩ := hrec_gen br hbr hB''' hchar hsp''' hnz_b
                      exact hsubGen hchar hsp_d fun anc hanc => hanc_nz anc (List.mem_cons_of_mem _ hanc))
                    (fun {K} _ _ {bound} hK hbnd {a} {R'''} {φ'''} hsp''' hanc_nz => by
                      have hnz_b := hanc_nz br (List.mem_cons_self ..) hsp'''
                      obtain ⟨R_d, φ_d, hsp_d, _⟩ := (hrec_sp.2 K bound hK (le_trans (le_max_right _ _) hbnd) a).1 br hbr hsp''' (fun u hu => (hnz_b u hu).2)
                      exact hsubPt hK (le_trans (le_max_left _ _) hbnd) hsp_d fun anc hanc => hanc_nz anc (List.mem_cons_of_mem _ hanc))
                  refine ⟨hih.1, fun K _ _ bound hK hbnd a x₀ hpt_st hdef_st hholds_st ⟨F3, _, M3, hB3, R3, φ3, hsp3, hdef3, hnz3⟩ hanc_pt => ?_⟩
                  obtain ⟨rfl, hinst3, hM3⟩ := TowerWF.det hB''' hB3; cases hinst3; cases hM3
                  refine hih.2 K hK hbnd a x₀ hpt_st hdef_st hholds_st ⟨R3, φ3, hsp3, hdef3⟩ ?_
                  intro anc hanc
                  rcases List.mem_cons.mp hanc with rfl | hanc'
                  · exact ⟨F''', inferInstance, M''', hB''', R3, φ3, hsp3, hnz3⟩
                  · exact hanc_pt anc hanc'
                -- Combine `mainStrats` and `badStrats`:
                refine ⟨fun S' hS' => ?_, fun K _ _ bound hK hbnd a x₀ hpt_st hdef_st hholds_st ⟨R_d, φ_d, hsp_d, hdef_d⟩ hanc_pt => ?_⟩
                · rcases List.mem_append.mp hS' with hM | hB
                  · rw [concatWithH_mem] at hM
                    obtain ⟨p, hp_mem, hS'_in⟩ := hM
                    have hp_le := concatWithH_height_le' _ p hp_mem
                    obtain ⟨ge, hge, rfl⟩ := List.mem_map.mp hp_mem
                    obtain ⟨stSpec, hstSpec, rfl⟩ := List.mem_map.mp hS'_in
                    have hf := hfac_sp ge hge
                    obtain ⟨hwf', hcov', hdim'⟩ := hf.1 stSpec hstSpec
                    refine ⟨stSpec, rfl, hwf', hcov', hdim', fun K _ _ bound hK hbnd a x₀ hpt => ?_⟩
                    have hbnd' : max (max bound0 hHere)
                        (specializeStratum eng (.alg B'' ge.1 (e_old + M_exp + ge.2))
                          ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st).1 ≤ bound :=
                      max_le (max_le (le_trans (le_max_left _ _) hbnd)
                          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbnd))))
                        (le_trans (le_max_left _ _) (le_trans hp_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbnd)))))
                    exact (hf.2 K hK hbnd' a x₀).1 stSpec hstSpec hpt
                  · rw [concatWithH_mem] at hB
                    obtain ⟨p, hp_mem, hS'_in⟩ := hB
                    have hp_le := concatWithH_height_le' _ p hp_mem
                    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp_mem
                    rw [concatWithH_mem] at hS'_in
                    obtain ⟨q, hq_mem, hS'_in2⟩ := hS'_in
                    have hq_le := concatWithH_height_le' _ q hq_mem
                    obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hq_mem
                    obtain ⟨stSpec, rfl, hwf', hcov', hdim', hpt_imp⟩ := (hbad_ih d hd br hbr).1 S' hS'_in2
                    refine ⟨stSpec, rfl, hwf', hcov', hdim', fun K _ _ bound hK hbnd a x₀ hpt => ?_⟩
                    have hbnd' : max (max bound0 (restrictBaseTowerZero eng B'' d).1)
                        (elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel br.2.1 (br :: ancestors)).1 ≤ bound :=
                      max_le (max_le (le_trans (le_max_left _ _) hbnd)
                          (le_trans (le_max_left _ _) (le_trans hp_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbnd)))))
                        (le_trans hq_le (le_trans (le_max_right _ _) (le_trans hp_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbnd)))))
                    exact hpt_imp K hK hbnd' a x₀ hpt
                · -- Completeness at `(a, x₀)`: case-split on whether every `d ∈ facDens` is nonzero at `a`!
                  have hHere_le : hHere ≤ bound :=
                    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbnd))
                  by_cases hall : ∀ d ∈ facDens, ElemDefinedAt engM hK B'' a d → ∃ hd : M''.toF d ∈ R_d, φ_d ⟨M''.toF d, hd⟩ ≠ 0
                  · -- All `facDens` are nonzero at `a` → every `g' ∈ facs`, `gD`, `coreNZ`, `facDens` is defined at `a`!
                    have hfacDens_def : ∀ d ∈ facDens, ElemDefinedAt engM hK B'' a d ∧
                        ∃ hd : M''.toF d ∈ R_d, φ_d ⟨M''.toF d, hd⟩ ≠ 0 := by
                      intro d hd
                      have hd_h : elemHeightTower eng.elemHeight d ≤ bound :=
                        le_trans (listHeightTower_spec hd)
                          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hHere_le)))
                      have hd_def : ElemDefinedAt engM hK B'' a d := by
                        rcases elemDefinedAt_or_exists_denom_zero hsp_d d (hfacDens_v d hd).1 hd_h with h | ⟨d', hd'_in, hd'_def, hd'_R, hd'_0⟩
                        · exact h
                        · exfalso
                          have hden_def : ∀ (u : s''.Elem α₀), M''.valid u →
                              (∀ d1 ∈ elemDenoms eng.K₀ B'' u, d1 ∈ facDens) →
                              elemHeightTower eng.elemHeight u ≤ bound →
                              ElemDefinedAt engM hK B'' a u := fun u hu_v hu_sub hu_h => by
                            rcases elemDefinedAt_or_exists_denom_zero hsp_d u hu_v hu_h with h | ⟨d1, hd1_in, hd1_def, hd1_R, hd1_0⟩
                            · exact h
                            · exact absurd hd1_0 (hall d1 (hu_sub d1 hd1_in) hd1_def).choose_spec
                          obtain ⟨hd1, _⟩ := List.mem_filter.mp hd
                          simp only [List.mem_append, List.mem_flatMap, polyDenoms] at hd1
                          rcases hd1 with (⟨ge, hge, c, hc, hcd⟩ | ⟨c, hc, hcd⟩) | ⟨u, hu, hcd⟩
                          · have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
                              le_trans (polyHeightTower_spec hc)
                                (le_trans ((foldl_max_le (fun ge' : Poly (s''.Elem α₀) × ℕ => polyHeightTower eng.elemHeight ge'.1) facs 1).2 ge hge)
                                  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hHere_le))))
                            have hc_def := hden_def c ((hsep.1 ge hge).1 c hc) (fun d1 hd1 => List.mem_filter.mpr
                              ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ge, hge, List.mem_flatMap.mpr ⟨c, hc, hd1⟩⟩)),
                               by change !((B''.field eng.K₀).isZero d1) = true; simp [Bool.eq_false_iff.mpr ((M''.isZero_iff (elemDenoms_valid hB'' c ((hsep.1 ge hge).1 c hc) d1 hd1).1).not.mpr
                                 (elemDenoms_valid hB'' c ((hsep.1 ge hge).1 c hc) d1 hd1).2)]⟩) hc_h
                            have hde := elemDenoms_of_elemDefinedAt hsp_d c ((hsep.1 ge hge).1 c hc) hc_def d hcd
                            exact (elemDenoms_of_elemDefinedAt hsp_d d (hfacDens_v d hd).1 hde.1 d' hd'_in).2.choose_spec hd'_0
                          · have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
                              le_trans (polyHeightTower_spec hc)
                                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hHere_le)))
                            have hc_def := hden_def c (hgD_wf.1 c hc) (fun d1 hd1 => List.mem_filter.mpr
                              ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd1⟩)),
                               by change !((B''.field eng.K₀).isZero d1) = true; simp [Bool.eq_false_iff.mpr ((M''.isZero_iff (elemDenoms_valid hB'' c (hgD_wf.1 c hc) d1 hd1).1).not.mpr
                                 (elemDenoms_valid hB'' c (hgD_wf.1 c hc) d1 hd1).2)]⟩) hc_h
                            have hde := elemDenoms_of_elemDefinedAt hsp_d c (hgD_wf.1 c hc) hc_def d hcd
                            exact (elemDenoms_of_elemDefinedAt hsp_d d (hfacDens_v d hd).1 hde.1 d' hd'_in).2.choose_spec hd'_0
                          · have hu_h : elemHeightTower eng.elemHeight u ≤ bound :=
                              le_trans (listHeightTower_spec hu)
                                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hHere_le)))
                            have hu_def := hden_def u (hcoreNZ_v u hu) (fun d1 hd1 => List.mem_filter.mpr
                              ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hd1⟩),
                               by change !((B''.field eng.K₀).isZero d1) = true; simp [Bool.eq_false_iff.mpr ((M''.isZero_iff (elemDenoms_valid hB'' u (hcoreNZ_v u hu) d1 hd1).1).not.mpr
                                 (elemDenoms_valid hB'' u (hcoreNZ_v u hu) d1 hd1).2)]⟩) hu_h
                            have hde := elemDenoms_of_elemDefinedAt hsp_d u (hcoreNZ_v u hu) hu_def d hcd
                            exact (elemDenoms_of_elemDefinedAt hsp_d d (hfacDens_v d hd).1 hde.1 d' hd'_in).2.choose_spec hd'_0
                      exact ⟨hd_def, hall d hd hd_def⟩
                    have hfac_def : ∀ ge ∈ facs, ∀ c ∈ ge.1, ElemDefinedAt engM hK B'' a c := fun ge hge c hc => by
                      have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
                        le_trans (polyHeightTower_spec hc)
                          (le_trans ((foldl_max_le (fun ge' : Poly (s''.Elem α₀) × ℕ => polyHeightTower eng.elemHeight ge'.1) facs 1).2 ge hge)
                            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hHere_le))))
                      refine elemDefinedAt_of_elemDenoms hsp_d c ((hsep.1 ge hge).1 c hc) hc_h fun d hd => ?_
                      have hdv := elemDenoms_valid hB'' c ((hsep.1 ge hge).1 c hc) d hd
                      exact (hfacDens_def d (List.mem_filter.mpr
                        ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ge, hge, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)),
                         by change !((B''.field eng.K₀).isZero d) = true; simp [Bool.eq_false_iff.mpr ((M''.isZero_iff hdv.1).not.mpr hdv.2)]⟩)).2
                    have hgD_def : ∀ c ∈ gD, ElemDefinedAt engM hK B'' a c := fun c hc => by
                      have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
                        le_trans (polyHeightTower_spec hc)
                          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hHere_le)))
                      refine elemDefinedAt_of_elemDenoms hsp_d c (hgD_wf.1 c hc) hc_h fun d hd => ?_
                      have hdv := elemDenoms_valid hB'' c (hgD_wf.1 c hc) d hd
                      exact (hfacDens_def d (List.mem_filter.mpr
                        ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)),
                         by change !((B''.field eng.K₀).isZero d) = true; simp [Bool.eq_false_iff.mpr ((M''.isZero_iff hdv.1).not.mpr hdv.2)]⟩)).2
                    have hcoreNZ_def : ∀ u ∈ coreNZ, ElemDefinedAt engM hK B'' a u := fun u hu => by
                      have hu_h : elemHeightTower eng.elemHeight u ≤ bound :=
                        le_trans (listHeightTower_spec hu)
                          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hHere_le)))
                      refine elemDefinedAt_of_elemDenoms hsp_d u (hcoreNZ_v u hu) hu_h fun d hd => ?_
                      have hdv := elemDenoms_valid hB'' u (hcoreNZ_v u hu) d hd
                      exact (hfacDens_def d (List.mem_filter.mpr
                        ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hd⟩),
                         by change !((B''.field eng.K₀).isZero d) = true; simp [Bool.eq_false_iff.mpr ((M''.isZero_iff hdv.1).not.mpr hdv.2)]⟩)).2
                    -- Evaluate `gD` at `frobPowK (e_old + M_exp) x₀` and apply `sepDecompTower_eval_iff`!
                    obtain ⟨ancD', dAnc', hsomeA, hancD_nz, hdAnc_nz⟩ := evalAncestorsNZ_defined_some hsp_d ancestors hanc_wf hanc_pt
                    rw [hancEv] at hsomeA; cases hsomeA
                    have hanc_for_sub : ∀ anc ∈ ancestors,
                        ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                          {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                          TowerSpec engM hK hB_a a R_a φ_a →
                          ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                            ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
                      intro anc hanc F_a _ M_a hB_a R_a φ_a hsp_a
                      obtain ⟨F_a', _, M_a', hB_a', R_a', φ_a', hsp_a', hnz_a'⟩ := hanc_pt anc hanc
                      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_a' hB_a; cases hinst; cases hM
                      obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp_a' hsp_a; subst hφ; exact hnz_a'
                    obtain ⟨R', φ', hsp'⟩ := hsubPt hK (le_trans (le_max_left _ _) hbnd) hsp_d hanc_for_sub
                    obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec B' hsp_d
                    obtain ⟨gD', dg', hsomeG, hdg_nz⟩ := evalPolyInTower_defined_some hsp_d M_exp hM0 hsp'
                      hlen_v hvars_sp g hg_v hdef_st.2
                    rw [hgev] at hsomeG; cases hsomeG
                    have hgs := evalPolyInTower_sound hsp_d M_exp hM0 hsp' hlen_v hvars_sp g hg_v gD dg hgev
                    obtain ⟨hgD_R, hg_R, hgD_eq⟩ := hgs.2.2.2 hdg_nz hdef_st.2
                    -- From `st.PointOn (Fin.cons x₀ a)`, `g^φ'(frobPowK e_old x₀) = 0`:
                    have hpt_st' := hpt_st
                    obtain ⟨F1, _, M1, hB1, R1, φ1, hsp1, _, _, _, _, _⟩ := hpt_st'
                    obtain ⟨rfl, hinst1, hM1⟩ := TowerWF.det hwf.towerWF hB1; cases hinst1; cases hM1
                    obtain ⟨R1', φ1', hsp1', hg_R1, hroot1⟩ :=
                      towerSpec_alg_inv (hB' := hB') (hg_mon := hg_mon) (hg_irred := hFactG.out) (hg_sep := hg_sep) hsp1
                    obtain ⟨rfl, hφ1⟩ := TowerSpec.det hsp' hsp1'; subst hφ1
                    simp only [Fin.cons_zero] at hroot1
                    have hgD_root : (polyMapSubring φ_d (M''.polyToF gD) hgD_R).eval
                        (frobPowK eng.charP (e_old + M_exp) x₀) = 0 := by
                      rw [hgD_eq, show e_old + M_exp = M_exp + e_old by omega, ← frobPowK_add' (engM.charP_K hK),
                          polyMapSubring_frobPow_eval_eq φ' (engM.charP_K hK) M_exp _ hg_R, hroot1]
                      dsimp only [frobPowK]; split_ifs with h0'
                      · simp
                      · simp [zero_pow (pow_ne_zero _ (by
                          rcases engM.charP_K hK with h0 | ⟨hp, _⟩
                          · exact absurd h0 h0'
                          · exact hp.ne_zero))]
                    have hgD_deg_le : (M''.polyToF gD).natDegree ≤ (M'.polyToF g).natDegree :=
                      evalPolyInTower_natDegree_le hB'' hB' (varsForSrc_valid eng.charP B' hB'') hg_v hgev
                    have hmap_deg : (polyMapSubring φ_d (M''.polyToF gD) hgD_R).natDegree = (M'.polyToF g).natDegree := by
                      rw [hgD_eq]; exact (polyMapSubring_monic _ hg_R hg_mon).2
                    have hgD_deg_eq : (M''.polyToF gD).natDegree = (M'.polyToF g).natDegree :=
                      le_antisymm hgD_deg_le (hmap_deg ▸ polyMapSubring_natDegree_le φ_d (M''.polyToF gD) hgD_R)
                    have hlc_nz : φ_d ⟨(M''.polyToF gD).leadingCoeff, hgD_R (M''.polyToF gD).natDegree⟩ ≠ 0 := by
                      change φ_d ⟨(M''.polyToF gD).coeff (M''.polyToF gD).natDegree, hgD_R (M''.polyToF gD).natDegree⟩ ≠ 0
                      rw [← polyMapSubring_coeff φ_d (M''.polyToF gD) hgD_R, hgD_deg_eq, ← hmap_deg]
                      change (polyMapSubring φ_d (M''.polyToF gD) hgD_R).leadingCoeff ≠ 0
                      rw [hgD_eq, (polyMapSubring_monic _ hg_R hg_mon).1.leadingCoeff]; exact one_ne_zero
                    have hfac_R : ∀ ge ∈ facs, ∀ j, (M''.polyToF ge.1).coeff j ∈ R_d := fun ge hge =>
                      poly_mem_subring_of_defined hsp_d (hfac_def ge hge)
                    obtain ⟨ge, hge, hge_root⟩ := (sepDecompTower_eval_iff engM hK hsp_d hgD_wf.1 hgD_nz hgD_R hlc_nz hfac_R
                      (frobPowK eng.charP (e_old + M_exp) x₀)).mp hgD_root
                    have hge_root' : ∀ hg'_R : ∀ j, (M''.polyToF ge.1).coeff j ∈ R_d,
                        (polyMapSubring φ_d (M''.polyToF ge.1) hg'_R).eval
                          (frobPowK eng.charP (e_old + M_exp + ge.2) x₀) = 0 := by
                      intro hg'_R
                      rw [show e_old + M_exp + ge.2 = ge.2 + (e_old + M_exp) by omega, ← frobPowK_add' (engM.charP_K hK)]
                      exact hge_root
                    have hnz_all : ∀ u ∈ facDens ++ coreNZ, ElemDefinedAt engM hK B'' a u ∧
                        ∃ hu : M''.toF u ∈ R_d, φ_d ⟨M''.toF u, hu⟩ ≠ 0 := by
                      intro u hu
                      rcases List.mem_append.mp hu with h1 | h2
                      · exact hfacDens_def u h1
                      · refine ⟨hcoreNZ_def u h2, ?_⟩
                        simp only [coreNZ, List.mem_append] at h2
                        rcases h2 with (h2a | h2b) | h2c
                        · exact hancD_nz u h2a
                        · exact hdg_nz u h2b
                        · exact hdAnc_nz u h2c
                    have hp_mem : (max (specializeStratum eng (.alg B'' ge.1 (e_old + M_exp + ge.2))
                          ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st).1
                          (polyHeightTower eng.elemHeight ge.1),
                        (specializeStratum eng (.alg B'' ge.1 (e_old + M_exp + ge.2))
                          ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st).2.map elimRec) ∈
                        facs.map (fun (g', fpow) =>
                          let (hSp, spSts) := specializeStratum eng (.alg B'' g' (e_old + M_exp + fpow))
                            ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st
                          (max hSp (polyHeightTower eng.elemHeight g'), spSts.map elimRec)) :=
                      List.mem_map.mpr ⟨ge, hge, rfl⟩
                    have hp_le := concatWithH_height_le' _ _ hp_mem
                    have hbnd_f : max (max bound0 hHere)
                        (specializeStratum eng (.alg B'' ge.1 (e_old + M_exp + ge.2))
                          ((facDens ++ coreNZ).map (B''.liftAlg eng.K₀)) st).1 ≤ bound :=
                      max_le (max_le (le_trans (le_max_left _ _) hbnd) hHere_le)
                        (le_trans (le_max_left _ _) (le_trans hp_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbnd)))))
                    obtain ⟨stSpec, hstSpec, hpt_sp, hdef_sp⟩ :=
                      ((hfac_sp ge hge).2 K hK hbnd_f a x₀).2 hsp_d hdef_d (hfac_def ge hge) hge_root' hnz_all hpt_st
                    have hholds_sp : stSpec.Holds engM hK (Fin.cons x₀ a) :=
                      (((hfac_sp ge hge).2 K hK hbnd_f a x₀).1 stSpec hstSpec hpt_sp).2.mpr hholds_st
                    obtain ⟨hwf', hcov', hdim'⟩ := (hfac_sp ge hge).1 stSpec hstSpec
                    exact ⟨elimRec stSpec, List.mem_append_left _ (concatWithH_mem.mpr ⟨_, hp_mem, List.mem_map_of_mem hstSpec⟩),
                      stSpec, rfl, hwf', hcov', hdim', hpt_sp, hdef_sp, hholds_sp⟩
                  · -- Some `d ∈ facDens` is defined and maps to `0` at `a` → covered by `badStrats`!
                    push_neg at hall
                    obtain ⟨d, hd, hd_def, hd_0⟩ := hall
                    have hd_R : M''.toF d ∈ R_d := ElemDefinedAt.mem_subring hsp_d hd_def
                    have hrec_sp := restrictBaseTowerZero_spec engM n B'' hB'' d (hfacDens_v d hd).1
                    have hp_mem : (max (restrictBaseTowerZero eng B'' d).1
                        (concatWithH ((restrictBaseTowerZero eng B'' d).2.map fun ⟨s''', B''', nz'''⟩ =>
                          elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel B'''
                            (⟨s''', B''', nz'''⟩ :: ancestors))).1,
                        (concatWithH ((restrictBaseTowerZero eng B'' d).2.map fun ⟨s''', B''', nz'''⟩ =>
                          elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel B'''
                            (⟨s''', B''', nz'''⟩ :: ancestors))).2) ∈
                        facDens.map (fun d' =>
                          let (hR, recDs) := restrictBaseTowerZero eng B'' d'
                          let (hS, subStrats) := concatWithH <| recDs.map fun ⟨s''', B''', nz'''⟩ =>
                            elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel B'''
                              (⟨s''', B''', nz'''⟩ :: ancestors)
                          (max hR hS, subStrats)) := List.mem_map.mpr ⟨d, hd, rfl⟩
                    have hp_le := concatWithH_height_le' _ _ hp_mem
                    have hR_le : (restrictBaseTowerZero eng B'' d).1 ≤ bound :=
                      le_trans (le_max_left _ _) (le_trans hp_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbnd)))
                    obtain ⟨br, hbr, F''', _, M''', hB''', R''', φ''', hsp''', hdef''', hnz'''⟩ :=
                      (hrec_sp.2 K bound hK hR_le a).2 hsp_d hdef_d hd_def ⟨hd_R, hd_0 hd_R⟩
                    have hq_mem : elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel br.2.1 (br :: ancestors) ∈
                        (restrictBaseTowerZero eng B'' d).2.map (fun ⟨s''', B''', nz'''⟩ =>
                          elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel B'''
                            (⟨s''', B''', nz'''⟩ :: ancestors)) := List.mem_map.mpr ⟨br, hbr, rfl⟩
                    have hq_le := concatWithH_height_le' _ _ hq_mem
                    have hbnd' : max (max bound0 (restrictBaseTowerZero eng B'' d).1)
                        (elimExAlgBadBranchFuel eng elimRec B' g e_old st subFuel br.2.1 (br :: ancestors)).1 ≤ bound :=
                      max_le (max_le (le_trans (le_max_left _ _) hbnd) hR_le)
                        (le_trans hq_le (le_trans (le_max_right _ _) (le_trans hp_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbnd)))))
                    obtain ⟨S', hS'_in, stSpec, rfl, hwf', hcov', hdim', hpt_sp, hdef_sp, hholds_sp⟩ :=
                      (hbad_ih d hd br hbr).2 K hK hbnd' a x₀ hpt_st hdef_st hholds_st
                        ⟨F''', inferInstance, M''', hB''', R''', φ''', hsp''', hdef''', hnz'''⟩ hanc_pt
                    exact ⟨elimRec stSpec,
                      List.mem_append_right _ (concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, hS'_in⟩⟩),
                      stSpec, rfl, hwf', hcov', hdim', hpt_sp, hdef_sp, hholds_sp⟩

private lemma polyResultant_deriv_ne_zero_of_sep {α : Type} {K : CompField α} {F : Type} [Field F]
    {M : CompFieldModel K F} {p : Poly α} (hp_v : M.PolyValid p) (hp_mon : (M.polyToF p).Monic)
    (hp_pos : 0 < (M.polyToF p).natDegree) (hp_sep : (M.polyToF p).Separable) :
    M.valid (polyResultant K p (polyDeriv K p)) ∧
      M.toF (polyResultant K p (polyDeriv K p)) ≠ 0 := by
  obtain ⟨hv, _, hiff⟩ := polyResultant_deriv_sep_iff
    ((RingHom.id F).comp (⊤ : Subring F).subtype) hp_v hp_mon hp_pos (fun _ => Subring.mem_top _)
  refine ⟨hv, hiff.mpr ?_⟩
  have heq : polyMapSubring ((RingHom.id F).comp (⊤ : Subring F).subtype)
      (M.polyToF p) (fun _ => Subring.mem_top _) = M.polyToF p := by
    ext j; rw [polyMapSubring_coeff]; rfl
  rwa [heq]

/-! ## Section 2: Main Single-Stratum Quantifier Elimination (`elimExTowerStratumFuel'_spec`) -/

set_option maxHeartbeats 1600000 in
/-- Full specification of `elimExTowerStratumFuel'`: for any well-formed `st : TowerStratum α₀ (n + 1)`
with `CoverDefinedOfNZ` and `st.shape.dim < dimFuel`, `elimExTowerStratumFuel' eng dimFuel st`
is a total stratification of `𝔸^n` sandwiched between
`∃ x₀, st.PointOn (x₀, a) ∧ TowerDefinedAt (x₀, a) ∧ st.Holds (x₀, a)` and
`∃ x₀, st.PointOn (x₀, a) ∧ st.Holds (x₀, a)`. -/
theorem elimExTowerStratumFuel'_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1)
    {n : ℕ} :
    ∀ (dimFuel : ℕ) (st : TowerStratum α₀ (n + 1)),
      TowerStratumWF M₀ st → CoverDefinedOfNZ engM st → st.shape.dim < dimFuel →
      (elimExTowerStratumFuel' eng dimFuel st).ModelsCovRange engM
        (fun K _ _ _ hK a => ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
          TowerDefinedAt engM hK st.tower (Fin.cons x₀ a) ∧ st.Holds engM hK (Fin.cons x₀ a))
        (fun K _ _ _ hK a => ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
          st.Holds engM hK (Fin.cons x₀ a)) := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ hdim; omega
  | succ dimFuel ih =>
      intro st hwf_ex hcov hdim
      dsimp only [elimExTowerStratumFuel']
      by_cases hcon : st.con.any id = true
      · simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases st with ⟨shape, tower, nonzeros, coverPoly, galElems, con⟩
        rcases hwf_ex with ⟨F, instF, M, hwf⟩
        cases tower with
        | alg B' g e_old =>
            rename_i s'
            dsimp only
            cases hwf.towerWF with
            | alg hB' hg_v hg_mon hg_irred hg_sep =>
                rename_i F' instF' M'
                haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
                let st : TowerStratum α₀ (n + 1) :=
                  TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con
                let K' := B'.field eng.K₀
                let discG := polyResultant K' g (polyDeriv K' g)
                let resNZ := nonzeros.map fun u => polyResultant K' g u
                let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
                  resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
                  nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter
                  fun b => !K'.isZero b
                let hBad0 := max (towerStratumHeight eng.elemHeight st)
                  (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
                -- Unified specification for `(mainStrat, badSD)` across trivial & nontrivial covers:
                let pMain : TowerStrat α₀ n × List (s'.Elem α₀) :=
                  if galElems.length ≤ 1 then
                      let sd := eng.splitTower B' g
                      let L := extField K' sd.minpoly
                      let con' := sd.galElems.map fun σ =>
                        sd.roots.any fun r => L.eq (polyMod K' (polyComp K' r σ) sd.minpoly) r
                      let discSD := polyResultant K' sd.minpoly (polyDeriv K' sd.minpoly)
                      let sdDens := polyDenoms eng.K₀ B' sd.minpoly ++
                        sd.galElems.flatMap (polyDenoms eng.K₀ B') ++
                        sd.roots.flatMap (polyDenoms eng.K₀ B')
                      let badExtra := (discSD :: elemDenoms eng.K₀ B' discSD ++ sdDens).filter fun b => !K'.isZero b
                      let stMain : TowerStratum α₀ n := {
                        shape := s', tower := B', nonzeros := badExtra ++ badList0,
                        coverPoly := sd.minpoly, galElems := sd.galElems, con := con'
                      }
                      let hM := max (max hBad0 (elemHeightTower eng.elemHeight discSD))
                        (max (polyListHeightTower eng.elemHeight sd.roots)
                             (towerStratumHeight eng.elemHeight stMain))
                      (extendToTotalStrat eng stMain hM, badExtra)
                    else
                      let sdG := eng.splitTower B' g
                      let L1 := extField K' sdG.minpoly
                      let evalCovAt (r : Poly (s'.Elem α₀)) : Poly (Poly (s'.Elem α₀)) :=
                        coverPoly.map fun c => polyMod K' (polyComp K' c r) sdG.minpoly
                      let prodCovL1 := sdG.roots.foldl
                        (fun acc r =>
                          let cov := evalCovAt r
                          polyMul L1 acc (polyDiv L1 cov (polyGcd L1 acc cov))) (polyOne L1)
                      let prodCovK' : Poly (s'.Elem α₀) := prodCovL1.map fun c => polyCoeff K' c 0
                      let compPoly := polyMul K' g (polyDiv K' prodCovK' (polyGcd K' g prodCovK'))
                      let sd := eng.splitTower B' compPoly
                      let L := extField K' sd.minpoly
                      let gL := g.map (polyC K')
                      let rootsG := sd.roots.filter fun r => L.isZero (polyEval L gL r)
                      let con' := sd.galElems.map fun σ =>
                        rootsG.any fun r =>
                          if !L.eq (polyMod K' (polyComp K' r σ) sd.minpoly) r then false
                          else
                            let covAtR : Poly (Poly (s'.Elem α₀)) :=
                              coverPoly.map fun c => polyMod K' (polyComp K' c r) sd.minpoly
                            match sd.roots.find? fun θ => L.isZero (polyEval L covAtR θ) with
                            | none => false
                            | some θ =>
                                let imgθ := polyMod K' (polyComp K' θ σ) sd.minpoly
                                let idx? := (galElems.zipIdx).findSome? fun (γ, idx) =>
                                  let γAtR : Poly (Poly (s'.Elem α₀)) :=
                                    γ.map fun c => polyMod K' (polyComp K' c r) sd.minpoly
                                  let γθ := polyEval L γAtR θ
                                  if L.eq γθ imgθ then some idx else none
                                match idx? with
                                | some i => con.getD i false
                                | none => false
                      let discSD := polyResultant K' sd.minpoly (polyDeriv K' sd.minpoly)
                      let discComp := polyResultant K' compPoly (polyDeriv K' compPoly)
                      let sdDens := polyDenoms eng.K₀ B' sd.minpoly ++
                        sd.galElems.flatMap (polyDenoms eng.K₀ B') ++
                        sd.roots.flatMap (polyDenoms eng.K₀ B') ++
                        polyDenoms eng.K₀ B' compPoly ++
                        coverPoly.flatMap (polyDenoms eng.K₀ B') ++
                        galElems.flatMap (fun γ => γ.flatMap (polyDenoms eng.K₀ B'))
                      let badExtra := (discSD :: discComp ::
                        elemDenoms eng.K₀ B' discSD ++ elemDenoms eng.K₀ B' discComp ++ sdDens).filter
                        fun b => !K'.isZero b
                      let stMain : TowerStratum α₀ n := {
                        shape := s', tower := B', nonzeros := badExtra ++ badList0,
                        coverPoly := sd.minpoly, galElems := sd.galElems, con := con'
                      }
                      let hM := max (max hBad0 (max (elemHeightTower eng.elemHeight discSD)
                          (max (elemHeightTower eng.elemHeight discComp) (polyHeightTower eng.elemHeight compPoly))))
                        (max (polyListHeightTower eng.elemHeight sd.roots)
                             (towerStratumHeight eng.elemHeight stMain))
                      (extendToTotalStrat eng stMain hM, badExtra)
                let mainStrat := pMain.1
                let badSD := pMain.2
                have hmain_and_bad :
                    (∀ b ∈ badSD ++ badList0, M'.valid b ∧ M'.toF b ≠ 0) ∧
                    ∃ (P_main : (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
                        engM.validFinField K bound → (Fin n → K) → Prop),
                      mainStrat.ModelsCovRange engM P_main
                        (fun K _ _ _ hK a => ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
                          st.Holds engM hK (Fin.cons x₀ a)) ∧
                      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                        mainStrat.threshold ≤ bound → ∀ (a : Fin n → K) (x₀ : K),
                          st.PointOn engM hK (Fin.cons x₀ a) →
                          TowerDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) →
                          st.Holds engM hK (Fin.cons x₀ a) →
                          ∀ {R' : Subring F'} {φ' : R' →+* K}, TowerSpec engM hK hB' a R' φ' →
                          (∀ b ∈ badSD ++ badList0, ElemDefinedAt engM hK B' a b →
                            ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0) →
                          P_main K hK a) := by
                  by_cases htriv : galElems.length ≤ 1
                  · obtain ⟨hstM_wf, hstM_cov, htd, hbad_ok, hmain⟩ :=
                      elimExAlg_triv_main_spec engM hB' hg_v hg_mon hg_sep e_old nonzeros coverPoly galElems con
                        hwf hcov hcon htriv
                    dsimp only [mainStrat, badSD, pMain]
                    simp only [htriv, ↓reduceIte]
                    refine ⟨hbad_ok, ?_⟩
                    have hext (hM : ℕ) := extendToTotalStrat_modelsCovRange engM hF₀_frob _ hstM_wf hstM_cov htd hM
                      (fun K _ _ bound hK hbnd a {R'} {φ'} hsp' hnz => by
                        have hcov_sp := hstM_cov K bound hK (le_trans (le_max_right _ _) hbnd) a hsp' hnz
                        have hcov_R := poly_mem_subring_of_defined hsp' hcov_sp.1
                        have hsep_K : (polyMapSubring φ' (M'.polyToF (eng.splitTower B' g).minpoly) hcov_R).Separable := by
                          obtain ⟨hdisc_v, _, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ'
                            hstM_wf.cover_valid hstM_wf.cover_monic hstM_wf.cover_irred.natDegree_pos hcov_R
                          apply hdisc_iff.mp
                          obtain ⟨_, hdisc_ne⟩ := polyResultant_deriv_ne_zero_of_sep hstM_wf.cover_valid
                            hstM_wf.cover_monic hstM_wf.cover_irred.natDegree_pos hstM_wf.cover_sep
                          have hz := Bool.eq_false_iff.mpr ((M'.isZero_iff hdisc_v).not.mpr hdisc_ne)
                          exact (hnz _ (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self ..,
                            by change (!((B'.field eng.K₀).isZero _)) = true; rw [hz]; rfl⟩))).2.choose_spec
                        exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz, hcov_sp.1, hcov_sp.2, hcov_R, hsep_K⟩)
                    refine ⟨_, (hext _).weaken (fun _ _ _ _ _ _ _ h => h) fun K _ _ bound hK hbnd a ⟨hpt, hholds⟩ => ?_, ?_⟩
                    · exact ((hmain K hK (by
                        dsimp only [extendToTotalStrat] at hbnd
                        exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                          (le_trans (foldl_max_le _ _ _).1 hbnd))) a).1 hpt).mp hholds
                    · intro K _ _ bound hK hbnd a x₀ hpt_st hdef_st hholds_st R' φ' hsp' hall
                      have hM_le : _ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                        (le_trans (foldl_max_le _ _ _).1 hbnd))
                      have hpt_m := (hmain K hK hM_le a).2 x₀ hpt_st hdef_st hsp' hall
                      exact ⟨hpt_m, ((hmain K hK hM_le a).1 hpt_m).mpr ⟨x₀, hpt_st, hholds_st⟩⟩
                  · obtain ⟨hstM_wf, hstM_cov, htd, hbad_ok, hmain⟩ :=
                      elimExAlg_nontriv_main_spec engM hB' hg_v hg_mon hg_sep e_old nonzeros coverPoly galElems con
                        hwf hcov
                    dsimp only [mainStrat, badSD, pMain]
                    simp only [htriv, ↓reduceIte]
                    refine ⟨hbad_ok, ?_⟩
                    have hext (hM : ℕ) := extendToTotalStrat_modelsCovRange engM hF₀_frob _ hstM_wf hstM_cov htd hM
                      (fun K _ _ bound hK hbnd a {R'} {φ'} hsp' hnz => by
                        have hcov_sp := hstM_cov K bound hK (le_trans (le_max_right _ _) hbnd) a hsp' hnz
                        have hcov_R := poly_mem_subring_of_defined hsp' hcov_sp.1
                        have hsep_K : (polyMapSubring φ' (M'.polyToF _) hcov_R).Separable := by
                          obtain ⟨hdisc_v, _, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ'
                            hstM_wf.cover_valid hstM_wf.cover_monic hstM_wf.cover_irred.natDegree_pos hcov_R
                          apply hdisc_iff.mp
                          obtain ⟨_, hdisc_ne⟩ := polyResultant_deriv_ne_zero_of_sep hstM_wf.cover_valid
                            hstM_wf.cover_monic hstM_wf.cover_irred.natDegree_pos hstM_wf.cover_sep
                          have hz := Bool.eq_false_iff.mpr ((M'.isZero_iff hdisc_v).not.mpr hdisc_ne)
                          exact (hnz _ (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self ..,
                            by change (!((B'.field eng.K₀).isZero _)) = true; rw [hz]; rfl⟩))).2.choose_spec
                        exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz, hcov_sp.1, hcov_sp.2, hcov_R, hsep_K⟩)
                    refine ⟨_, (hext _).weaken (fun _ _ _ _ _ _ _ h => h) fun K _ _ bound hK hbnd a ⟨hpt, hholds⟩ => ?_, ?_⟩
                    · exact ((hmain K hK (by
                        dsimp only [extendToTotalStrat] at hbnd
                        exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                          (le_trans (foldl_max_le _ _ _).1 hbnd))) a).1 hpt).mp hholds
                    · intro K _ _ bound hK hbnd a x₀ hpt_st hdef_st hholds_st R' φ' hsp' hall
                      have hM_le : _ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                        (le_trans (foldl_max_le _ _ _).1 hbnd))
                      have hpt_m := (hmain K hK hM_le a).2 x₀ hpt_st hdef_st hsp' hall
                      exact ⟨hpt_m, ((hmain K hK hM_le a).1 hpt_m).mpr ⟨x₀, hpt_st, hholds_st⟩⟩
                obtain ⟨hbad_v, P_main, hmain_mod, hmain_cov⟩ := hmain_and_bad
                let badList := badSD ++ badList0
                let badPair := concatWithH <|
                  badList.map fun b =>
                    let (hR, recBs) := restrictBaseTowerZero eng B' b
                    let (hS, sStrats) := concatWithH <|
                      recBs.map fun ⟨s'', B'', nz''⟩ =>
                        elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                          (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                    (max hR hS, sStrats)
                -- Every `S' ∈ badPair.2` comes from `elimExAlgBadBranchFuel`:
                have hbr_alg : ∀ b ∈ badList, ∀ br ∈ (restrictBaseTowerZero eng B' b).2,
                    let res' := elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                      (br.1.dim + 1) br.2.1 [br]
                    (∀ S' ∈ res'.2, ∃ stSpec : TowerStratum α₀ (n + 1),
                      S' = elimExTowerStratumFuel' eng dimFuel stSpec ∧
                      TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
                      stSpec.shape.dim < s'.dim ∧
                      ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                        max (restrictBaseTowerZero eng B' b).1 res'.1 ≤ bound →
                        ∀ (a : Fin n → K) (x₀ : K),
                          stSpec.PointOn engM hK (Fin.cons x₀ a) →
                          st.PointOn engM hK (Fin.cons x₀ a) ∧
                            (stSpec.Holds engM hK (Fin.cons x₀ a) ↔ st.Holds engM hK (Fin.cons x₀ a))) ∧
                    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                      max (restrictBaseTowerZero eng B' b).1 res'.1 ≤ bound →
                      ∀ (a : Fin n → K) (x₀ : K),
                        st.PointOn engM hK (Fin.cons x₀ a) →
                        TowerDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) →
                        st.Holds engM hK (Fin.cons x₀ a) →
                        (∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F'')
                            (hB'' : TowerWF M₀ br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                          TowerSpec engM hK hB'' a R'' φ'' ∧ TowerDefinedAt engM hK br.2.1 a ∧
                          ∀ u ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a u ∧
                            ∃ hu : M''.toF u ∈ R'', φ'' ⟨M''.toF u, hu⟩ ≠ 0) →
                        ∃ S' ∈ res'.2, ∃ stSpec : TowerStratum α₀ (n + 1),
                          S' = elimExTowerStratumFuel' eng dimFuel stSpec ∧
                          TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
                          stSpec.shape.dim < s'.dim ∧
                          stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
                          TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a) ∧
                          stSpec.Holds engM hK (Fin.cons x₀ a)) := by
                  intro b hb br hbr
                  have hrec_sp := restrictBaseTowerZero_spec engM n B' hB' b (hbad_v b hb).1
                  have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n B' hB' b (hbad_v b hb).1
                  obtain ⟨_, hdim_b, F'', _, M'', hB'', hnz''⟩ := hrec_sp.1 br hbr
                  have hdim_br : br.1.dim < s'.dim := hdim_b (hbad_v b hb).2
                  have hanc_wf : AncestorsWF M₀ [br] := by
                    intro anc hanc; rcases List.mem_singleton.mp hanc with rfl
                    exact ⟨F'', inferInstance, M'', hB'', fun u hu => (hnz'' u hu).1⟩
                  have hspec := elimExAlgBadBranchFuel_spec engM hF₀_frob hB' hg_v hg_mon hg_sep e_old hwf hcov
                    (elimExTowerStratumFuel' eng dimFuel) (br.1.dim + 1) br.2.1 hB'' [br] hanc_wf
                    (Nat.lt_succ_self _) hdim_br (restrictBaseTowerZero eng B' b).1
                    (fun {Ω} _ hchar {ι₀} {a} {R''} {φ''} hsp'' hanc_nz => by
                      obtain ⟨R', φ', hsp', _⟩ := hrec_gen br hbr hB'' hchar hsp'' (hanc_nz br (List.mem_singleton_self _) hsp'')
                      exact ⟨R', φ', hsp'⟩)
                    (fun {K} _ _ {bound} hK hR {a} {R''} {φ''} hsp'' hanc_nz => by
                      obtain ⟨R', φ', hsp', _⟩ := (hrec_sp.2 K bound hK hR a).1 br hbr hsp''
                        (fun u hu => (hanc_nz br (List.mem_singleton_self _) hsp'' u hu).2)
                      exact ⟨R', φ', hsp'⟩)
                  refine ⟨hspec.1, fun K _ _ bound hK hbnd a x₀ hpt_st hdef_st hholds_st ⟨F2, _, M2, hB2, R2, φ2, hsp2, hdef2, hnz2⟩ => ?_⟩
                  obtain ⟨rfl, hinst2, hM2⟩ := TowerWF.det hB'' hB2; cases hinst2; cases hM2
                  refine hspec.2 K hK hbnd a x₀ hpt_st hdef_st hholds_st ⟨R2, φ2, hsp2, hdef2⟩ fun anc hanc => ?_
                  rcases List.mem_singleton.mp hanc with rfl
                  exact ⟨F'', inferInstance, M'', hB'', R2, φ2, hsp2, hnz2⟩
                let P_bad : TowerStrat α₀ n → (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
                    engM.validFinField K bound → (Fin n → K) → Prop :=
                  fun S' K _ _ _ hK a =>
                    ∃ stSpec : TowerStratum α₀ (n + 1),
                      S' = elimExTowerStratumFuel' eng dimFuel stSpec ∧
                      TowerStratumWF M₀ stSpec ∧ CoverDefinedOfNZ engM stSpec ∧
                      stSpec.shape.dim < s'.dim ∧
                      ∃ x₀ : K, stSpec.PointOn engM hK (Fin.cons x₀ a) ∧
                        TowerDefinedAt engM hK stSpec.tower (Fin.cons x₀ a) ∧ stSpec.Holds engM hK (Fin.cons x₀ a)
                have hbad_mod : ∀ S' ∈ badPair.2, S'.ModelsCovRange engM (P_bad S')
                    (fun K _ _ bound hK a => badPair.1 ≤ bound →
                      ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧ st.Holds engM hK (Fin.cons x₀ a)) := by
                  intro S' hS'
                  rw [concatWithH_mem] at hS'
                  obtain ⟨p, hp_mem, hS'_in⟩ := hS'
                  have hp_le := concatWithH_height_le' _ p hp_mem
                  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp_mem
                  rw [concatWithH_mem] at hS'_in
                  obtain ⟨q, hq_mem, hS'_in2⟩ := hS'_in
                  have hq_le := concatWithH_height_le' _ q hq_mem
                  obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hq_mem
                  obtain ⟨stSpec, rfl, hwf', hcov', hdim', hpt_imp⟩ := (hbr_alg b hb br hbr).1 S' hS'_in2
                  have hdim_s : stSpec.shape.dim < dimFuel := by
                    have h1 : s'.dim < dimFuel + 1 := hdim
                    omega
                  have hmod := ih stSpec hwf' hcov' hdim_s
                  refine ⟨hmod.1, fun K _ _ bound hK hth a => ⟨(hmod.2 K hK hth a).1, fun st' hst' hpt' => ⟨?_, ?_⟩⟩⟩
                  · rintro ⟨stSpec2, heqS, hwf2, hcov2, hdim2, hex2⟩
                    have hdim2' : stSpec2.shape.dim < dimFuel := by
                      have h1 : s'.dim < dimFuel + 1 := hdim
                      omega
                    have hmod2 := ih stSpec2 hwf2 hcov2 hdim2'
                    rw [← heqS] at hmod2
                    exact ((hmod2.2 K hK hth a).2 st' hst' hpt').1 hex2
                  · intro hholds' hbad_le
                    obtain ⟨x₀, hpt_sp, hholds_sp⟩ := ((hmod.2 K hK hth a).2 st' hst' hpt').2 hholds'
                    have hbnd' : max (restrictBaseTowerZero eng B' b).1
                        (elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                          (br.1.dim + 1) br.2.1 [br]).1 ≤ bound :=
                      max_le (le_trans (le_max_left _ _) (le_trans hp_le hbad_le))
                        (le_trans hq_le (le_trans (le_max_right _ _) (le_trans hp_le hbad_le)))
                    obtain ⟨hpt_orig, hiff_orig⟩ := hpt_imp K hK hbnd' a x₀ hpt_sp
                    exact ⟨x₀, hpt_orig, hiff_orig.mp hholds_sp⟩
                have hfold := raiseThreshold_modelsCovRange
                  (foldl_towerOrStrat_modelsCovRange engM hF₀_frob badPair.2 P_bad _ hbad_mod mainStrat P_main _ hmain_mod)
                  badPair.1
                refine hfold.weaken ?_ ?_
                · intro K _ _ bound hK hbnd a ⟨x₀, hpt_st, hdef_st, hholds_st⟩
                  have hbad_le : badPair.1 ≤ bound := le_trans (le_max_right _ _) hbnd
                  have hmain_le : mainStrat.threshold ≤ bound := by
                    have hfold_th : ∀ (L : List (TowerStrat α₀ n)) (acc : TowerStrat α₀ n),
                        acc.threshold ≤ (L.foldl (towerOrStrat eng) acc).threshold := by
                      intro L; induction L with
                      | nil => intro acc; exact le_refl _
                      | cons S rest ihL =>
                          intro acc; simp only [List.foldl_cons]
                          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (ihL (towerOrStrat eng acc S))
                    exact le_trans (hfold_th badPair.2 mainStrat) (le_trans (le_max_left _ _) hbnd)
                  have hpt_st' := hpt_st
                  obtain ⟨F1, _, M1, hB1, R1, φ1, hsp1, _, _, _, _, _⟩ := hpt_st'
                  obtain ⟨rfl, hinst1, hM1⟩ := TowerWF.det hwf.towerWF hB1; cases hinst1; cases hM1
                  obtain ⟨R', φ', hsp', _, _⟩ :=
                    towerSpec_alg_inv (hB' := hB') (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp1
                  by_cases hall : ∀ b ∈ badList, ElemDefinedAt engM hK B' a b →
                      ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0
                  · exact Or.inl (hmain_cov K hK hmain_le a x₀ hpt_st hdef_st hholds_st hsp' hall)
                  · right
                    push_neg at hall
                    obtain ⟨b, hb, hb_def, hb_0⟩ := hall
                    have hb_R := ElemDefinedAt.mem_subring hsp' hb_def
                    have hrec_sp := restrictBaseTowerZero_spec engM n B' hB' b (hbad_v b hb).1
                    have hp_mem : (max (restrictBaseTowerZero eng B' b).1
                        (concatWithH ((restrictBaseTowerZero eng B' b).2.map fun ⟨s'', B'', nz''⟩ =>
                          elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                            (s''.dim + 1) B'' [⟨s'', B'', nz''⟩])).1,
                        (concatWithH ((restrictBaseTowerZero eng B' b).2.map fun ⟨s'', B'', nz''⟩ =>
                          elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                            (s''.dim + 1) B'' [⟨s'', B'', nz''⟩])).2) ∈
                        badList.map (fun b' =>
                          let (hR, recBs) := restrictBaseTowerZero eng B' b'
                          let (hS, sStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                            elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                              (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                          (max hR hS, sStrats)) := List.mem_map.mpr ⟨b, hb, rfl⟩
                    have hp_le := concatWithH_height_le' _ _ hp_mem
                    have hR_le : (restrictBaseTowerZero eng B' b).1 ≤ bound :=
                      le_trans (le_max_left _ _) (le_trans hp_le hbad_le)
                    obtain ⟨br, hbr, F'', _, M'', hB'', R'', φ'', hsp'', hdef'', hnz''⟩ :=
                      (hrec_sp.2 K bound hK hR_le a).2 hsp' hdef_st.1 hb_def ⟨hb_R, hb_0 hb_R⟩
                    have hq_mem : elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                        (br.1.dim + 1) br.2.1 [br] ∈
                        (restrictBaseTowerZero eng B' b).2.map (fun ⟨s'', B'', nz''⟩ =>
                          elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                            (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]) := List.mem_map.mpr ⟨br, hbr, rfl⟩
                    have hq_le := concatWithH_height_le' _ _ hq_mem
                    have hbnd' : max (restrictBaseTowerZero eng B' b).1
                        (elimExAlgBadBranchFuel eng (elimExTowerStratumFuel' eng dimFuel) B' g e_old st
                          (br.1.dim + 1) br.2.1 [br]).1 ≤ bound :=
                      max_le hR_le (le_trans hq_le (le_trans (le_max_right _ _) (le_trans hp_le hbad_le)))
                    obtain ⟨S', hS'_in, stSpec, rfl, hwf', hcov', hdim', hpt_sp, hdef_sp, hholds_sp⟩ :=
                      (hbr_alg b hb br hbr).2 K hK hbnd' a x₀ hpt_st hdef_st hholds_st
                        ⟨F'', inferInstance, M'', hB'', R'', φ'', hsp'', hdef'', hnz''⟩
                    exact ⟨elimExTowerStratumFuel' eng dimFuel stSpec,
                      concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, hS'_in⟩⟩,
                      stSpec, rfl, hwf', hcov', hdim', x₀, hpt_sp, hdef_sp, hholds_sp⟩
                · intro K _ _ bound hK hbnd a h
                  rcases h with h1 | ⟨_, _, h2⟩
                  · exact h1
                  · exact h2 (le_trans (le_max_right _ _) hbnd)
        | free B' =>
            rename_i s'
            cases hwf.towerWF with
            | free hB' =>
                rename_i F' instF' M'
                let st : TowerStratum α₀ (n + 1) :=
                  TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
                have helim : ∀ st' : TowerStratum α₀ (n + 1),
                    TowerStratumWF M₀ st' → CoverDefinedOfNZ engM st' → st'.shape.dim < s'.dim + 1 →
                    (elimExTowerStratumFuel' eng dimFuel st').ModelsCovRange engM
                      (fun K _ _ _ hK a => ∃ x₀ : K, st'.PointOn engM hK (Fin.cons x₀ a) ∧
                        TowerDefinedAt engM hK st'.tower (Fin.cons x₀ a) ∧ st'.Holds engM hK (Fin.cons x₀ a))
                      (fun K _ _ _ hK a => ∃ x₀ : K, st'.PointOn engM hK (Fin.cons x₀ a) ∧
                        st'.Holds engM hK (Fin.cons x₀ a)) := fun st' hwf' hcov' hdim' =>
                  ih st' hwf' hcov' (by change s'.dim + 1 < dimFuel + 1 at hdim; omega)
                by_cases htriv : galElems.length ≤ 1
                · simp only [htriv, ↓reduceIte]
                  obtain ⟨hstM_wf, hstM_cov, htd, hbad_ok, hmain⟩ :=
                    elimExFree_triv_main_spec engM hB' hwf hcov hcon htriv
                  let K' := B'.field eng.K₀
                  let nzDens := nonzeros.flatMap fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den
                  let badLCs := (nonzeros.flatMap (fun u => [polyLC K' u.num, polyLC K' u.den]) ++ nzDens ++
                    towerDenoms eng.K₀ B').filter fun c => !K'.isZero c
                  let degSum := nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0
                  let stMain : TowerStratum α₀ n := trivialTowerStratum eng.K₀ B' badLCs true
                  let hM := max (degSum + 1) (towerStratumHeight eng.elemHeight st)
                  have hmain_mod : (extendToTotalStrat eng stMain hM).ModelsCovRange engM
                      (fun K _ _ _ hK a => stMain.PointOn engM hK a ∧ stMain.Holds engM hK a)
                      (fun K _ _ _ hK a => ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
                        st.Holds engM hK (Fin.cons x₀ a)) := by
                    have hext := extendToTotalStrat_modelsCovRange engM hF₀_frob stMain hstM_wf hstM_cov htd hM
                      (fun K _ _ bound hK hbnd a {R'} {φ'} hsp' hnz => by
                        have hcov_sp := hstM_cov K bound hK (le_trans (le_max_right _ _) hbnd) a hsp' hnz
                        have hcov_R : ∀ j, (M'.polyToF (polyX (B'.field eng.K₀))).coeff j ∈ R' :=
                          poly_mem_subring_of_defined hsp' hcov_sp.1
                        have hsep_K : (polyMapSubring φ' (M'.polyToF (polyX (B'.field eng.K₀))) hcov_R).Separable := by
                          have h1 : polyMapSubring φ' (M'.polyToF (polyX (B'.field eng.K₀))) hcov_R = Polynomial.X := by
                            ext j; rw [polyMapSubring_coeff]
                            have hc : (M'.polyToF (polyX (B'.field eng.K₀))).coeff j = (Polynomial.X : Polynomial F').coeff j := by
                              rw [M'.polyToF_X]
                            by_cases hj : j = 1
                            · subst hj
                              have hs : (⟨(M'.polyToF (polyX (B'.field eng.K₀))).coeff 1, hcov_R 1⟩ : R') = 1 :=
                                Subtype.ext (by change (M'.polyToF _).coeff 1 = 1; rw [hc]; simp)
                              rw [hs, map_one, Polynomial.coeff_X_one]
                            · have hs : (⟨(M'.polyToF (polyX (B'.field eng.K₀))).coeff j, hcov_R j⟩ : R') = 0 :=
                                Subtype.ext (by change (M'.polyToF _).coeff j = 0; rw [hc, Polynomial.coeff_X, if_neg (Ne.symm hj)])
                              rw [hs, map_zero, Polynomial.coeff_X, if_neg (Ne.symm hj)]
                          rw [h1]; exact Polynomial.separable_X
                        exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz, hcov_sp.1, hcov_sp.2, hcov_R, hsep_K⟩)
                    refine hext.weaken (fun _ _ _ _ _ _ _ h => h) fun K _ _ bound hK hbnd a ⟨hpt, hholds⟩ => ?_
                    have hM_le : hM ≤ bound := by
                      dsimp only [extendToTotalStrat] at hbnd
                      exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                        (le_trans (foldl_max_le _ _ _).1 hbnd))
                    exact ((hmain K hK hM_le a).1 hpt).mp hholds
                  obtain ⟨P_bad, hbad_mod, hbad_cov⟩ :=
                    elimExFreeBadBranch_spec engM hF₀_frob hB' hwf hcov (elimExTowerStratumFuel' eng dimFuel)
                      helim badLCs hbad_ok
                  refine (raiseThreshold_modelsCovRange
                    (foldl_towerOrStrat_modelsCovRange engM hF₀_frob _ P_bad _ hbad_mod
                      (extendToTotalStrat eng stMain hM) _ _ hmain_mod) _).weaken ?_ ?_
                  · intro K _ _ bound hK hbnd a ⟨x₀, hpt_st, hdef_st, hholds_st⟩
                    have hbad_le : _ := le_trans (le_max_right _ _) hbnd
                    have hmain_le : (extendToTotalStrat eng stMain hM).threshold ≤ bound := by
                      have hfold_th : ∀ (ls : List (TowerStrat α₀ n)) (S0 : TowerStrat α₀ n),
                          S0.threshold ≤ (ls.foldl (towerOrStrat eng) S0).threshold := by
                        intro ls; induction ls with
                        | nil => intro S0; exact le_refl _
                        | cons S rest ihL =>
                            intro S0; simp only [List.foldl_cons]
                            exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (ihL (towerOrStrat eng S0 S))
                      exact le_trans (hfold_th _ _) (le_trans (le_max_left _ _) hbnd)
                    have hM_le : hM ≤ bound := by
                      dsimp only [extendToTotalStrat] at hmain_le
                      exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                        (le_trans (foldl_max_le _ _ _).1 hmain_le))
                    have hpt_st' := hpt_st
                    obtain ⟨F1, _, M1, hB1, R1, φ1, hsp1, _, _, _, _, _⟩ := hpt_st'
                    obtain ⟨rfl, hinst1, hM1⟩ := TowerWF.det hwf.towerWF hB1; cases hinst1; cases hM1
                    obtain ⟨R', φ', hsp'⟩ := towerSpec_free_inv hsp1
                    by_cases hall : ∀ b ∈ badLCs, ElemDefinedAt engM hK B' a b →
                        ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0
                    · have hpt_m := (hmain K hK hM_le a).2 x₀ hpt_st hdef_st hsp' hall
                      exact Or.inl ⟨hpt_m, ((hmain K hK hM_le a).1 hpt_m).mpr ⟨x₀, hpt_st, hholds_st⟩⟩
                    · right
                      push_neg at hall
                      obtain ⟨b, hb, hb_def, hb_0⟩ := hall
                      have hb_R := ElemDefinedAt.mem_subring hsp' hb_def
                      exact hbad_cov K hK hbad_le a x₀ hpt_st hdef_st hholds_st hsp' b hb hb_def ⟨hb_R, hb_0 hb_R⟩
                  · intro K _ _ bound hK hbnd a h
                    rcases h with h1 | ⟨_, _, h2⟩
                    · exact h1
                    · exact h2 (le_trans (le_max_right _ _) hbnd)
                · simp only [htriv, ↓reduceIte]
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                    hstM_wf, hstM_cov, htd, hbad_ok⟩ :=
                    elimExFree_nontriv_con_and_wf engM hB' hwf htriv
                  have hcov_spec := elimExFree_nontriv_covering engM hB' hwf htriv
                  have hext (hM : ℕ) := extendToTotalStrat_modelsCovRange engM hF₀_frob _ hstM_wf hstM_cov htd hM
                    (fun K _ _ bound hK hbnd a {R'} {φ'} hsp' hnz => by
                      have hcov_sp := hstM_cov K bound hK (le_trans (le_max_right _ _) hbnd) a hsp' hnz
                      have hcov_R := poly_mem_subring_of_defined hsp' hcov_sp.1
                      have hsep_K : (polyMapSubring φ' (M'.polyToF _) hcov_R).Separable := by
                        obtain ⟨hdisc_v, _, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ'
                          hstM_wf.cover_valid hstM_wf.cover_monic hstM_wf.cover_irred.natDegree_pos hcov_R
                        apply hdisc_iff.mp
                        obtain ⟨_, hdisc_ne⟩ := polyResultant_deriv_ne_zero_of_sep hstM_wf.cover_valid
                          hstM_wf.cover_monic hstM_wf.cover_irred.natDegree_pos hstM_wf.cover_sep
                        have hz := Bool.eq_false_iff.mpr ((M'.isZero_iff hdisc_v).not.mpr hdisc_ne)
                        exact (hnz _ (List.mem_filter.mpr ⟨List.mem_cons_self ..,
                          by change (!((B'.field eng.K₀).isZero _)) = true; rw [hz]; rfl⟩)).2.choose_spec
                      exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz, hcov_sp.1, hcov_sp.2, hcov_R, hsep_K⟩)
                  obtain ⟨P_bad, hbad_mod, hbad_cov⟩ :=
                    elimExFreeBadBranch_spec engM hF₀_frob hB' hwf hcov (elimExTowerStratumFuel' eng dimFuel)
                      helim _ hbad_ok
                  refine (raiseThreshold_modelsCovRange
                    (foldl_towerOrStrat_modelsCovRange engM hF₀_frob _ P_bad _ hbad_mod _ _ _
                      ((hext _).weaken (fun _ _ _ _ _ _ _ h => h) fun K _ _ bound hK hbnd a ⟨_, hholds⟩ => by
                        have hM_le : _ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                          (le_trans (foldl_max_le _ _ _).1 hbnd))
                        obtain ⟨x₀, hx₀⟩ := elimExFree_nontriv_fwd engM hB' hwf hcov htriv hK a hM_le hholds
                        have hpt_x0 : st.PointOn engM hK (Fin.cons x₀ a) := by
                          rcases hx₀ with ⟨F1, i1, M1, hB1, R1, φ1, hsp1, hnz1, hcov1, hgal1, hcovR1, hsep1, _⟩
                          exact ⟨F1, i1, M1, hB1, R1, φ1, hsp1, hnz1, hcov1, hgal1, hcovR1, hsep1⟩
                        exact (⟨x₀, hpt_x0, hx₀⟩ : ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
                          st.Holds engM hK (Fin.cons x₀ a)))) _).weaken ?_ ?_
                  · intro K _ _ bound hK hbnd a ⟨x₀, hpt_st, hdef_st, hholds_st⟩
                    have hbad_le : _ := le_trans (le_max_right _ _) hbnd
                    have hfold_th : ∀ (ls : List (TowerStrat α₀ n)) (S0 : TowerStrat α₀ n),
                        S0.threshold ≤ (ls.foldl (towerOrStrat eng) S0).threshold := by
                      intro ls; induction ls with
                      | nil => intro S0; exact le_refl _
                      | cons S rest ihL =>
                          intro S0; simp only [List.foldl_cons]
                          exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (ihL (towerOrStrat eng S0 S))
                    have hmain_le := le_trans (hfold_th _ _) (le_trans (le_max_left _ _) hbnd)
                    have hM_le : _ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                      (le_trans (foldl_max_le _ _ _).1 hmain_le))
                    have hGS_le : _ := le_trans (le_max_right _ _) hM_le
                    have hpt_st' := hpt_st
                    obtain ⟨F1, _, M1, hB1, R1, φ1, hsp1, _, _, _, _, _⟩ := hpt_st'
                    obtain ⟨rfl, hinst1, hM1⟩ := TowerWF.det hwf.towerWF hB1; cases hinst1; cases hM1
                    obtain ⟨R', φ', hsp'⟩ := towerSpec_free_inv hsp1
                    have hcov1 := hcov_spec K hK hGS_le a x₀ hdef_st hsp'
                    rcases Classical.em _ with hall | hall
                    · have hpt_m := hcov1 hall
                      have hst_h : towerStratumHeight eng.elemHeight st ≤ bound :=
                        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
                          (le_trans (le_max_left _ _) hGS_le)))
                      have h1 : _ := le_trans (le_max_left _ _) hGS_le
                      have h11 : _ := le_trans (le_max_left _ _) h1
                      have h12 : _ := le_trans (le_max_right _ _) h1
                      have h2 : _ := le_trans (le_max_right _ _) hGS_le
                      have hGS_bwd := max_le
                        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h11)))
                          (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h11)))
                            (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h11)))
                              h2)))
                        (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h11))
                          (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h12)))
                            (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h12)))
                              (max_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h12)))
                                (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h12)))
                                  (max_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h12)))
                                    (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h12)))
                                      (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h12)))
                                        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h12)))
                                          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h11))))))))))))
                      have hholds_m := elimExFree_nontriv_bwd engM hB' hwf htriv hK a hst_h hGS_bwd hpt_m ⟨x₀, hholds_st⟩
                      exact Or.inl ⟨hpt_m, hholds_m⟩
                    · right
                      push_neg at hall
                      obtain ⟨b, hb, hb_def, hb_0⟩ := hall
                      have hb_R := ElemDefinedAt.mem_subring hsp' hb_def
                      exact hbad_cov K hK hbad_le a x₀ hpt_st hdef_st hholds_st hsp' b hb hb_def ⟨hb_R, hb_0 hb_R⟩
                  · intro K _ _ bound hK hbnd a h
                    rcases h with h1 | ⟨_, _, h2⟩
                    · exact h1
                    · exact h2 (le_trans (le_max_right _ _) hbnd)
      · have hcon_f : st.con.any id = false := Bool.eq_false_iff.mpr hcon
        simp only [hcon_f, Bool.not_false, ↓reduceIte]
        refine (towerStratBot_modelsCovRange engM h01 n).weaken ?_ (fun _ _ _ _ _ _ _ h => h.elim)
        intro K _ _ bound hK _ a ⟨x₀, _, _, hholds⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, i, _, _, _, hci⟩ := hholds
        have hi_lt : i.val < st.con.length := by
          obtain ⟨F, _, M, hwf⟩ := hwf_ex
          rw [hwf.con_length]; exact i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some] at hci
        have hany : st.con.any id = true :=
          List.any_eq_true.mpr ⟨st.con[i.val], List.getElem_mem hi_lt, hci⟩
        exact absurd hany (by rw [hcon_f]; decide)

/-! ## Section 3: `towerElimEx'_modelsCov`, `towerStratify'_modelsCov`, and `decideFinFieldsTower'_iff` -/

/-- Existential quantifier elimination preserves `TowerStrat.ModelsCov`. -/
theorem towerElimEx'_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1)
    {n : ℕ} {S : TowerStrat α₀ (n + 1)}
    {P : (K : Type) → [Field K] → [Fintype K] → (Fin (n + 1) → K) → Prop}
    (hS : S.ModelsCov engM P) :
    (towerElimEx' eng S).ModelsCov engM (fun K _ _ a => ∃ x₀ : K, P K (Fin.cons x₀ a)) := by
  dsimp only [towerElimEx']
  let results := S.strata.map fun st => elimExTowerStratumFuel' eng (st.shape.dim + 1) st
  let P_lo : TowerStrat α₀ n → (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop :=
    fun S' K _ _ _ hK a =>
      ∃ st ∈ S.strata, S' = elimExTowerStratumFuel' eng (st.shape.dim + 1) st ∧
        ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧
          TowerDefinedAt engM hK st.tower (Fin.cons x₀ a) ∧ st.Holds engM hK (Fin.cons x₀ a)
  let P_hi : TowerStrat α₀ n → (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop :=
    fun _ K _ _ bound hK a => S.threshold ≤ bound → ∃ x₀ : K, P K (Fin.cons x₀ a)
  have hres_mod : ∀ S' ∈ results, S'.ModelsCovRange engM (P_lo S') (P_hi S') := by
    intro S' hS'
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hS'
    have h1 := elimExTowerStratumFuel'_spec engM hF₀_frob h01 (st.shape.dim + 1) st
      (hS.1 st hst).1 (hS.1 st hst).2.1 (Nat.lt_succ_self _)
    refine ⟨h1.1, fun K _ _ bound hK hth a => ⟨(h1.2 K hK hth a).1, fun st' hst' hpt' => ⟨?_, ?_⟩⟩⟩
    · rintro ⟨st2, hst2, heqS, hex2⟩
      have h2 := elimExTowerStratumFuel'_spec engM hF₀_frob h01 (st2.shape.dim + 1) st2
        (hS.1 st2 hst2).1 (hS.1 st2 hst2).2.1 (Nat.lt_succ_self _)
      rw [← heqS] at h2
      exact ((h2.2 K hK hth a).2 st' hst' hpt').1 hex2
    · intro hholds' hS_le
      obtain ⟨x₀, hpt_st, hholds_st⟩ := ((h1.2 K hK hth a).2 st' hst' hpt').2 hholds'
      exact ⟨x₀, ((hS.2 K hK hS_le (Fin.cons x₀ a)).2 st hst hpt_st).mp hholds_st⟩
  have hfold := foldl_towerOrStrat_modelsCovRange engM hF₀_frob results P_lo P_hi hres_mod
    (towerStratBot eng.K₀ n) _ _ (towerStratBot_modelsCovRange engM h01 n)
  have hth := raiseThreshold_modelsCovRange hfold S.threshold
  rw [max_comm] at hth
  refine (hth.weaken ?_ ?_).toModelsCov
  · intro K _ _ bound hK hbnd a ⟨x₀, hPx⟩
    have hS_le : S.threshold ≤ bound := le_trans (le_max_left _ _) hbnd
    obtain ⟨st, hst, hpt, hdef⟩ := (hS.2 K hK hS_le (Fin.cons x₀ a)).1
    have hholds := ((hS.2 K hK hS_le (Fin.cons x₀ a)).2 st hst hpt).mpr hPx
    exact Or.inr ⟨elimExTowerStratumFuel' eng (st.shape.dim + 1) st, List.mem_map_of_mem hst,
      st, hst, rfl, x₀, hpt, hdef, hholds⟩
  · intro K _ _ bound hK hbnd a h
    rcases h with hFalse | ⟨_, _, hP⟩
    · exact hFalse.elim
    · exact hP (le_trans (le_max_left _ _) hbnd)

private lemma env_cons_eq {K : Type*} [CommRing K] {n : ℕ} (x₀ : K) (a : Fin n → K) :
    (fun i : ℕ => if h : i < n + 1 then Fin.cons (α := fun _ => K) x₀ a ⟨i, h⟩ else (0 : K)) =
      consEnv x₀ (fun i : ℕ => if h : i < n then a ⟨i, h⟩ else (0 : K)) := by
  funext i; cases i with
  | zero => simp [consEnv]
  | succ j => simp [consEnv, Fin.cons]

/-- Every `RingForm` is modeled by `towerStratify' eng n φ` over all large finite fields. -/
theorem towerStratify'_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1)
    (φ : RingForm) :
    ∀ (n : ℕ), (towerStratify' eng n φ).ModelsCov engM
      (fun K _ _ a => φ.eval (fun i => if h : i < n then a ⟨i, h⟩ else 0)) := by
  induction φ with
  | bot => intro n; exact towerStratBot_modelsCov engM h01 n
  | top => intro n; exact towerStratTop_modelsCov engM h01 n
  | eq t₁ t₂ => intro n; exact towerOfAtomEq_modelsCov engM hF₀_frob h01 n t₁ t₂
  | not φ ih => intro n; exact towerNotStrat_modelsCov (ih n)
  | and φ ψ ih1 ih2 => intro n; exact towerAndStrat_modelsCov engM hF₀_frob (ih1 n) (ih2 n)
  | or φ ψ ih1 ih2 => intro n; exact towerOrStrat_modelsCov engM hF₀_frob (ih1 n) (ih2 n)
  | ex φ ih =>
      intro n
      have h1 := towerElimEx'_modelsCov engM hF₀_frob h01 (ih (n + 1))
      refine ⟨h1.1, fun K _ _ bound hK hb a => ⟨(h1.2 K hK hb a).1, fun st hst hpt => ?_⟩⟩
      refine ((h1.2 K hK hb a).2 st hst hpt).trans ?_
      simp only [RingForm.eval, env_cons_eq]
  | all φ ih =>
      intro n
      have h1 := towerNotStrat_modelsCov
        (towerElimEx'_modelsCov engM hF₀_frob h01 (towerNotStrat_modelsCov (ih (n + 1))))
      refine ⟨h1.1, fun K _ _ bound hK hb a => ⟨(h1.2 K hK hb a).1, fun st hst hpt => ?_⟩⟩
      refine ((h1.2 K hK hb a).2 st hst hpt).trans ?_
      simp only [RingForm.eval, env_cons_eq, not_exists, not_not]

/-- Correctness of `checkPrimePowersUpToFuel`. -/
lemma checkPrimePowersUpToFuel_iff (p bound : ℕ) [Fact p.Prime] (φ : RingForm) :
    ∀ (fuel k : ℕ), 1 ≤ k → p ^ k + fuel > bound →
      (checkPrimePowersUpToFuel p bound φ fuel k (p ^ k) = true ↔
        ∀ (K : Type) [Field K] [Fintype K],
          ringChar K = p → p ^ k ≤ Fintype.card K → Fintype.card K ≤ bound →
          φ.eval (K := K) (fun _ => 0)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro k _ hgt
      simp only [checkPrimePowersUpToFuel, true_iff]
      intro K _ _ _ hle1 hle2; omega
  | succ fuel ih =>
      intro k hk hgt
      have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hmaxp : max p 2 = p := max_eq_left hp_ge2
      dsimp only [checkPrimePowersUpToFuel]
      by_cases hpk : p ^ k > bound
      · simp only [hpk, ↓reduceIte, true_iff]
        intro K _ _ _ hle1 hle2; omega
      · simp only [hpk, ↓reduceIte, Bool.and_eq_true, hmaxp, ← pow_succ]
        have hlt_pow : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self k)
        have hih := ih (k + 1) (by omega) (by omega)
        rw [checkFinField_iff p k hk φ, hih]
        constructor
        · rintro ⟨hhere, hrest⟩ K _ _ hchar hle1 hle2
          by_cases heq : Fintype.card K = p ^ k
          · exact hhere K heq
          · obtain ⟨m, _, hcard⟩ := FiniteField.card K (ringChar K)
            rw [hchar] at hcard
            have hm_gt : k < (m : ℕ) := by
              by_contra hle; push_neg at hle
              have := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle
              omega
            exact hrest K hchar (hcard ▸ Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm_gt) hle2
        · intro hall
          refine ⟨fun K _ _ hcard => ?_, fun K _ _ hchar hle1 hle2 => hall K hchar (le_trans (le_of_lt hlt_pow) hle1) hle2⟩
          have hchar : ringChar K = p := by
            obtain ⟨m, hp', hcard'⟩ := FiniteField.card K (ringChar K)
            have hdiv : ringChar K ∣ p ^ k := by
              rw [← hcard, hcard']; exact dvd_pow_self _ m.ne_zero
            exact (Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) hp'.ne_one).mp (hp'.dvd_of_dvd_pow hdiv) |>.symm
          exact hall K hchar (hcard ▸ le_refl _) (by omega)

/-- `engineFp1 p` satisfies `TowerEngineModel` (identical to `engineFp_model p` with unit `elemHeight`). -/
noncomputable def engineFp1_model (p : ℕ) [Fact p.Prime] :
    TowerEngineModel (engineFp1 p) (ZMod p) (fpFieldModel p) where
  validFinField := (engineFp_model p).validFinField
  baseSubring := (engineFp_model p).baseSubring
  mem_baseSubring _ _ := trivial
  specHom := (engineFp_model p).specHom
  specHom_ne_zero K _ _ bound hK c _ _ hne := by
    change zmodToField hK.1 ((fpFieldModel p).toF c) ≠ 0
    exact mt (fun h => (zmodToField hK.1).injective (h.trans (map_zero _).symm)) hne
  validFinField_mono := (engineFp_model p).validFinField_mono
  baseSubring_mono := (engineFp_model p).baseSubring_mono
  specHom_mono := (engineFp_model p).specHom_mono
  card_gt_bound := (engineFp_model p).card_gt_bound
  charP_spec := (engineFp_model p).charP_spec
  specHom_frob := (engineFp_model p).specHom_frob
  factorTower_spec := (engineFp_model p).factorTower_spec
  splitTower_spec := (engineFp_model p).splitTower_spec
  geomSplit_spec := (engineFp_model p).geomSplit_spec
  base_chebotarev := (engineFp_model p).base_chebotarev

/-- Fixed-characteristic decision procedure correctness (`decideFinFieldsCharP'`). -/
theorem decideFinFieldsCharP'_iff (p : ℕ) [Fact p.Prime] (φ : RingForm) :
    decideFinFieldsCharP' p φ = true ↔
      ∀ (K : Type) [Field K] [Fintype K], ringChar K = p → φ.eval (K := K) (fun _ => 0) := by
  dsimp only [decideFinFieldsCharP']
  rw [Bool.and_eq_true]
  have hF₀_frob : (engineFp1 p).charP ≠ 0 → ∀ x : ZMod p, x ^ (engineFp1 p).charP = x := fun _ x =>
    ZMod.pow_card x
  have h01 : (engineFp1 p).elemHeight (engineFp1 p).K₀.zero ≤ 1 ∧
      (engineFp1 p).elemHeight (engineFp1 p).K₀.one ≤ 1 := ⟨le_refl 1, le_refl 1⟩
  have hmod := towerStratify'_modelsCov (engineFp1_model p) hF₀_frob h01 φ 0
  have hdec := towerDecideStrat0_iff hmod.toModels
  have hpow1 : p ^ 1 = p := pow_one p
  have hchk := checkPrimePowersUpToFuel_iff p (towerStratify' (engineFp1 p) 0 φ).threshold φ
    ((towerStratify' (engineFp1 p) 0 φ).threshold + 1) 1 (le_refl 1) (by omega)
  rw [hpow1] at hchk
  have hev0 : ∀ (K : Type) [Field K] [Fintype K],
      (fun i : ℕ => if h : i < 0 then (Fin.elim0 : Fin 0 → K) ⟨i, h⟩ else (0 : K)) = (fun _ => 0) := by
    intro K _ _; funext i; simp
  rw [hdec, hchk]
  constructor
  · rintro ⟨hlarge, hsmall⟩ K _ _ hchar
    by_cases hgt : (towerStratify' (engineFp1 p) 0 φ).threshold < Fintype.card K
    · have h1 := hlarge K ⟨hchar, hgt⟩
      rwa [hev0 K] at h1
    · have hle : Fintype.card K ≤ (towerStratify' (engineFp1 p) 0 φ).threshold := by omega
      have hge_p : p ≤ Fintype.card K := by
        obtain ⟨m, _, hcard⟩ := FiniteField.card K (ringChar K)
        rw [hchar] at hcard
        rw [hcard]
        exact le_trans (by simp) (Nat.pow_le_pow_right (Fact.out : p.Prime).pos m.pos)
      exact hsmall K hchar hge_p hle
  · intro hall
    refine ⟨fun K _ _ hK => ?_, fun K _ _ hchar _ _ => hall K hchar⟩
    rw [hev0 K]; exact hall K hK.1

/-- **Main Theorem (Ax 1968)**: `decideFinFieldsTower' φ = true` iff `φ` holds in every finite field `K`. -/
theorem decideFinFieldsTower'_iff (φ : RingForm) :
    decideFinFieldsTower' φ = true ↔
      ∀ (K : Type) [Field K] [Fintype K], φ.eval (K := K) (fun _ => 0) := by
  dsimp only [decideFinFieldsTower']
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, checkAllFinFieldsUpTo_iff]
  have hF₀_frob : engineQ.charP ≠ 0 → ∀ x : ℚ, x ^ engineQ.charP = x := fun h => absurd rfl h
  have h01 : engineQ.elemHeight engineQ.K₀.zero ≤ 1 ∧ engineQ.elemHeight engineQ.K₀.one ≤ 1 := by
    decide
  have hmod := towerStratify'_modelsCov engineQ_model hF₀_frob h01 φ 0
  have hdec := towerDecideStrat0_iff hmod.toModels
  have hev0 : ∀ (K : Type) [Field K] [Fintype K],
      (fun i : ℕ => if h : i < 0 then (Fin.elim0 : Fin 0 → K) ⟨i, h⟩ else (0 : K)) = (fun _ => 0) := by
    intro K _ _; funext i; simp
  rw [hdec]
  constructor
  · rintro ⟨⟨hlarge, hcharP⟩, hsmall⟩ K _ _
    by_cases hcard_le : Fintype.card K ≤ (towerStratify' engineQ 0 φ).threshold
    · exact hsmall K hcard_le
    · by_cases hchar_le : ringChar K ≤ (towerStratify' engineQ 0 φ).threshold
      · have hp : (ringChar K).Prime := by
          obtain ⟨_, hp, _⟩ := FiniteField.card K (ringChar K); exact hp
        haveI : Fact (ringChar K).Prime := ⟨hp⟩
        have hmem : ringChar K ∈ List.range ((towerStratify' engineQ 0 φ).threshold + 1) :=
          List.mem_range.mpr (by omega)
        have h1 := hcharP (ringChar K) hmem
        have hisp : isPrimeBool (ringChar K) = true := (isPrimeBool_iff (ringChar K)).mpr hp
        rw [hisp, if_pos rfl] at h1
        exact (decideFinFieldsCharP'_iff (ringChar K) φ).mp h1 K rfl
      · have h1 := hlarge K ⟨by omega, by omega⟩
        rwa [hev0 K] at h1
  · intro hall
    refine ⟨⟨fun K _ _ _ => ?_, fun p _ => ?_⟩, fun K _ _ _ => hall K⟩
    · rw [hev0 K]; exact hall K
    · split_ifs with hp
      · have hp' : p.Prime := (isPrimeBool_iff p).mp hp
        haveI : Fact p.Prime := ⟨hp'⟩
        exact (decideFinFieldsCharP'_iff p φ).mpr fun K _ _ _ => hall K
      · rfl

end FODecide.FinFields
