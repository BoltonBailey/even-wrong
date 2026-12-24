/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerOpsProof

/-!
# Soundness & Completeness of Stratum Specialization, Restriction, and Boolean Operations

Proves:
1. `evalInTower_defined_some` (+ `evalPolyInTower_defined_some`, `evalListInTower_defined_some`,
   `evalPolyListInTower_defined_some`): if an element / polynomial / list is `ElemDefinedAt` on
   `B_src` at `a`, then `eval*InTower` on any sub-tower `B_dst` containing `a` succeeds (`some`)
   and all returned denominators map to nonzero elements of `K`.
2. `specializeStratumFuel_spec`, `specializeStratum_spec`, `restrictStratumZero_spec`, and
   `towerOfAtomEq_models`.
3. `restrictStratumByAlgEqFuel_spec`, `restrictStrataByTowerEqs_spec`,
   `combineSameTowerFuel_spec`, `intersectTowerStrata_spec`, and `combineTowerStrat_models`
   (`towerAndStrat_models`, `towerOrStrat_models`).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: `eval*InTower_defined_some` (Eliminating `none` Branches at Defined Points) -/

private lemma foldl_max_le {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨le_refl _, fun _ h => by simp at h⟩
  | a :: rest, init => by
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := foldl_max_le f rest (max init (f a))
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'

private lemma mapOptWithDens_defined_some {α β : Type}
    {f : α → Option (β × List β)} {P : α → Prop} {Q : β → Prop}
    {R : α → β → Prop}
    (hf : ∀ a, P a → ∃ y ds, f a = some (y, ds) ∧ (∀ d ∈ ds, Q d) ∧ R a y) :
    ∀ (l : List α), (∀ a ∈ l, P a) →
      ∃ ys ds, mapOptWithDens f l = some (ys, ds) ∧
        (∀ d ∈ ds, Q d) ∧
        ∃ hlen : ys.length = l.length,
          ∀ (i : ℕ) (hi : i < l.length), R l[i] (ys[i]'(hlen ▸ hi)) := by
  intro l
  induction l with
  | nil =>
      intro _
      exact ⟨[], [], rfl, fun _ h => by simp at h, rfl, fun _ hi => by simp at hi⟩
  | cons a rest ih =>
      intro hP
      obtain ⟨y, d1, hf1, hQ1, hR1⟩ := hf a (hP a (List.mem_cons_self ..))
      obtain ⟨ys, d2, hf2, hQ2, hlen, hR2⟩ := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      refine ⟨y :: ys, d1 ++ d2, ?_, ?_, by simp [hlen], ?_⟩
      · simp only [mapOptWithDens, hf1, hf2]
      · intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact hQ1 d h1
        · exact hQ2 d h2
      · intro i hi
        cases i with
        | zero => exact hR1
        | succ i' => exact hR2 i' (Nat.lt_of_succ_lt_succ hi)

set_option maxHeartbeats 400000 in
/-- If `e` is valid and `ElemDefinedAt` on `B_src` at `a_src`, then `evalInTower` into `B_dst`
succeeds (`some (y, dens)`) with ALL denominators nonzero under `φ_dst`, and `φ_dst(y) = Frob^{M_exp}(φ_src(e))`. -/
lemma evalInTower_defined_some {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src) :
    ∀ {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k),
      (∀ (i : Fin k),
        M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) →
      ∀ (e : s_src.Elem α₀), M_src.valid e → ElemDefinedAt engM hK B_src a_src e →
        ∃ (y : s_dst.Elem α₀) (dens : List (s_dst.Elem α₀)),
          evalInTower eng.K₀ B_dst vars e = some (y, dens) ∧
          M_dst.valid y ∧
          (∀ d ∈ dens, M_dst.valid d ∧ M_dst.toF d ≠ 0 ∧
            ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
          ∃ (hy : M_dst.toF y ∈ R_dst) (he : M_src.toF e ∈ R_src),
            φ_dst ⟨M_dst.toF y, hy⟩ = frobPowK eng.charP M_exp (φ_src ⟨M_src.toF e, he⟩) := by
  induction hsp_src with
  | base _ =>
      intro vars _ _ e he_v he_def
      obtain ⟨_, hc_R⟩ := he_def
      obtain ⟨_, hmem, heq⟩ := hsp_dst.const_spec he_v hc_R
      obtain ⟨he_src, he_src_eq⟩ := specLocHom_mem (engM.specHom K bound hK) hc_R
      refine ⟨B_dst.const eng.K₀ e, [], rfl, hB_dst.const_valid he_v,
        fun _ h => by simp at h, hmem, he_src, ?_⟩
      rw [heq, he_src_eq, engM.frobPowK_specHom hK M_exp ⟨M₀.toF e, hc_R⟩]
  | @free k' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro vars hlen hvars e he_v he_def
      cases vars with
      | nil => simp at hlen
      | cons v₀ vars' =>
          have hlen' : vars'.length = k' := by simp at hlen; omega
          have hv₀ := hvars ⟨0, Nat.zero_lt_succ k'⟩
          simp only [List.getElem_cons_zero, BaseTower.frobPows,
            List.getD_cons_zero, frobPowK_zero_exp] at hv₀
          have hvars' : ∀ (i : Fin k'),
              M_dst.valid (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp
                    (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i; simpa [BaseTower.frobPows] using hvars i.succ
          obtain ⟨hnum_def, hden_def, hden_nz_K⟩ := he_def
          have hnum_v : M'.PolyValid e.num := he_v.1
          have hden_v : M'.PolyValid e.den := he_v.2.1
          have hstep : ∀ c, (M'.valid c ∧ ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c) →
              ∃ y ds, evalInTower eng.K₀ B_dst vars' c = some (y, ds) ∧
                (∀ d ∈ ds, M_dst.valid d ∧ M_dst.toF d ≠ 0 ∧
                  ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
                (M_dst.valid y ∧ ∃ (hy : M_dst.toF y ∈ R_dst) (hc : M'.toF c ∈ R'),
                  φ_dst ⟨M_dst.toF y, hy⟩ = frobPowK eng.charP M_exp (φ' ⟨M'.toF c, hc⟩)) := by
            intro c ⟨hc_v, hc_d⟩
            obtain ⟨y, ds, hev, hy_v, hds, hy_R, hc_R, heq⟩ := ih hlen' hvars' c hc_v hc_d
            exact ⟨y, ds, hev, hds, hy_v, hy_R, hc_R, heq⟩
          obtain ⟨pnum, dnum, hnum_ev, hdnum, hlen_num, hnum_at⟩ :=
            mapOptWithDens_defined_some hstep e.num (fun c hc => ⟨hnum_v c hc, hnum_def c hc⟩)
          obtain ⟨pden, dden, hden_ev, hdden, hlen_den, hden_at⟩ :=
            mapOptWithDens_defined_some hstep e.den (fun c hc => ⟨hden_v c hc, hden_def c hc⟩)
          have hpnum_v : M_dst.PolyValid pnum := fun c hc => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
            exact (hnum_at i (hlen_num ▸ hi)).1
          have hpden_v : M_dst.PolyValid pden := fun c hc => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
            exact (hden_at i (hlen_den ▸ hi)).1
          have hnum_R_dst : ∀ j, (M_dst.polyToF pnum).coeff j ∈ R_dst := fun j => by
            rw [M_dst.polyToF_coeff]
            by_cases hj : j < pnum.length
            · rw [List.getElem?_eq_getElem hj]
              exact (hnum_at j (hlen_num ▸ hj)).2.choose
            · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
          have hden_R_dst : ∀ j, (M_dst.polyToF pden).coeff j ∈ R_dst := fun j => by
            rw [M_dst.polyToF_coeff]
            by_cases hj : j < pden.length
            · rw [List.getElem?_eq_getElem hj]
              exact (hden_at j (hlen_den ▸ hj)).2.choose
            · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
          have hnum_R' : ∀ j, (M'.polyToF e.num).coeff j ∈ R' :=
            poly_mem_subring_of_defined hsp' hnum_def
          have hden_R' : ∀ j, (M'.polyToF e.den).coeff j ∈ R' :=
            poly_mem_subring_of_defined hsp' hden_def
          let fK : K →+* K := frobPowHom (engM.charP_K hK) M_exp
          have hfK_apply : ∀ x : K, fK x = frobPowK eng.charP M_exp x := fun x =>
            frobPowHom_apply (engM.charP_K hK) M_exp x
          have hpnum_map : polyMapSubring φ_dst (M_dst.polyToF pnum) hnum_R_dst =
              (polyMapSubring φ' (M'.polyToF e.num) hnum_R').map fK := by
            ext j
            rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff, hfK_apply]
            by_cases hj : j < e.num.length
            · have hjD : j < pnum.length := hlen_num.symm ▸ hj
              obtain ⟨_, hy, hc, heq⟩ := hnum_at j hj
              have h1 : (⟨(M_dst.polyToF pnum).coeff j, hnum_R_dst j⟩ : R_dst) =
                  ⟨M_dst.toF pnum[j], hy⟩ := Subtype.ext (by
                    dsimp only; rw [M_dst.polyToF_coeff, List.getElem?_eq_getElem hjD])
              have h2 : (⟨(M'.polyToF e.num).coeff j, hnum_R' j⟩ : R') =
                  ⟨M'.toF e.num[j], hc⟩ := Subtype.ext (by
                    dsimp only; rw [M'.polyToF_coeff, List.getElem?_eq_getElem hj])
              rw [h1, h2, heq]
            · have hjD : ¬ j < pnum.length := by omega
              have h1 : (⟨(M_dst.polyToF pnum).coeff j, hnum_R_dst j⟩ : R_dst) = 0 :=
                Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff, List.getElem?_eq_none (by omega)]; rfl)
              have h2 : (⟨(M'.polyToF e.num).coeff j, hnum_R' j⟩ : R') = 0 :=
                Subtype.ext (by dsimp only; rw [M'.polyToF_coeff, List.getElem?_eq_none (by omega)]; rfl)
              rw [h1, h2, map_zero, map_zero, ← hfK_apply, map_zero]
          have hpden_map : polyMapSubring φ_dst (M_dst.polyToF pden) hden_R_dst =
              (polyMapSubring φ' (M'.polyToF e.den) hden_R').map fK := by
            ext j
            rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff, hfK_apply]
            by_cases hj : j < e.den.length
            · have hjD : j < pden.length := hlen_den.symm ▸ hj
              obtain ⟨_, hy, hc, heq⟩ := hden_at j hj
              have h1 : (⟨(M_dst.polyToF pden).coeff j, hden_R_dst j⟩ : R_dst) =
                  ⟨M_dst.toF pden[j], hy⟩ := Subtype.ext (by
                    dsimp only; rw [M_dst.polyToF_coeff, List.getElem?_eq_getElem hjD])
              have h2 : (⟨(M'.polyToF e.den).coeff j, hden_R' j⟩ : R') =
                  ⟨M'.toF e.den[j], hc⟩ := Subtype.ext (by
                    dsimp only; rw [M'.polyToF_coeff, List.getElem?_eq_getElem hj])
              rw [h1, h2, heq]
            · have hjD : ¬ j < pden.length := by omega
              have h1 : (⟨(M_dst.polyToF pden).coeff j, hden_R_dst j⟩ : R_dst) = 0 :=
                Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff, List.getElem?_eq_none (by omega)]; rfl)
              have h2 : (⟨(M'.polyToF e.den).coeff j, hden_R' j⟩ : R') = 0 :=
                Subtype.ext (by dsimp only; rw [M'.polyToF_coeff, List.getElem?_eq_none (by omega)]; rfl)
              rw [h1, h2, map_zero, map_zero, ← hfK_apply, map_zero]
          obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
          obtain ⟨hnv_v, hnv_R, hnv_eq⟩ := polyEval_spec_subring φ_dst hpnum_v hnum_R_dst hv₀.1 hv₀_R
          obtain ⟨hdv_v, hdv_R, hdv_eq⟩ := polyEval_spec_subring φ_dst hpden_v hden_R_dst hv₀.1 hv₀_R
          have hdv_frob : φ_dst ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) pden v₀), hdv_R⟩ =
              fK ((polyMapSubring φ' (M'.polyToF e.den) hden_R').eval (a' 0)) := by
            rw [hdv_eq, hpden_map, hv₀_eq, ← hfK_apply, Polynomial.eval_map_apply]; rfl
          have hnv_frob : φ_dst ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) pnum v₀), hnv_R⟩ =
              fK ((polyMapSubring φ' (M'.polyToF e.num) hnum_R').eval (a' 0)) := by
            rw [hnv_eq, hpnum_map, hv₀_eq, ← hfK_apply, Polynomial.eval_map_apply]; rfl
          have hden_eval_ne : (polyMapSubring φ' (M'.polyToF e.den) hden_R').eval (a' 0) ≠ 0 := by
            obtain ⟨hden_R'2, hne2⟩ := hden_nz_K F' M' hB' R' φ' hsp'
            rwa [polyMapSubring_proof_irrel φ' _ hden_R' hden_R'2]
          have hdv_φ_ne : φ_dst ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) pden v₀), hdv_R⟩ ≠ 0 := by
            rw [hdv_frob]; exact (map_ne_zero fK).mpr hden_eval_ne
          have hdv_F_ne : M_dst.toF (polyEval (B_dst.field eng.K₀) pden v₀) ≠ 0 := fun h0 =>
            hdv_φ_ne (by rw [show (⟨M_dst.toF _, hdv_R⟩ : R_dst) = 0 from Subtype.ext h0, map_zero])
          have hdv_isZ : (B_dst.field eng.K₀).isZero (polyEval (B_dst.field eng.K₀) pden v₀) = false :=
            Bool.eq_false_iff.mpr ((M_dst.isZero_iff hdv_v).not.mpr hdv_F_ne)
          let nv := polyEval (B_dst.field eng.K₀) pnum v₀
          let dv := polyEval (B_dst.field eng.K₀) pden v₀
          let res := (B_dst.field eng.K₀).mul nv ((B_dst.field eng.K₀).inv dv)
          have hres_v : M_dst.valid res := M_dst.valid_mul hnv_v (M_dst.valid_inv hdv_v)
          obtain ⟨hdv_inv_R, hdv_inv_eq⟩ := hsp_dst.inv_mem hdv_R hdv_φ_ne
          have hres_toF : M_dst.toF res = M_dst.toF nv * (M_dst.toF dv)⁻¹ := by
            rw [M_dst.toF_mul hnv_v (M_dst.valid_inv hdv_v), M_dst.toF_inv hdv_v]
          have hres_R : M_dst.toF res ∈ R_dst := hres_toF ▸ R_dst.mul_mem hnv_R hdv_inv_R
          have he_R : (ratFuncModel M').toF e ∈ ratFuncSpecSubring φ' (a' 0) :=
            ⟨M'.polyToF e.num, M'.polyToF e.den, hnum_R', hden_R', hden_eval_ne, rfl⟩
          refine ⟨res, dv :: (dnum ++ dden), ?_, hres_v, ?_, hres_R, he_R, ?_⟩
          · simp only [evalInTower, hnum_ev, hden_ev, hdv_isZ, Bool.false_eq_true, ↓reduceIte]
            rfl
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact ⟨hdv_v, hdv_F_ne, hdv_R, hdv_φ_ne⟩
            · rcases List.mem_append.mp hd' with h1 | h2
              · exact hdnum d h1
              · exact hdden d h2
          · have hsub : (⟨M_dst.toF res, hres_R⟩ : R_dst) =
                ⟨M_dst.toF nv, hnv_R⟩ * ⟨(M_dst.toF dv)⁻¹, hdv_inv_R⟩ := Subtype.ext hres_toF
            rw [hsub, map_mul, hdv_inv_eq, hnv_frob, hdv_frob, ← map_inv₀ fK, ← map_mul,
              ← div_eq_mul_inv, hfK_apply]
            congr 1
            have hrf := ratFuncSpecHom_div φ' (a' 0) hnum_R' hden_R' hden_eval_ne
            exact (hrf.2).symm.trans (by congr 1)
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro vars hlen hvars e he_v he_def
      cases vars with
      | nil => simp at hlen
      | cons v₀ vars' =>
          have hlen' : vars'.length = k' := by simp at hlen; omega
          have hv₀ := hvars ⟨0, Nat.zero_lt_succ k'⟩
          simp only [List.getElem_cons_zero, BaseTower.frobPows, List.getD_cons_zero] at hv₀
          have hvars' : ∀ (i : Fin k'),
              M_dst.valid (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp
                    (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i; simpa [BaseTower.frobPows] using hvars i.succ
          have hstep : ∀ c, (M'.valid c ∧ ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c) →
              ∃ y ds, evalInTower eng.K₀ B_dst vars' c = some (y, ds) ∧
                (∀ d ∈ ds, M_dst.valid d ∧ M_dst.toF d ≠ 0 ∧
                  ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) ∧
                (M_dst.valid y ∧ ∃ (hy : M_dst.toF y ∈ R_dst) (hc : M'.toF c ∈ R'),
                  φ_dst ⟨M_dst.toF y, hy⟩ = frobPowK eng.charP M_exp (φ' ⟨M'.toF c, hc⟩)) := by
            intro c ⟨hc_v, hc_d⟩
            obtain ⟨y, ds, hev, hy_v, hds, hy_R, hc_R, heq⟩ := ih hlen' hvars' c hc_v hc_d
            exact ⟨y, ds, hev, hds, hy_v, hy_R, hc_R, heq⟩
          let eL : Poly (s'.Elem α₀) := e
          obtain ⟨pe, dens, he_ev, hdens, hlen_e, he_at⟩ :=
            mapOptWithDens_defined_some hstep eL (fun c hc => ⟨he_v.1 c hc, he_def c hc⟩)
          have hpe_v : M_dst.PolyValid pe := fun c hc => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
            exact (he_at i (hlen_e ▸ hi)).1
          have hpe_R_dst : ∀ j, (M_dst.polyToF pe).coeff j ∈ R_dst := fun j => by
            rw [M_dst.polyToF_coeff]
            by_cases hj : j < pe.length
            · rw [List.getElem?_eq_getElem hj]
              exact (he_at j (hlen_e ▸ hj)).2.choose
            · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
          have he_R' : ∀ j, (M'.polyToF eL).coeff j ∈ R' :=
            poly_mem_subring_of_defined hsp' he_def
          let fK : K →+* K := frobPowHom (engM.charP_K hK) M_exp
          have hfK_apply : ∀ x : K, fK x = frobPowK eng.charP M_exp x := fun x =>
            frobPowHom_apply (engM.charP_K hK) M_exp x
          have hpe_map : polyMapSubring φ_dst (M_dst.polyToF pe) hpe_R_dst =
              (polyMapSubring φ' (M'.polyToF eL) he_R').map fK := by
            ext j
            rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff, hfK_apply]
            by_cases hj : j < eL.length
            · have hjD : j < pe.length := hlen_e.symm ▸ hj
              obtain ⟨_, hy, hc, heq⟩ := he_at j hj
              have h1 : (⟨(M_dst.polyToF pe).coeff j, hpe_R_dst j⟩ : R_dst) =
                  ⟨M_dst.toF pe[j], hy⟩ := Subtype.ext (by
                    dsimp only; rw [M_dst.polyToF_coeff, List.getElem?_eq_getElem hjD])
              have h2 : (⟨(M'.polyToF eL).coeff j, he_R' j⟩ : R') =
                  ⟨M'.toF eL[j], hc⟩ := Subtype.ext (by
                    dsimp only; rw [M'.polyToF_coeff, List.getElem?_eq_getElem hj])
              rw [h1, h2, heq]
            · have hjD : ¬ j < pe.length := by omega
              have h1 : (⟨(M_dst.polyToF pe).coeff j, hpe_R_dst j⟩ : R_dst) = 0 :=
                Subtype.ext (by dsimp only; rw [M_dst.polyToF_coeff, List.getElem?_eq_none (by omega)]; rfl)
              have h2 : (⟨(M'.polyToF eL).coeff j, he_R' j⟩ : R') = 0 :=
                Subtype.ext (by dsimp only; rw [M'.polyToF_coeff, List.getElem?_eq_none (by omega)]; rfl)
              rw [h1, h2, map_zero, map_zero, ← hfK_apply, map_zero]
          obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
          obtain ⟨hres_v, hres_R, hres_eq⟩ := polyEval_spec_subring φ_dst hpe_v hpe_R_dst hv₀.1 hv₀_R
          obtain ⟨hmk_R, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot he_R'
          obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) hmk_R
          refine ⟨polyEval (B_dst.field eng.K₀) pe v₀, dens, ?_, hres_v, hdens, hres_R, hloc_R, ?_⟩
          · have hstep_ev : evalInTower eng.K₀ B_dst (v₀ :: vars') (e : TowerShape.Elem α₀ (.alg s')) =
                match mapOptWithDens (evalInTower eng.K₀ B_dst vars') eL with
                | some (pe, ds) => some (polyEval (B_dst.field eng.K₀) pe v₀, ds)
                | none => none := rfl
            rw [hstep_ev, he_ev]
          · rw [hres_eq, hpe_map, hv₀_eq, ← hfK_apply, Polynomial.eval_map_apply, hfK_apply]
            congr 1
            change _ = specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot)
              ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF eL), hloc_R⟩
            rw [hloc_eq, hmk_eq]; rfl

lemma evalListInTower_defined_some {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ (xs : List (s_src.Elem α₀)), (∀ x ∈ xs, M_src.valid x) →
      (∀ x ∈ xs, ElemDefinedAt engM hK B_src a_src x) →
      ∃ ys dens, evalListInTower eng.K₀ B_dst vars xs = some (ys, dens) ∧
        (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) := by
  intro xs
  induction xs with
  | nil => intro _ _; exact ⟨[], [], rfl, fun _ h => by simp at h⟩
  | cons x rest ih =>
      intro hv hd
      obtain ⟨y, d1, h1, _, hd1, _⟩ := evalInTower_defined_some hsp_dst M_exp hM_char0 hsp_src
        hlen hvars x (hv x (List.mem_cons_self ..)) (hd x (List.mem_cons_self ..))
      obtain ⟨ys, d2, h2, hd2⟩ := ih
        (fun c hc => hv c (List.mem_cons_of_mem _ hc))
        (fun c hc => hd c (List.mem_cons_of_mem _ hc))
      refine ⟨y :: ys, d1 ++ d2, ?_, ?_⟩
      · simp only [evalListInTower, h1, h2]
      · intro d hm
        rcases List.mem_append.mp hm with h | h
        · exact (hd1 d h).2.2
        · exact hd2 d h

lemma evalPolyInTower_defined_some {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i)))
    (p : Poly (s_src.Elem α₀)) (hv : M_src.PolyValid p)
    (hd : ∀ c ∈ p, ElemDefinedAt engM hK B_src a_src c) :
    ∃ pD dens, evalPolyInTower eng.K₀ B_dst vars p = some (pD, dens) ∧
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) := by
  induction p with
  | nil => exact ⟨[], [], rfl, fun _ h => by simp at h⟩
  | cons c rest ih =>
      obtain ⟨y, d1, h1, _, hd1, _⟩ := evalInTower_defined_some hsp_dst M_exp hM_char0 hsp_src
        hlen hvars c (hv c (List.mem_cons_self ..)) (hd c (List.mem_cons_self ..))
      obtain ⟨pD, d2, h2, hd2⟩ := ih
        (fun x hx => hv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      refine ⟨y :: pD, d1 ++ d2, ?_, ?_⟩
      · simp only [evalPolyInTower, h1, h2]
      · intro d hm
        rcases List.mem_append.mp hm with h | h
        · exact (hd1 d h).2.2
        · exact hd2 d h

lemma evalPolyListInTower_defined_some {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ (gs : List (Poly (s_src.Elem α₀))), (∀ g ∈ gs, M_src.PolyValid g) →
      (∀ g ∈ gs, ∀ c ∈ g, ElemDefinedAt engM hK B_src a_src c) →
      ∃ gsD dens, evalPolyListInTower eng.K₀ B_dst vars gs = some (gsD, dens) ∧
        (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) := by
  intro gs
  induction gs with
  | nil => intro _ _; exact ⟨[], [], rfl, fun _ h => by simp at h⟩
  | cons g rest ih =>
      intro hv hd
      obtain ⟨gD, d1, h1, hd1⟩ := evalPolyInTower_defined_some hsp_dst M_exp hM_char0 hsp_src
        hlen hvars g (hv g (List.mem_cons_self ..)) (hd g (List.mem_cons_self ..))
      obtain ⟨gsD, d2, h2, hd2⟩ := ih
        (fun x hx => hv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      refine ⟨gD :: gsD, d1 ++ d2, ?_, ?_⟩
      · simp only [evalPolyListInTower, h1, h2]
      · intro d hm
        rcases List.mem_append.mp hm with h | h
        · exact hd1 d h
        · exact hd2 d h

lemma evalPolyListInTower_sound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ (gs : List (Poly (s_src.Elem α₀))), (∀ g ∈ gs, M_src.PolyValid g) →
      ∀ (gsD : List (Poly (s_dst.Elem α₀))) (dens : List (s_dst.Elem α₀)),
        evalPolyListInTower eng.K₀ B_dst vars gs = some (gsD, dens) →
        ∃ hlen_gs : gsD.length = gs.length,
          ((∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
            (∀ g ∈ gs, ∀ c ∈ g, ElemDefinedAt engM hK B_src a_src c) →
            ∀ r : Fin gs.length,
              ∃ (hgD_R : ∀ j, (M_dst.polyToF (gsD[r.val]'(hlen_gs.symm ▸ r.isLt))).coeff j ∈ R_dst)
                (hg_R : ∀ j, (M_src.polyToF gs[r]).coeff j ∈ R_src),
                polyMapSubring φ_dst (M_dst.polyToF (gsD[r.val]'(hlen_gs.symm ▸ r.isLt))) hgD_R =
                  (polyMapSubring φ_src (M_src.polyToF gs[r]) hg_R).map
                    (frobPowHom (engM.charP_K hK) M_exp)) := by
  intro gs
  induction gs with
  | nil =>
      intro _ gsD dens hev
      simp only [evalPolyListInTower, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      exact ⟨rfl, fun _ _ r => Fin.elim0 r⟩
  | cons g rest ih =>
      intro hv gsD dens hev
      simp only [evalPolyListInTower] at hev
      cases h1 : evalPolyInTower eng.K₀ B_dst vars g with
      | none => rw [h1] at hev; cases hev
      | some p1 =>
          rcases p1 with ⟨gD, d1⟩
          rw [h1] at hev
          cases h2 : evalPolyListInTower eng.K₀ B_dst vars rest with
          | none => rw [h2] at hev; cases hev
          | some p2 =>
              rcases p2 with ⟨gsD', d2⟩
              rw [h2] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              have hs1 := evalPolyInTower_sound hsp_dst M_exp hM_char0 hsp_src hlen hvars
                g (hv g (List.mem_cons_self ..)) gD d1 h1
              obtain ⟨hlen_r, hs2⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) gsD' d2 h2
              refine ⟨by simp [hlen_r], fun hdens hdef r => ?_⟩
              rcases r with ⟨idx, hidx⟩
              cases idx with
              | zero =>
                  obtain ⟨hgD_R, hg_R, heq⟩ := hs1.2.2.2
                    (fun d hd => hdens d (List.mem_append_left _ hd))
                    (hdef g (List.mem_cons_self ..))
                  refine ⟨hgD_R, hg_R, heq.trans ?_⟩
                  unfold polyMapSubring; rw [Polynomial.map_map]; rfl
              | succ idx' =>
                  exact hs2 (fun d hd => hdens d (List.mem_append_right _ hd))
                    (fun x hx => hdef x (List.mem_cons_of_mem _ hx)) ⟨idx', Nat.lt_of_succ_lt_succ hidx⟩

/-- Converse of `evalInTower_defined_some`: if `evalInTower` succeeds and all returned denominators
are nonzero under `φ_dst`, and `elemHeightTower e ≤ bound`, then `e` is `ElemDefinedAt` on `B_src`! -/
lemma evalInTower_dens_imp_defined {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src) :
    ∀ {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k),
      (∀ (i : Fin k),
        M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) →
      ∀ (e : s_src.Elem α₀) (y : s_dst.Elem α₀) (dens : List (s_dst.Elem α₀)),
        M_src.valid e →
        elemHeightTower eng.elemHeight e ≤ bound →
        evalInTower eng.K₀ B_dst vars e = some (y, dens) →
        (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
        ElemDefinedAt engM hK B_src a_src e := by
  induction hsp_src with
  | base _ =>
      intro vars _ _ e _ _ he_v hh _ _
      exact ⟨he_v, engM.mem_baseSubring he_v hh⟩
  | @free k' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro vars hlen hvars e y dens he_v hh hev hdens
      cases vars with
      | nil => simp at hlen
      | cons v₀ vars' =>
          have hlen' : vars'.length = k' := by simp at hlen; omega
          have hv₀ := hvars ⟨0, Nat.zero_lt_succ k'⟩
          simp only [List.getElem_cons_zero, BaseTower.frobPows,
            List.getD_cons_zero, frobPowK_zero_exp] at hv₀
          have hvars' : ∀ (i : Fin k'),
              M_dst.valid (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp
                    (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i; simpa [BaseTower.frobPows] using hvars i.succ
          simp only [evalInTower] at hev
          cases hnum_ev : mapOptWithDens (evalInTower eng.K₀ B_dst vars') e.num with
          | none => rw [hnum_ev] at hev; cases hev
          | some pnum =>
              cases hden_ev : mapOptWithDens (evalInTower eng.K₀ B_dst vars') e.den with
              | none => rw [hnum_ev, hden_ev] at hev; cases hev
              | some pden =>
                  rw [hnum_ev, hden_ev] at hev
                  dsimp only at hev
                  by_cases hdv0 : (B_dst.field eng.K₀).isZero (polyEval (B_dst.field eng.K₀) pden.1 v₀) = true
                  · simp [hdv0] at hev
                  · simp only [hdv0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                    obtain ⟨rfl, rfl⟩ := hev
                    dsimp only [elemHeightTower] at hh
                    have hnum_le : e.num.foldl (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1 ≤ bound :=
                      le_trans (foldl_max_le (elemHeightTower eng.elemHeight) e.den _).1 hh
                    have hnum_h : ∀ c ∈ e.num, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                      le_trans ((foldl_max_le (elemHeightTower eng.elemHeight) e.num 1).2 c hc) hnum_le
                    have hden_h : ∀ c ∈ e.den, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                      le_trans ((foldl_max_le (elemHeightTower eng.elemHeight) e.den _).2 c hc) hh
                    have hmap_def : ∀ (l : List (s'.Elem α₀)) (ys ds : List (s_dst.Elem α₀)),
                        mapOptWithDens (evalInTower eng.K₀ B_dst vars') l = some (ys, ds) →
                        (∀ c ∈ l, M'.valid c) → (∀ c ∈ l, elemHeightTower eng.elemHeight c ≤ bound) →
                        (∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                        ∀ c ∈ l, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c := by
                      intro l
                      induction l with
                      | nil => intro _ _ _ _ _ _ _ h; simp at h
                      | cons c cs ihL =>
                          intro ys ds hm hlv hlh hlds x hx
                          simp only [mapOptWithDens] at hm
                          cases h1 : evalInTower eng.K₀ B_dst vars' c with
                          | none => rw [h1] at hm; cases hm
                          | some p1 =>
                              cases h2 : mapOptWithDens (evalInTower eng.K₀ B_dst vars') cs with
                              | none => rw [h1, h2] at hm; cases hm
                              | some p2 =>
                                  rw [h1, h2] at hm
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hm
                                  obtain ⟨rfl, rfl⟩ := hm
                                  rcases List.mem_cons.mp hx with rfl | hx'
                                  · exact ih hlen' hvars' x p1.1 p1.2 (hlv x (List.mem_cons_self ..))
                                      (hlh x (List.mem_cons_self ..)) h1
                                      (fun d hd => hlds d (List.mem_append_left _ hd))
                                  · exact ihL p2.1 p2.2 h2
                                      (fun z hz => hlv z (List.mem_cons_of_mem _ hz))
                                      (fun z hz => hlh z (List.mem_cons_of_mem _ hz))
                                      (fun d hd => hlds d (List.mem_append_right _ hd)) x hx'
                    have hnum_def : ∀ c ∈ e.num, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c :=
                      hmap_def e.num pnum.1 pnum.2 hnum_ev he_v.1 hnum_h
                        (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append_left _ hd)))
                    have hden_def : ∀ c ∈ e.den, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c :=
                      hmap_def e.den pden.1 pden.2 hden_ev he_v.2.1 hden_h
                        (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append_right _ hd)))
                    refine ⟨hnum_def, hden_def, ?_⟩
                    intro F2 _ M2 hB2 R2 φ2 hsp2
                    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB2
                    cases hinst; cases hM
                    obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp' hsp2
                    cases hφ_eq
                    have hpden_ev : evalPolyInTower eng.K₀ B_dst vars' e.den = some (pden.1, pden.2) := by
                      have haux : ∀ (l : List (s'.Elem α₀)),
                          evalPolyInTower eng.K₀ B_dst vars' l =
                            mapOptWithDens (evalInTower eng.K₀ B_dst vars') l := fun l => by
                        induction l with
                        | nil => rfl
                        | cons c cs ihE =>
                            simp only [evalPolyInTower, mapOptWithDens, ihE]
                            cases evalInTower eng.K₀ B_dst vars' c with
                            | none => rfl
                            | some p =>
                                cases mapOptWithDens (evalInTower eng.K₀ B_dst vars') cs with
                                | none => rfl
                                | some q => rfl
                      rw [haux, hden_ev]
                    have hs := evalPolyInTower_sound hsp_dst M_exp hM_char0 hsp' hlen' hvars'
                      e.den he_v.2.1 pden.1 pden.2 hpden_ev
                    obtain ⟨hpden_R_dst, hden_R', hpden_map⟩ := hs.2.2.2
                      (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append_right _ hd)))
                      hden_def
                    refine ⟨hden_R', ?_⟩
                    obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
                    obtain ⟨_, hdv_R, hdv_eq⟩ := polyEval_spec_subring φ_dst hs.1 hpden_R_dst hv₀.1 hv₀_R
                    obtain ⟨hdv_R2, hdv_ne⟩ := hdens _ (List.mem_cons_self ..)
                    have hdv_ne' : φ_dst ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) pden.1 v₀), hdv_R⟩ ≠ 0 := hdv_ne
                    rw [hdv_eq, hpden_map, hv₀_eq] at hdv_ne'
                    have hmap2 : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ')
                        (M'.polyToF e.den) hden_R' =
                        (polyMapSubring φ' (M'.polyToF e.den) hden_R').map
                          (frobPowHom (engM.charP_K hK) M_exp) := by
                      unfold polyMapSubring; rw [Polynomial.map_map]
                    rw [hmap2, ← frobPowHom_apply (engM.charP_K hK) M_exp,
                      Polynomial.eval_map_apply] at hdv_ne'
                    exact fun h0 => hdv_ne' (by
                      change frobPowHom (engM.charP_K hK) M_exp
                        ((polyMapSubring φ' (M'.polyToF e.den) hden_R').eval (a' 0)) = 0
                      rw [h0, map_zero])
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      intro vars hlen hvars e y dens he_v hh hev hdens
      cases vars with
      | nil => simp at hlen
      | cons v₀ vars' =>
          have hlen' : vars'.length = k' := by simp at hlen; omega
          have hvars' : ∀ (i : Fin k'),
              M_dst.valid (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp
                    (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i; simpa [BaseTower.frobPows] using hvars i.succ
          let eL : Poly (s'.Elem α₀) := e
          change (match mapOptWithDens (evalInTower eng.K₀ B_dst vars') eL with
            | some (pe, ds) => some (polyEval (B_dst.field eng.K₀) pe v₀, ds)
            | none => none) = some (y, dens) at hev
          cases hm : mapOptWithDens (evalInTower eng.K₀ B_dst vars') eL with
          | none => rw [hm] at hev; cases hev
          | some pe =>
              rw [hm] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              have hh_c : ∀ c ∈ eL, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                le_trans ((foldl_max_le (elemHeightTower eng.elemHeight) eL 1).2 c hc) hh
              have hmap_def : ∀ (l : List (s'.Elem α₀)) (ys ds : List (s_dst.Elem α₀)),
                  mapOptWithDens (evalInTower eng.K₀ B_dst vars') l = some (ys, ds) →
                  (∀ c ∈ l, M'.valid c) → (∀ c ∈ l, elemHeightTower eng.elemHeight c ≤ bound) →
                  (∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                  ∀ c ∈ l, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c := by
                intro l
                induction l with
                | nil => intro _ _ _ _ _ _ _ h; simp at h
                | cons c cs ihL =>
                    intro ys ds hm' hlv hlh hlds x hx
                    simp only [mapOptWithDens] at hm'
                    cases h1 : evalInTower eng.K₀ B_dst vars' c with
                    | none => rw [h1] at hm'; cases hm'
                    | some p1 =>
                        cases h2 : mapOptWithDens (evalInTower eng.K₀ B_dst vars') cs with
                        | none => rw [h1, h2] at hm'; cases hm'
                        | some p2 =>
                            rw [h1, h2] at hm'
                            simp only [Option.some.injEq, Prod.mk.injEq] at hm'
                            obtain ⟨rfl, rfl⟩ := hm'
                            rcases List.mem_cons.mp hx with rfl | hx'
                            · exact ih hlen' hvars' x p1.1 p1.2 (hlv x (List.mem_cons_self ..))
                                (hlh x (List.mem_cons_self ..)) h1
                                (fun d hd => hlds d (List.mem_append_left _ hd))
                            · exact ihL p2.1 p2.2 h2
                                (fun z hz => hlv z (List.mem_cons_of_mem _ hz))
                                (fun z hz => hlh z (List.mem_cons_of_mem _ hz))
                                (fun d hd => hlds d (List.mem_append_right _ hd)) x hx'
              exact hmap_def eL pe.1 pe.2 hm he_v.1 hh_c hdens

/-- Invariant: whenever all `st.nonzeros` are defined and nonzero at `a`, all coefficients of
`st.coverPoly` and `st.galElems` are automatically `ElemDefinedAt`. Holds for every stratum
constructed by the algorithm (`trivialTowerStratum`, `specializeStratum`, `combineSameTower`,
`elimExTowerStratum`). -/
def CoverDefinedOfNZ {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} (st : TowerStratum α₀ n) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (bound : ℕ) (hK : engM.validFinField K bound)
    (_hb : towerStratumHeight eng.elemHeight st ≤ bound) (a : Fin n → K)
    {F : Type} [Field F] {M : CompFieldModel (st.tower.field eng.K₀) F}
    {hB : TowerWF M₀ st.tower F M} {R : Subring F} {φ : R →+* K},
    TowerSpec engM hK hB a R φ →
    (∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) →
    (∀ c ∈ st.coverPoly, ElemDefinedAt engM hK st.tower a c) ∧
    (∀ g ∈ st.galElems, ∀ c ∈ g, ElemDefinedAt engM hK st.tower a c)

lemma zero_one_elemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    ElemDefinedAt engM hK B a (B.field eng.K₀).zero ∧
    ElemDefinedAt engM hK B a (B.field eng.K₀).one := by
  induction hsp with
  | base _ =>
      refine ⟨⟨M₀.valid_zero, ?_⟩, ⟨M₀.valid_one, ?_⟩⟩
      · change M₀.toF eng.K₀.zero ∈ engM.baseSubring bound
        rw [M₀.toF_zero]; exact (engM.baseSubring bound).zero_mem
      · change M₀.toF eng.K₀.one ∈ engM.baseSubring bound
        rw [M₀.toF_one]; exact (engM.baseSubring bound).one_mem
  | @free k' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      obtain ⟨_, h1_def⟩ := ih
      have hden_nz : ∀ (F2 : Type) [Field F2] (M2 : CompFieldModel (B'.field eng.K₀) F2)
          (hB2 : TowerWF M₀ B' F2 M2) (R2 : Subring F2) (φ2 : R2 →+* K),
          TowerSpec engM hK hB2 (a' ∘ Fin.succ) R2 φ2 →
          ∃ hden_R : ∀ j, (M2.polyToF [(B'.field eng.K₀).one]).coeff j ∈ R2,
            (polyMapSubring φ2 (M2.polyToF [(B'.field eng.K₀).one]) hden_R).eval (a' 0) ≠ 0 := by
        intro F2 _ M2 hB2 R2 φ2 _
        have hp1 : M2.polyToF [(B'.field eng.K₀).one] = 1 := by
          simp [CompFieldModel.polyToF, M2.toF_one]
        have h1_R : ∀ j, (M2.polyToF [(B'.field eng.K₀).one]).coeff j ∈ R2 := fun j => by
          rw [hp1, Polynomial.coeff_one]; split_ifs; exact R2.one_mem; exact R2.zero_mem
        refine ⟨h1_R, ?_⟩
        rw [show polyMapSubring φ2 (M2.polyToF [(B'.field eng.K₀).one]) h1_R = 1 from by
          ext j; rw [polyMapSubring_coeff]
          by_cases hj : j = 0
          · have hs : (⟨(M2.polyToF [(B'.field eng.K₀).one]).coeff j, h1_R j⟩ : R2) = 1 :=
              Subtype.ext (by dsimp only; rw [hp1, Polynomial.coeff_one, if_pos hj]; rfl)
            rw [hs, map_one, Polynomial.coeff_one, if_pos hj]
          · have hs : (⟨(M2.polyToF [(B'.field eng.K₀).one]).coeff j, h1_R j⟩ : R2) = 0 :=
              Subtype.ext (by dsimp only; rw [hp1, Polynomial.coeff_one, if_neg hj]; rfl)
            rw [hs, map_zero, Polynomial.coeff_one, if_neg hj]]
        simp
      refine ⟨⟨fun _ h => by simp [BaseTower.field, ratFuncField, rfZero] at h,
               fun c hc => by simp [BaseTower.field, ratFuncField, rfZero, polyOne] at hc; subst hc; exact h1_def,
               hden_nz⟩,
              ⟨fun c hc => by simp [BaseTower.field, ratFuncField, rfOne, polyOne] at hc; subst hc; exact h1_def,
               fun c hc => by simp [BaseTower.field, ratFuncField, rfOne, polyOne] at hc; subst hc; exact h1_def,
               hden_nz⟩⟩
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      obtain ⟨_, h1_def⟩ := ih
      refine ⟨fun _ h => by simp [BaseTower.field, extField] at h,
              fun c hc => by simp [BaseTower.field, extField, polyOne] at hc; subst hc; exact h1_def⟩

lemma trivialTowerStratum_coverDefinedOfNZ {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s : TowerShape n} (B : BaseTower α₀ s) (nz : List (s.Elem α₀)) (b : Bool) :
    CoverDefinedOfNZ engM (trivialTowerStratum eng.K₀ B nz b) := by
  intro K _ _ bound hK _ a F _ M hB R φ hsp _
  obtain ⟨h0, h1⟩ := zero_one_elemDefinedAt hsp
  refine ⟨fun c hc => ?_, fun g hg c hc => ?_⟩
  · change c ∈ [(B.field eng.K₀).zero, (B.field eng.K₀).one] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h0
    · rw [List.mem_singleton.mp hc']; exact h1
  · change g ∈ ([[]] : List (Poly (s.Elem α₀))) at hg
    rw [List.mem_singleton.mp hg] at hc
    cases hc

lemma coverDefinedOfNZ_of_denoms {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {st : TowerStratum α₀ n} {F : Type} [Field F]
    {M : CompFieldModel (st.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ st F M)
    (hcov_d : ∀ c ∈ st.coverPoly, ∀ d ∈ elemDenoms eng.K₀ st.tower c, d ∈ st.nonzeros)
    (hgal_d : ∀ g ∈ st.galElems, ∀ c ∈ g, ∀ d ∈ elemDenoms eng.K₀ st.tower c, d ∈ st.nonzeros) :
    CoverDefinedOfNZ engM st := by
  intro K _ _ bound hK hb a F' _ M' hB' R' φ' hsp' hnz'
  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB'
  cases hinst; cases hM
  have hcov_h : polyHeightTower eng.elemHeight st.coverPoly ≤ bound := by
    dsimp only [towerStratumHeight] at hb
    exact le_trans (le_max_right _ _) (le_trans (foldl_max_le _ st.galElems _).1 hb)
  have hgal_h : ∀ g ∈ st.galElems, polyHeightTower eng.elemHeight g ≤ bound := by
    intro g hg; dsimp only [towerStratumHeight] at hb
    exact le_trans ((foldl_max_le _ st.galElems _).2 g hg) hb
  refine ⟨fun c hc => ?_, fun g hg c hc => ?_⟩
  · apply elemDefinedAt_of_elemDenoms hsp' c (hwf.cover_valid c hc)
      (le_trans ((foldl_max_le _ st.coverPoly 1).2 c hc) hcov_h)
    intro d hd
    exact (hnz' d (hcov_d c hc d hd)).2
  · haveI : Fact (Irreducible (M.polyToF st.coverPoly)) := ⟨hwf.cover_irred⟩
    apply elemDefinedAt_of_elemDenoms hsp' c ((hwf.gal_valid g hg).1 c hc)
      (le_trans ((foldl_max_le _ g 1).2 c hc) (hgal_h g hg))
    intro d hd
    exact (hnz' d (hgal_d g hg c hc d hd)).2

lemma isTrivialTowerCover_holds_iff {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {st : TowerStratum α₀ n} {F : Type} [Field F]
    {M : CompFieldModel (st.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ st F M) (hcov_def : CoverDefinedOfNZ engM st)
    (hb : towerStratumHeight eng.elemHeight st ≤ bound)
    (htriv : isTrivialTowerCover st = true)
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hwf.towerWF a R φ)
    (hnz : ∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
      ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) :
    st.PointOn engM hK a ∧ (st.Holds engM hK a ↔ st.con.headD false = true) := by
  obtain ⟨hcov_p, hgal_p⟩ := hcov_def K bound hK hb a hsp hnz
  have hcov_R := poly_mem_subring_of_defined hsp hcov_p
  have hdeg1 : (M.polyToF st.coverPoly).natDegree = 1 := by
    have h1 := hwf.cover_irred.natDegree_pos
    have h2 : st.galElems.length ≤ 1 := by simpa [isTrivialTowerCover] using htriv
    rw [hwf.gal_length] at h2; omega
  obtain ⟨hmonK, hdegK⟩ := polyMapSubring_monic φ hcov_R hwf.cover_monic
  rw [hdeg1] at hdegK
  have hsepK : (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).Separable := by
    have hderiv : Polynomial.derivative (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R) = 1 := by
      have hlin := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hdegK))
      have hc1 : (polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).coeff 1 = 1 := by
        rw [← hdegK]; exact hmonK.coeff_natDegree
      rw [hlin, hc1, map_one, one_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero]
    rw [Polynomial.Separable, hderiv]; exact isCoprime_one_right
  refine ⟨⟨F, inferInstance, M, hwf.towerWF, R, φ, hsp, hnz, hcov_p, hgal_p, hcov_R, hsepK⟩, ?_⟩
  have hdeg_Ω : ((polyMapSubring φ (M.polyToF st.coverPoly) hcov_R).map
      (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
    intro h0
    have h0_nat := Polynomial.natDegree_eq_of_degree_eq_some h0
    rw [hdegK] at h0_nat; exact one_ne_zero h0_nat
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg_Ω
  obtain ⟨idx, _, _, _, hiff⟩ :=
    TowerStratum.holds_iff_at_root hwf hsp hnz hcov_p hgal_p hcov_R hsepK α hα
  have hidx0 : idx.val = 0 := by
    have hlt := idx.isLt; have hlen := hwf.gal_length; omega
  rw [hiff, hidx0]
  cases hc : st.con with
  | nil => simp
  | cons b bs => simp

/-- Dichotomy for a list `L` of valid elements of height `≤ bound`:
either all elements of `L` (and all their structural denominators) are `ElemDefinedAt` (with
denominators mapping to nonzero), OR some nonzero denominator `d ∈ bad` is `ElemDefinedAt` and
maps to `0` at `a`. -/
lemma list_defined_or_exists_bad_denom {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ)
    (L : List (s.Elem α₀)) (hL_v : ∀ e ∈ L, M.valid e)
    (hL_h : ∀ e ∈ L, elemHeightTower eng.elemHeight e ≤ bound) :
    ((∀ e ∈ L, ElemDefinedAt engM hK B a e) ∧
     (∀ d ∈ L.flatMap (elemDenoms eng.K₀ B),
       ElemDefinedAt engM hK B a d ∧ ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0)) ∨
    (∃ d ∈ (L.flatMap (elemDenoms eng.K₀ B)).filter (fun b => !(B.field eng.K₀).isZero b),
      M.valid d ∧ M.toF d ≠ 0 ∧ ElemDefinedAt engM hK B a d ∧
      ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ = 0) := by
  by_cases hall : ∀ e ∈ L, ElemDefinedAt engM hK B a e
  · left
    refine ⟨hall, fun d hd => ?_⟩
    obtain ⟨e, he, hd_in⟩ := List.mem_flatMap.mp hd
    exact elemDenoms_of_elemDefinedAt hsp e (hL_v e he) (hall e he) d hd_in
  · right
    push_neg at hall
    obtain ⟨e, he, hnotdef⟩ := hall
    rcases elemDefinedAt_or_exists_denom_zero hsp e (hL_v e he) (hL_h e he) with hdef | ⟨d, hd_in, hd_def, hd_R, hd_0⟩
    · exact absurd hdef hnotdef
    · obtain ⟨hd_v, hd_ne⟩ := elemDenoms_valid hB e (hL_v e he) d hd_in
      have hd_nz_b : (!(B.field eng.K₀).isZero d) = true := by
        simp [Bool.eq_false_iff.mpr ((M.isZero_iff hd_v).not.mpr hd_ne)]
      exact ⟨d, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, hd_in⟩, hd_nz_b⟩,
        hd_v, hd_ne, hd_def, hd_R, hd_0⟩

/-! ## Section 2: `specializeStratumFuel_spec`, `specializeStratum_spec`, `restrictStratumZero_spec`, `towerOfAtomEq_models` -/

private lemma concatWithH_height_le {α : Type} (xs : List (ℕ × List α)) :
    ∀ x ∈ xs, x.1 ≤ (concatWithH xs).1 := by
  simpa [concatWithH] using (foldl_max_le (Prod.fst : ℕ × List α → ℕ) xs 1).2

lemma evalAncestorsNZ_defined_some {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst) :
    ∀ (ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀))),
      AncestorsWF M₀ ancestors →
      (∀ anc ∈ ancestors,
        ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
          (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
          TowerSpec engM hK hB_a a R_a φ_a ∧
          ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
            ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
      ∃ ancD ancDens, evalAncestorsNZ eng B_dst ancestors = some (ancD, ancDens) ∧
        (∀ y ∈ ancD, ∃ hy : M_dst.toF y ∈ R_dst, φ_dst ⟨M_dst.toF y, hy⟩ ≠ 0) ∧
        (∀ d ∈ ancDens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) := by
  intro ancestors
  induction ancestors with
  | nil =>
      intro _ _
      exact ⟨[], [], rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons hd tl ih =>
      intro hwf hpt
      obtain ⟨F_hd, _, M_hd, hB_hd, hnz_hd⟩ := hwf hd (List.mem_cons_self ..)
      obtain ⟨F_a, _, M_a, hB_a, R_a, φ_a, hsp_a, hpt_a⟩ := hpt hd (List.mem_cons_self ..)
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_hd hB_a
      cases hinst; cases hM
      let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
      have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec hd.2.1 hsp_dst
      obtain ⟨nD, d1, h1, hd1⟩ := evalListInTower_defined_some hsp_dst M_exp hM0 hsp_a
        hlen_v hvars_sp hd.2.2 hnz_hd (fun u hu => (hpt_a u hu).1)
      have hls_s := evalListInTower_sound hsp_dst M_exp hM0 hsp_a hlen_v hvars_sp
        hd.2.2 hnz_hd nD d1 h1
      obtain ⟨hlen_nD, hnD_eq⟩ := hls_s.2.2
      obtain ⟨rD, d2, h2, hrD, hd2⟩ := ih
        (fun a ha => hwf a (List.mem_cons_of_mem _ ha))
        (fun a ha => hpt a (List.mem_cons_of_mem _ ha))
      refine ⟨nD ++ rD, d1 ++ d2, ?_, ?_, ?_⟩
      · simp only [evalAncestorsNZ, h1, h2]
      · intro y hy
        rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy1
          have hidx' : idx < hd.2.2.length := hlen_nD ▸ hidx
          obtain ⟨hy_R, hx_R, heq⟩ := hnD_eq hd1 (fun u hu => (hpt_a u hu).1) idx hidx'
          refine ⟨hy_R, fun h0 => ?_⟩
          rw [h0] at heq
          have hx0 : φ_a ⟨M_hd.toF hd.2.2[idx], hx_R⟩ = 0 :=
            (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm
          exact (hpt_a _ (List.getElem_mem hidx')).2.choose_spec hx0
        · exact hrD y hy2
      · intro d hd_m
        rcases List.mem_append.mp hd_m with h | h
        · exact hd1 d h
        · exact hd2 d h

lemma evalAncestorsNZ_sound_pt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst) :
    ∀ (ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)))
      {ancD ancDens : List (s_dst.Elem α₀)},
      AncestorsWF M₀ ancestors →
      (∀ anc ∈ ancestors, listHeightTower eng.elemHeight anc.2.2 ≤ bound) →
      evalAncestorsNZ eng B_dst ancestors = some (ancD, ancDens) →
      (∀ y ∈ ancD, ∃ hy : M_dst.toF y ∈ R_dst, φ_dst ⟨M_dst.toF y, hy⟩ ≠ 0) →
      (∀ d ∈ ancDens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∀ anc ∈ ancestors,
        ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
          {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
          TowerSpec engM hK hB_a a R_a φ_a →
          ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
            ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
  intro ancestors
  induction ancestors with
  | nil => intro _ _ _ _ _ _ _ _ h; simp at h
  | cons hd tl ih =>
      intro ancD ancDens hwf hh hev hancD hdens anc hanc
      obtain ⟨F_hd, _, M_hd, hB_hd, hnz_hd⟩ := hwf hd (List.mem_cons_self ..)
      simp only [evalAncestorsNZ] at hev
      cases h1 : evalListInTower eng.K₀ B_dst (hd.2.1.varsForSrc eng.K₀ eng.charP B_dst) hd.2.2 with
      | none => rw [h1] at hev; cases hev
      | some p1 =>
          rcases p1 with ⟨nD, d1⟩
          rw [h1] at hev
          cases h2 : evalAncestorsNZ eng B_dst tl with
          | none => rw [h2] at hev; cases hev
          | some p2 =>
              rcases p2 with ⟨rD, d2⟩
              rw [h2] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              rcases List.mem_cons.mp hanc with rfl | htl
              · intro F_a _ M_a hB_a R_a φ_a hsp_a u hu
                obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_hd hB_a
                cases hinst; cases hM
                let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec anc.2.1 hsp_dst
                have hu_h : ∀ x ∈ anc.2.2, elemHeightTower eng.elemHeight x ≤ bound := fun x hx =>
                  le_trans ((foldl_max_le _ anc.2.2 1).2 x hx) (hh anc (List.mem_cons_self ..))
                have hdef_all : ∀ x ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a x := by
                  have haux : ∀ (l : List (anc.1.Elem α₀)) (ys ds : List (s_dst.Elem α₀)),
                      evalListInTower eng.K₀ B_dst (anc.2.1.varsForSrc eng.K₀ eng.charP B_dst) l =
                        some (ys, ds) →
                      (∀ x ∈ l, M_hd.valid x) → (∀ x ∈ l, elemHeightTower eng.elemHeight x ≤ bound) →
                      (∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                      ∀ x ∈ l, ElemDefinedAt engM hK anc.2.1 a x := by
                    intro l
                    induction l with
                    | nil => intro _ _ _ _ _ _ _ h; simp at h
                    | cons x xs ihL =>
                        intro ys ds hm hlv hlh hlds z hz
                        simp only [evalListInTower] at hm
                        cases he1 : evalInTower eng.K₀ B_dst (anc.2.1.varsForSrc eng.K₀ eng.charP B_dst) x with
                        | none => rw [he1] at hm; cases hm
                        | some q1 =>
                            cases he2 : evalListInTower eng.K₀ B_dst (anc.2.1.varsForSrc eng.K₀ eng.charP B_dst) xs with
                            | none => rw [he1, he2] at hm; cases hm
                            | some q2 =>
                                rw [he1, he2] at hm
                                simp only [Option.some.injEq, Prod.mk.injEq] at hm
                                obtain ⟨rfl, rfl⟩ := hm
                                rcases List.mem_cons.mp hz with rfl | hz'
                                · exact evalInTower_dens_imp_defined hsp_dst M_exp hM0 hsp_a hlen_v hvars_sp
                                    z q1.1 q1.2 (hlv z (List.mem_cons_self ..)) (hlh z (List.mem_cons_self ..)) he1
                                    (fun d hd' => hlds d (List.mem_append_left _ hd'))
                                · exact ihL q2.1 q2.2 he2
                                    (fun w hw => hlv w (List.mem_cons_of_mem _ hw))
                                    (fun w hw => hlh w (List.mem_cons_of_mem _ hw))
                                    (fun d hd' => hlds d (List.mem_append_right _ hd')) z hz'
                  exact haux anc.2.2 nD d1 h1 hnz_hd hu_h (fun d hd' => hdens d (List.mem_append_left _ hd'))
                refine ⟨hdef_all u hu, ?_⟩
                have hls_s := evalListInTower_sound hsp_dst M_exp hM0 hsp_a hlen_v hvars_sp
                  anc.2.2 hnz_hd nD d1 h1
                obtain ⟨hlen_nD, hnD_eq⟩ := hls_s.2.2
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                obtain ⟨hy_R, hx_R, heq⟩ := hnD_eq (fun d hd' => hdens d (List.mem_append_left _ hd'))
                  hdef_all idx hidx
                obtain ⟨_, hy_ne⟩ := hancD _ (List.mem_append_left _ (List.getElem_mem (hlen_nD ▸ hidx)))
                refine ⟨hx_R, fun h0 => hy_ne ?_⟩
                have hφ0 : φ_dst ⟨M_dst.toF (nD[idx]'(hlen_nD ▸ hidx)), hy_R⟩ = 0 := by
                  rw [heq, h0]
                  exact (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp 0).mpr rfl
                exact hφ0
              · intro F_a _ M_a hB_a R_a φ_a hsp_a u hu
                exact ih (fun a' ha' => hwf a' (List.mem_cons_of_mem _ ha'))
                  (fun a' ha' => hh a' (List.mem_cons_of_mem _ ha')) h2
                  (fun y hy => hancD y (List.mem_append_right _ hy))
                  (fun d hd' => hdens d (List.mem_append_right _ hd'))
                  anc htl hsp_a u hu

/-- Helper: a monic polynomial over a field `F` that splits into `Nodup` linear factors over
`AdjoinRoot m` is separable. -/
lemma separable_of_splits_nodup {F : Type*} [Field F] {m : Polynomial F}
    (hm_mon : m.Monic) (hm_irred : Irreducible m)
    {rs : List (AdjoinRoot m)} (hnd : rs.Nodup)
    (hsplits : m.map (AdjoinRoot.of m) =
      (rs.map fun r => (Polynomial.X : Polynomial (AdjoinRoot m)) - Polynomial.C r).prod) :
    m.Separable := by
  haveI : Fact (Irreducible m) := ⟨hm_irred⟩
  rw [← Polynomial.separable_map (AdjoinRoot.of m), hsplits]
  clear hsplits hm_mon hm_irred
  induction rs with
  | nil => simp [Polynomial.separable_one]
  | cons r rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons]
      have hsep1 : ((Polynomial.X : Polynomial (AdjoinRoot m)) - Polynomial.C r).Separable :=
        Polynomial.separable_X_sub_C
      have hsep2 : (rest.map fun x => (Polynomial.X : Polynomial (AdjoinRoot m)) - Polynomial.C x).prod.Separable :=
        ih hnd.2
      refine hsep1.mul hsep2 ?_
      rw [(Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd,
        Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_list_prod]
      intro h0
      obtain ⟨p, hp, hp0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
      exact hnd.1 (hp0 ▸ hx)

set_option maxHeartbeats 2400000 in
/-- `specializeStratumFuel` preserves `TowerStratumWF`, `CoverDefinedOfNZ`, height,
pointwise soundness, and covering on any sub-tower `(B_dst, ancestors)` of `st.tower`. -/
lemma specializeStratumFuel_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} (st : TowerStratum α₀ n) {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src) (hcov_def : CoverDefinedOfNZ engM st) :
    ∀ (dimFuel : ℕ) {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
      {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
      (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
      (ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)))
      (hanc_wf : AncestorsWF M₀ ancestors)
      (hdim : s_dst.dim < dimFuel)
      (bound0 : ℕ)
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
      (hsubPt : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        bound0 ≤ bound →
        ∀ {a : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K},
        TowerSpec engM hK hB_dst a R_dst φ_dst →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
            TowerSpec engM hK hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R_src : Subring F_src) (φ_src : R_src →+* K),
          TowerSpec engM hK hwf.towerWF a R_src φ_src),
      let res := specializeStratumFuel eng dimFuel B_dst ancestors st
      (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
        towerStratumHeight eng.elemHeight st' ≤ res.1 ∧ st'.shape.dim ≤ s_dst.dim) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max bound0 res.1 ≤ bound →
        ∀ (a : Fin n → K),
          (∀ st' ∈ res.2, st'.PointOn engM hK a →
            st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
            (∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* K),
              TowerSpec engM hK hB_dst a R_dst φ_dst) ∧
            (∀ anc ∈ ancestors,
              ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                TowerSpec engM hK hB_a a R_a φ_a →
                ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                  ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0)) ∧
          ((∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* K),
              TowerSpec engM hK hB_dst a R_dst φ_dst ∧
              TowerDefinedAt engM hK B_dst a) →
            (∀ anc ∈ ancestors,
              ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                TowerSpec engM hK hB_a a R_a φ_a ∧
                ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                  ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
            st.PointOn engM hK a →
            ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ _ _ _ _ _ hdim; omega
  | succ df ih =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf hdim bound0 hsubGen hsubPt
      dsimp only [specializeStratumFuel]
      let K_dst := B_dst.field eng.K₀
      let hAnc := ancestors.foldl (fun acc anc => max acc (listHeightTower eng.elemHeight anc.2.2)) 1
      let hBase := max (max (towerHeight eng.elemHeight B_dst) hAnc) (towerStratumHeight eng.elemHeight st)
      let vars := st.tower.varsForSrc eng.K₀ eng.charP B_dst
      have hvars_v : ∀ v ∈ vars, M_dst.valid v := varsForSrc_valid eng.charP st.tower hB_dst
      have hanc_h_base : ∀ anc ∈ ancestors, listHeightTower eng.elemHeight anc.2.2 ≤ hBase :=
        fun anc hanc => le_trans
          ((foldl_max_le (fun a => listHeightTower eng.elemHeight a.2.2) ancestors 1).2 anc hanc)
          (le_trans (le_max_right _ _) (le_max_left _ _))
      have hst_h_base : towerStratumHeight eng.elemHeight st ≤ hBase := le_max_right _ _
      -- Helper for recursive bad-locus branches (shared by trivial and nontrivial cases!):
      have hbad_rec : ∀ (b : s_dst.Elem α₀), M_dst.valid b → M_dst.toF b ≠ 0 →
          let recPair := restrictBaseTowerZero eng B_dst b
          let subPair := concatWithH <| recPair.2.map fun ⟨s'', B'', nz''⟩ =>
            specializeStratumFuel eng df B'' (⟨s'', B'', nz''⟩ :: ancestors) st
          let totalH := max recPair.1 subPair.1
          (∀ st' ∈ subPair.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
            towerStratumHeight eng.elemHeight st' ≤ totalH ∧ st'.shape.dim < s_dst.dim) ∧
          (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
            max bound0 totalH ≤ bound →
            ∀ (a : Fin n → K),
              (∀ st' ∈ subPair.2, st'.PointOn engM hK a →
                st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
                (∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* K),
                  TowerSpec engM hK hB_dst a R_dst φ_dst) ∧
                (∀ anc ∈ ancestors,
                  ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                    {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                    TowerSpec engM hK hB_a a R_a φ_a →
                    ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                      ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0)) ∧
              ((∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* K),
                  TowerSpec engM hK hB_dst a R_dst φ_dst ∧
                  TowerDefinedAt engM hK B_dst a ∧
                  ElemDefinedAt engM hK B_dst a b ∧
                  ∃ hb_R : M_dst.toF b ∈ R_dst, φ_dst ⟨M_dst.toF b, hb_R⟩ = 0) →
                (∀ anc ∈ ancestors,
                  ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                    (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                    TowerSpec engM hK hB_a a R_a φ_a ∧
                    ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                      ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                st.PointOn engM hK a →
                ∃ st' ∈ subPair.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
        intro b hb_v hb_ne recPair subPair totalH
        have hrec_sp := restrictBaseTowerZero_spec engM n B_dst hB_dst b hb_v
        have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n B_dst hB_dst b hb_v
        have hbr_ih : ∀ (rec_br : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)),
            rec_br ∈ recPair.2 →
            let subRes := specializeStratumFuel eng df rec_br.2.1 (rec_br :: ancestors) st
            (∀ st' ∈ subRes.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
              towerStratumHeight eng.elemHeight st' ≤ subRes.1 ∧ st'.shape.dim < s_dst.dim) ∧
            (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
              max (max bound0 recPair.1) subRes.1 ≤ bound →
              ∀ (a : Fin n → K),
                (∀ st' ∈ subRes.2, st'.PointOn engM hK a →
                  st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
                  (∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* K),
                    TowerSpec engM hK hB_dst a R_dst φ_dst) ∧
                  (∀ anc ∈ ancestors,
                    ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                      {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                      TowerSpec engM hK hB_a a R_a φ_a →
                      ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                        ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0)) ∧
                (∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (rec_br.2.1.field eng.K₀) F''}
                  (hB'' : TowerWF M₀ rec_br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                  TowerSpec engM hK hB'' a R'' φ'' →
                  TowerDefinedAt engM hK rec_br.2.1 a →
                  (∀ u ∈ rec_br.2.2, ElemDefinedAt engM hK rec_br.2.1 a u ∧
                    ∃ hu : M''.toF u ∈ R'', φ'' ⟨M''.toF u, hu⟩ ≠ 0) →
                  (∀ anc ∈ ancestors,
                    ∃ (F_a : Type) (_ : Field F_a) (M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a)
                      (hB_a : TowerWF M₀ anc.2.1 F_a M_a) (R_a : Subring F_a) (φ_a : R_a →+* K),
                      TowerSpec engM hK hB_a a R_a φ_a ∧
                      ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                        ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
                  st.PointOn engM hK a →
                  ∃ st' ∈ subRes.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
          intro rec_br hrec_mem
          obtain ⟨_, hdim_lt, F'', instF'', M'', hB'', hnz''_wf⟩ := hrec_sp.1 rec_br hrec_mem
          have hdim'' : rec_br.1.dim < df := by have := hdim_lt hb_ne; omega
          have hanc_wf' : AncestorsWF M₀ (rec_br :: ancestors) := fun a ha =>
            (List.mem_cons.mp ha).elim
              (fun h => h ▸ ⟨F'', instF'', M'', hB'', fun u hu => (hnz''_wf u hu).1⟩) (hanc_wf a)
          have hsubGen' : ∀ {Ω : Type} [Field Ω]
              (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
              {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R'' : Subring F''} {φ'' : R'' →+* Ω},
              TowerGenSpec eng.charP ι₀ hB'' a R'' φ'' →
              (∀ anc ∈ rec_br :: ancestors,
                ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                  {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
                  TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
                  ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
              ∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
                TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src := by
            intro Ω _ hchar ι₀ a R'' φ'' hsp'' hanc_nz''
            obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ := hrec_gen rec_br hrec_mem hB'' hchar hsp''
              (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'')
            exact hsubGen hchar hsp_dst (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc))
          have hsubPt' : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
              max bound0 recPair.1 ≤ bound →
              ∀ {a : Fin n → K} {R'' : Subring F''} {φ'' : R'' →+* K},
              TowerSpec engM hK hB'' a R'' φ'' →
              (∀ anc ∈ rec_br :: ancestors,
                ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                  {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
                  TowerSpec engM hK hB_a a R_a φ_a →
                  ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
                    ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
              ∃ (R_src : Subring F_src) (φ_src : R_src →+* K),
                TowerSpec engM hK hwf.towerWF a R_src φ_src := by
            intro K _ _ bound hK hb a R'' φ'' hsp'' hanc_nz''
            obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ := (hrec_sp.2 K bound hK (le_trans (le_max_right _ _) hb) a).1
              rec_br hrec_mem hsp''
              (fun u hu => (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'' u hu).2)
            exact hsubPt hK (le_trans (le_max_left _ _) hb) hsp_dst
              (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc))
          have hih := ih rec_br.2.1 hB'' (rec_br :: ancestors) hanc_wf' hdim''
            (max bound0 recPair.1) hsubGen' hsubPt'
          refine ⟨fun st' hst' => by
              obtain ⟨h1, h2, h3, h4⟩ := hih.1 st' hst'
              exact ⟨h1, h2, h3, Nat.lt_of_le_of_lt h4 (hdim_lt hb_ne)⟩,
            fun K _ _ bound hK hb a => ⟨fun st' hst' hpt' => by
              obtain ⟨h1, h2, ⟨R'', φ'', hsp''⟩, hanc_all⟩ := (hih.2 K hK hb a).1 st' hst' hpt'
              have hrec_le : recPair.1 ≤ bound := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
              obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ := (hrec_sp.2 K bound hK hrec_le a).1 rec_br hrec_mem hsp''
                (fun u hu => (hanc_all rec_br (List.mem_cons_self ..) hsp'' u hu).2)
              exact ⟨h1, h2, ⟨R_dst, φ_dst, hsp_dst⟩, fun anc hanc => hanc_all anc (List.mem_cons_of_mem _ hanc)⟩, ?_⟩⟩
          intro F2 _ M2 hB2 R2 φ2 hsp2 hdef2 hnz2 hanc_pt hst_pt
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB'' hB2
          cases hinst; cases hM
          refine (hih.2 K hK hb a).2 ⟨R2, φ2, hsp2, hdef2⟩ ?_ hst_pt
          intro anc hanc
          rcases List.mem_cons.mp hanc with rfl | htl
          · exact ⟨F'', instF'', M'', hB'', R2, φ2, hsp2, hnz2⟩
          · exact hanc_pt anc htl
        constructor
        · intro st' hst'
          rw [concatWithH_mem] at hst'
          obtain ⟨p, hp_mem, hst'_in⟩ := hst'
          obtain ⟨rec_br, hrec_mem, rfl⟩ := List.mem_map.mp hp_mem
          obtain ⟨hwf', hcov', hh', hdim'⟩ := (hbr_ih rec_br hrec_mem).1 st' hst'_in
          exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _)), hdim'⟩
        · intro K _ _ bound hK hb a
          constructor
          · intro st' hst' hpt'
            rw [concatWithH_mem] at hst'
            obtain ⟨p, hp_mem, hst'_in⟩ := hst'
            obtain ⟨rec_br, hrec_mem, rfl⟩ := List.mem_map.mp hp_mem
            have hle := concatWithH_height_le _ _ hp_mem
            have hb' : max (max bound0 recPair.1) (specializeStratumFuel eng df rec_br.2.1 (rec_br :: ancestors) st).1 ≤ bound :=
              max_le (max_le (le_trans (le_max_left _ _) hb)
                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)))
                (le_trans hle (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
            exact ((hbr_ih rec_br hrec_mem).2 K hK hb' a).1 st' hst'_in hpt'
          · intro ⟨R_dst, φ_dst, hsp_dst, hdef_dst, hb_def, hb_R, hb_0⟩ hanc_pt hst_pt
            have hrec_le : recPair.1 ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
            obtain ⟨rec_br, hrec_mem, F'', instF'', M'', hB'', R'', φ'', hsp'', hdef'', hnz''_pt⟩ :=
              (hrec_sp.2 K bound hK hrec_le a).2 hsp_dst hdef_dst hb_def ⟨hb_R, hb_0⟩
            have hp_mem : specializeStratumFuel eng df rec_br.2.1 (rec_br :: ancestors) st ∈
                recPair.2.map (fun x => specializeStratumFuel eng df x.2.1 (x :: ancestors) st) :=
              List.mem_map.mpr ⟨rec_br, hrec_mem, rfl⟩
            have hle := concatWithH_height_le _ _ hp_mem
            have hb' : max (max bound0 recPair.1) (specializeStratumFuel eng df rec_br.2.1 (rec_br :: ancestors) st).1 ≤ bound :=
              max_le (max_le (le_trans (le_max_left _ _) hb) hrec_le)
                (le_trans hle (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
            obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
              ((hbr_ih rec_br hrec_mem).2 K hK hb' a).2 hB'' R'' φ'' hsp'' hdef'' hnz''_pt hanc_pt hst_pt
            exact ⟨st', concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩, hpt', hdef'⟩
      -- Now match on `evalAncestorsNZ` and `evalListInTower` for `st.nonzeros`:
      cases hanc_ev : evalAncestorsNZ eng B_dst ancestors with
      | none =>
          refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
          intro ⟨R_dst, φ_dst, hsp_dst, _⟩ hanc_pt _
          obtain ⟨ancD, ancDens, hsome, _⟩ := evalAncestorsNZ_defined_some hsp_dst ancestors hanc_wf hanc_pt
          rw [hsome] at hanc_ev; cases hanc_ev
      | some panc =>
          rcases panc with ⟨ancD, ancDens⟩
          cases hnz_ev : evalListInTower eng.K₀ B_dst vars st.nonzeros with
          | none =>
              refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
              intro ⟨R_dst, φ_dst, hsp_dst, _⟩ hanc_pt hst_pt
              obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz_pt, _⟩ := hst_pt
              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
              cases hinst; cases hM
              let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
              have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
              obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
              obtain ⟨ys, ds, hsome, _⟩ := evalListInTower_defined_some hsp_dst M_exp hM0 hsp2
                hlen_v hvars_sp st.nonzeros hwf.nonzeros_valid (fun u hu => (hnz_pt u hu).1)
              rw [hsome] at hnz_ev; cases hnz_ev
          | some pnz =>
              rcases pnz with ⟨nzD, den1⟩
              have hancD_wf := evalAncestorsNZ_valid_wf (eng := eng) hB_dst hanc_wf hanc_ev
              have hnzD_wf := evalListInTower_valid_wf hB_dst hwf.towerWF hvars_v hwf.nonzeros_valid hnz_ev
              by_cases hany_z : (ancD.any (B_dst.field eng.K₀).isZero || nzD.any (B_dst.field eng.K₀).isZero) = true
              · simp only [hany_z, ↓reduceIte]
                refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                intro ⟨R_dst, φ_dst, hsp_dst, _⟩ hanc_pt hst_pt
                exfalso
                rcases Bool.or_eq_true_iff.mp hany_z with h1 | h2
                · obtain ⟨y, hy_mem, hy_z⟩ := List.any_eq_true.mp h1
                  obtain ⟨ancD', ancDens', hsome, hancD'_nz, _⟩ :=
                    evalAncestorsNZ_defined_some hsp_dst ancestors hanc_wf hanc_pt
                  rw [hanc_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                  have hy0 : M_dst.toF y = 0 := (M_dst.isZero_iff (hancD_wf.1 y hy_mem)).mp hy_z
                  obtain ⟨hy_R, hy_ne⟩ := hancD'_nz y hy_mem
                  exact hy_ne (by rw [show (⟨M_dst.toF y, hy_R⟩ : R_dst) = 0 from Subtype.ext hy0, map_zero])
                · obtain ⟨y, hy_mem, hy_z⟩ := List.any_eq_true.mp h2
                  obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz_pt, _⟩ := hst_pt
                  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
                  cases hinst; cases hM
                  let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                  have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
                  obtain ⟨nzD', den1', hsome, hden1_nz⟩ := evalListInTower_defined_some hsp_dst M_exp hM0 hsp2
                    hlen_v hvars_sp st.nonzeros hwf.nonzeros_valid (fun u hu => (hnz_pt u hu).1)
                  rw [hnz_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                  have hls_s := evalListInTower_sound hsp_dst M_exp hM0 hsp2 hlen_v hvars_sp
                    st.nonzeros hwf.nonzeros_valid nzD den1 hnz_ev
                  obtain ⟨hlen_nz, hnz_eq⟩ := hls_s.2.2
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy_mem
                  have hidx' : idx < st.nonzeros.length := hlen_nz ▸ hidx
                  obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hden1_nz (fun u hu => (hnz_pt u hu).1) idx hidx'
                  have hy0 : M_dst.toF nzD[idx] = 0 := (M_dst.isZero_iff (hnzD_wf.1 _ (List.getElem_mem hidx))).mp hy_z
                  have hφy0 : φ_dst ⟨M_dst.toF (nzD[idx]'(hlen_nz ▸ hidx')), hy_R⟩ = 0 := by
                    rw [show (⟨M_dst.toF (nzD[idx]'(hlen_nz ▸ hidx')), hy_R⟩ : R_dst) = 0 from Subtype.ext hy0, map_zero]
                  rw [hφy0] at heq
                  have hφx0 : φ2 ⟨M_src.toF st.nonzeros[idx], hx_R⟩ = 0 :=
                    (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm
                  exact (hnz_pt _ (List.getElem_mem hidx')).2.choose_spec hφx0
              · simp only [hany_z, ↓reduceIte]
                have hancD_ne : ∀ u ∈ ancD, M_dst.toF u ≠ 0 := fun u hu h0 => by
                  have h1 : ancD.any K_dst.isZero = true :=
                    List.any_eq_true.mpr ⟨u, hu, (M_dst.isZero_iff (hancD_wf.1 u hu)).mpr h0⟩
                  exact hany_z (Bool.or_eq_true_iff.mpr (Or.inl h1))
                have hnzD_ne : ∀ u ∈ nzD, M_dst.toF u ≠ 0 := fun u hu h0 => by
                  have h1 : nzD.any K_dst.isZero = true :=
                    List.any_eq_true.mpr ⟨u, hu, (M_dst.isZero_iff (hnzD_wf.1 u hu)).mpr h0⟩
                  exact hany_z (Bool.or_eq_true_iff.mpr (Or.inr h1))
                -- Helper: from `hsp_dst` + `ancD, ancDens, nzD, den1` nonzero, deduce `hsp_src` and `st.nonzeros` defined & nonzero:
                have hsrc_of_core : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ}
                    (hK : engM.validFinField K bound) (hb0 : bound0 ≤ bound) (hbB : hBase ≤ bound)
                    {a : Fin n → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
                    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst),
                    (∀ u ∈ ancD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∀ u ∈ ancDens, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∀ u ∈ nzD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∀ u ∈ den1, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    ∃ (R_src : Subring F_src) (φ_src : R_src →+* K),
                      TowerSpec engM hK hwf.towerWF a R_src φ_src ∧
                      (∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
                        ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0) := by
                  intro K _ _ bound hK hb0 hbB a R_dst φ_dst hsp_dst hancD_p hancDens_p hnzD_p hden1_p
                  have hanc_s := evalAncestorsNZ_sound_pt hsp_dst ancestors hanc_wf
                    (fun anc hanc => le_trans (hanc_h_base anc hanc) hbB) hanc_ev hancD_p hancDens_p
                  obtain ⟨R_src, φ_src, hsp_src⟩ := hsubPt hK hb0 hsp_dst hanc_s
                  refine ⟨R_src, φ_src, hsp_src, ?_⟩
                  let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                  have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                  obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
                  have hnz_h : ∀ u ∈ st.nonzeros, elemHeightTower eng.elemHeight u ≤ bound := by
                    intro u hu
                    have h1 : towerStratumHeight eng.elemHeight st ≤ bound := le_trans hst_h_base hbB
                    dsimp only [towerStratumHeight] at h1
                    have h2 := le_trans (le_max_left _ _) (le_trans (foldl_max_le _ st.galElems _).1 h1)
                    exact le_trans ((foldl_max_le _ st.nonzeros _).2 u hu) h2
                  have hnz_def : ∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u := by
                    have haux : ∀ (l : List (st.shape.Elem α₀)) (ys ds : List (s_dst.Elem α₀)),
                        evalListInTower eng.K₀ B_dst vars l = some (ys, ds) →
                        (∀ x ∈ l, M_src.valid x) → (∀ x ∈ l, elemHeightTower eng.elemHeight x ≤ bound) →
                        (∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                        ∀ x ∈ l, ElemDefinedAt engM hK st.tower a x := by
                      intro l
                      induction l with
                      | nil => intro _ _ _ _ _ _ _ h; simp at h
                      | cons x xs ihL =>
                          intro ys ds hm hlv hlh hlds z hz
                          simp only [evalListInTower] at hm
                          cases he1 : evalInTower eng.K₀ B_dst vars x with
                          | none => rw [he1] at hm; cases hm
                          | some q1 =>
                              cases he2 : evalListInTower eng.K₀ B_dst vars xs with
                              | none => rw [he1, he2] at hm; cases hm
                              | some q2 =>
                                  rw [he1, he2] at hm
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hm
                                  obtain ⟨rfl, rfl⟩ := hm
                                  rcases List.mem_cons.mp hz with rfl | hz'
                                  · exact evalInTower_dens_imp_defined hsp_dst M_exp hM0 hsp_src hlen_v hvars_sp
                                      z q1.1 q1.2 (hlv z (List.mem_cons_self ..)) (hlh z (List.mem_cons_self ..)) he1
                                      (fun d hd' => hlds d (List.mem_append_left _ hd'))
                                  · exact ihL q2.1 q2.2 he2
                                      (fun w hw => hlv w (List.mem_cons_of_mem _ hw))
                                      (fun w hw => hlh w (List.mem_cons_of_mem _ hw))
                                      (fun d hd' => hlds d (List.mem_append_right _ hd')) z hz'
                    exact haux st.nonzeros nzD den1 hnz_ev hwf.nonzeros_valid hnz_h hden1_p
                  have hls_s := evalListInTower_sound hsp_dst M_exp hM0 hsp_src hlen_v hvars_sp
                    st.nonzeros hwf.nonzeros_valid nzD den1 hnz_ev
                  obtain ⟨hlen_nz, hnz_eq⟩ := hls_s.2.2
                  intro u hu
                  refine ⟨hnz_def u hu, ?_⟩
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                  obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hden1_p hnz_def idx hidx
                  obtain ⟨_, hy_ne⟩ := hnzD_p _ (List.getElem_mem (hlen_nz ▸ hidx))
                  refine ⟨hx_R, fun h0 => hy_ne ?_⟩
                  have hφ0 : φ_dst ⟨M_dst.toF (nzD[idx]'(hlen_nz ▸ hidx)), hy_R⟩ = 0 := by
                    rw [heq, h0]
                    exact (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp 0).mpr rfl
                  exact hφ0
                by_cases htriv : isTrivialTowerCover st = true
                · -- Case A: `isTrivialTowerCover st = true`
                  simp only [htriv, ↓reduceIte]
                  let coreTriv := ancD ++ ancDens ++ nzD ++ den1
                  let badTriv := (coreTriv.flatMap (elemDenoms eng.K₀ B_dst)).filter fun b => !K_dst.isZero b
                  let stTriv := trivialTowerStratum eng.K₀ B_dst (badTriv ++ coreTriv) (st.con.headD false)
                  let hMain := max hBase (towerStratumHeight eng.elemHeight stTriv)
                  have hcore_v : ∀ u ∈ coreTriv, M_dst.valid u ∧ M_dst.toF u ≠ 0 := by
                    intro u hu
                    simp only [coreTriv, List.mem_append] at hu
                    rcases hu with ((h | h) | h) | h
                    · exact ⟨hancD_wf.1 u h, hancD_ne u h⟩
                    · exact hancD_wf.2 u h
                    · exact ⟨hnzD_wf.1 u h, hnzD_ne u h⟩
                    · exact hnzD_wf.2 u h
                  have hbad_v : ∀ b ∈ badTriv, M_dst.valid b ∧ M_dst.toF b ≠ 0 := by
                    intro b hb
                    obtain ⟨hb_in, _⟩ := List.mem_filter.mp hb
                    obtain ⟨c, hc, hb_d⟩ := List.mem_flatMap.mp hb_in
                    exact elemDenoms_valid hB_dst c (hcore_v c hc).1 b hb_d
                  have hstTriv_wf : TowerStratumWFAt M₀ stTriv F_dst M_dst :=
                    trivialTowerStratum_wf hB_dst
                      (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).1) (fun h => (hcore_v u h).1))
                      (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).2) (fun h => (hcore_v u h).2))
                      (st.con.headD false)
                  constructor
                  · intro st' hst'
                    rcases List.mem_cons.mp hst' with rfl | hbad_in
                    · exact ⟨⟨F_dst, inferInstance, M_dst, hstTriv_wf⟩,
                        trivialTowerStratum_coverDefinedOfNZ engM B_dst _ _,
                        le_trans (le_max_right _ _) (le_max_left _ _), le_refl _⟩
                    · rw [concatWithH_mem] at hbad_in
                      obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                      obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                      obtain ⟨hwf', hcov', hh', hdim'⟩ := (hbad_rec b (hbad_v b hb_mem).1 (hbad_v b hb_mem).2).1 st' hst'_in
                      exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _)), le_of_lt hdim'⟩
                  · intro K _ _ bound hK hb a
                    have hbBase : hBase ≤ bound :=
                      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
                    constructor
                    · intro st' hst' hpt'
                      rcases List.mem_cons.mp hst' with rfl | hbad_in
                      · obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, _⟩ := hpt'
                        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_dst hB2
                        cases hinst; cases hM
                        obtain ⟨R_src, φ_src, hsp_src, hnz_src⟩ := hsrc_of_core K hK
                          (le_trans (le_max_left _ _) hb) hbBase hsp2
                          (fun u hu => (hnz2 u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))).2)
                          (fun u hu => (hnz2 u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))).2)
                          (fun u hu => (hnz2 u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hu)))).2)
                          (fun u hu => (hnz2 u (List.mem_append_right _ (List.mem_append_right _ hu))).2)
                        obtain ⟨hst_pt, hst_holds⟩ := isTrivialTowerCover_holds_iff hwf hcov_def
                          (le_trans hst_h_base hbBase) htriv hsp_src hnz_src
                        refine ⟨hst_pt, ?_, ⟨R2, φ2, hsp2⟩,
                          evalAncestorsNZ_sound_pt hsp2 ancestors hanc_wf
                            (fun anc hanc => le_trans (hanc_h_base anc hanc) hbBase) hanc_ev
                            (fun u hu => (hnz2 u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))).2)
                            (fun u hu => (hnz2 u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))).2)⟩
                        rw [hst_holds]
                        exact trivialTowerStratum_holds_iff hB_dst
                          (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).1) (fun h => (hcore_v u h).1))
                          (fun u hu => (List.mem_append.mp hu).elim (fun h => (hbad_v u h).2) (fun h => (hcore_v u h).2))
                          (st.con.headD false) ⟨F_dst, inferInstance, M_dst, hB_dst, R2, φ2, hsp2, hnz2, ‹_›⟩
                      · rw [concatWithH_mem] at hbad_in
                        obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                        have hb' : max bound0 _ ≤ bound :=
                          max_le (le_trans (le_max_left _ _) hb)
                            (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                        exact ((hbad_rec b (hbad_v b hb_mem).1 (hbad_v b hb_mem).2).2 K hK hb' a).1 st' hst'_in hpt'
                    · intro ⟨R_dst, φ_dst, hsp_dst, hdef_dst⟩ hanc_pt hst_pt
                      have hcore_h : ∀ u ∈ coreTriv, elemHeightTower eng.elemHeight u ≤ bound := by
                        intro u hu
                        have hstT_le : towerStratumHeight eng.elemHeight stTriv ≤ bound :=
                          le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
                        dsimp only [towerStratumHeight, stTriv, trivialTowerStratum] at hstT_le
                        have h1 := le_trans (le_max_left _ _) (le_trans (foldl_max_le _ [[]] _).1 hstT_le)
                        exact le_trans ((foldl_max_le _ (badTriv ++ coreTriv) _).2 u (List.mem_append_right _ hu)) h1
                      rcases list_defined_or_exists_bad_denom hsp_dst coreTriv (fun u hu => (hcore_v u hu).1) hcore_h with
                        ⟨hcore_def, hbad_def⟩ | ⟨b, hb_mem, _, _, hb_def, hb_R, hb_0⟩
                      · -- All of `coreTriv` and `badTriv` are defined & nonzero → `stTriv.PointOn`!
                        obtain ⟨ancD', ancDens', hsome1, hancD_nz, hancDens_nz⟩ :=
                          evalAncestorsNZ_defined_some hsp_dst ancestors hanc_wf hanc_pt
                        rw [hanc_ev] at hsome1; rcases Option.some.inj hsome1 with ⟨rfl, rfl⟩
                        obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz_pt, _⟩ := hst_pt
                        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
                        cases hinst; cases hM
                        let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                        have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                        obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
                        obtain ⟨nzD', den1', hsome2, hden1_nz⟩ := evalListInTower_defined_some hsp_dst M_exp hM0 hsp2
                          hlen_v hvars_sp st.nonzeros hwf.nonzeros_valid (fun u hu => (hnz_pt u hu).1)
                        rw [hnz_ev] at hsome2; rcases Option.some.inj hsome2 with ⟨rfl, rfl⟩
                        have hls_s := evalListInTower_sound hsp_dst M_exp hM0 hsp2 hlen_v hvars_sp
                          st.nonzeros hwf.nonzeros_valid nzD den1 hnz_ev
                        obtain ⟨hlen_nz, hnz_eq⟩ := hls_s.2.2
                        have hnzD_nz : ∀ u ∈ nzD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0 := by
                          intro u hu
                          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                          have hidx' : idx < st.nonzeros.length := hlen_nz ▸ hidx
                          obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hden1_nz (fun c hc => (hnz_pt c hc).1) idx hidx'
                          refine ⟨hy_R, fun h0 => ?_⟩
                          rw [h0] at heq
                          exact (hnz_pt _ (List.getElem_mem hidx')).2.choose_spec
                            ((frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm)
                        refine ⟨stTriv, List.mem_cons_self .., ⟨F_dst, inferInstance, M_dst, hB_dst, R_dst, φ_dst, hsp_dst, ?_, ?_⟩, hdef_dst⟩
                        · intro u hu
                          rcases List.mem_append.mp hu with h1 | h2
                          · exact hbad_def u (List.mem_filter.mp h1).1
                          · refine ⟨hcore_def u h2, ?_⟩
                            rcases List.mem_append.mp h2 with h123 | h4
                            · rcases List.mem_append.mp h123 with h12 | h3
                              · rcases List.mem_append.mp h12 with h1 | h2'
                                · exact hancD_nz u h1
                                · exact hancDens_nz u h2'
                              · exact hnzD_nz u h3
                            · exact hden1_nz u h4
                        · obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp_dst
                          have hcov_def' : ∀ c ∈ polyX K_dst, ElemDefinedAt engM hK B_dst a c := by
                            intro c hc
                            change c ∈ [K_dst.zero, K_dst.one] at hc
                            rcases List.mem_cons.mp hc with rfl | hc'
                            · exact h0_def
                            · rw [List.mem_singleton.mp hc']; exact h1_def
                          refine ⟨hcov_def', ?_, poly_mem_subring_of_defined hsp_dst hcov_def', ?_⟩
                          · intro g hg c hc
                            dsimp only [stTriv, trivialTowerStratum] at hg
                            cases hg with
                            | head => cases hc
                            | tail _ h => cases h
                          · have hpx : polyMapSubring φ_dst (M_dst.polyToF (polyX K_dst))
                                (poly_mem_subring_of_defined hsp_dst hcov_def') = Polynomial.X := by
                              ext j; rw [polyMapSubring_coeff, Polynomial.coeff_X]
                              by_cases hj : 1 = j
                              · have hs : (⟨(M_dst.polyToF (polyX K_dst)).coeff j,
                                    poly_mem_subring_of_defined hsp_dst hcov_def' j⟩ : R_dst) = 1 :=
                                  Subtype.ext (by dsimp only; rw [M_dst.polyToF_X, Polynomial.coeff_X, if_pos hj]; rfl)
                                rw [hs, map_one, if_pos hj]
                              · have hs : (⟨(M_dst.polyToF (polyX K_dst)).coeff j,
                                    poly_mem_subring_of_defined hsp_dst hcov_def' j⟩ : R_dst) = 0 :=
                                  Subtype.ext (by dsimp only; rw [M_dst.polyToF_X, Polynomial.coeff_X, if_neg hj]; rfl)
                                rw [hs, map_zero, if_neg hj]
                            change (polyMapSubring φ_dst (M_dst.polyToF (polyX K_dst)) _).Separable
                            rw [hpx]; exact Polynomial.separable_X
                      · -- Some `b ∈ badTriv` vanishes at `a` → covered by `badStrats`!
                        let fBad : s_dst.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                          let (hRecB, recBs) := restrictBaseTowerZero eng B_dst b'
                          let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                            specializeStratumFuel eng df B'' (⟨s'', B'', nz''⟩ :: ancestors) st
                          (max hRecB hSub, subStrats)
                        have hp_mem : fBad b ∈ badTriv.map fBad := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                        have hb' : max bound0 _ ≤ bound :=
                          max_le (le_trans (le_max_left _ _) hb)
                            (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                        obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                          ((hbad_rec b (hbad_v b hb_mem).1 (hbad_v b hb_mem).2).2 K hK hb' a).2
                            ⟨R_dst, φ_dst, hsp_dst, hdef_dst, hb_def, hb_R, hb_0⟩ hanc_pt hst_pt
                        exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                · -- Case B: `isTrivialTowerCover st = false`
                  simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                  cases hcov_ev : evalPolyInTower eng.K₀ B_dst vars st.coverPoly with
                  | none =>
                      refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                      intro ⟨R_dst, φ_dst, hsp_dst, _⟩ _ hst_pt
                      obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, _, hcov_pt, _⟩ := hst_pt
                      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
                      cases hinst; cases hM
                      let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                      have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
                      obtain ⟨pD, ds, hsome, _⟩ := evalPolyInTower_defined_some hsp_dst M_exp hM0 hsp2
                        hlen_v hvars_sp st.coverPoly hwf.cover_valid hcov_pt
                      rw [hsome] at hcov_ev; cases hcov_ev
                  | some pcov =>
                      rcases pcov with ⟨covD, den2⟩
                      have hcovD_wf := evalPolyInTower_valid_wf hB_dst hwf.towerWF hvars_v hwf.cover_valid hcov_ev
                      -- Generic specialization at the generic point of `B_dst`:
                      let Ω_dst := AlgebraicClosure F_dst
                      let ι_dst : F_dst →+* Ω_dst := algebraMap F_dst Ω_dst
                      have hcharΩ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω_dst eng.charP) := by
                        rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp, hcp, _⟩
                        · exact Or.inl h0
                        · right; refine ⟨hp, ?_⟩
                          obtain ⟨hι0, _, _, _, _, _, _, _⟩ :=
                            towerGenSpec_self (p := 0) hB_dst Ω_dst (Or.inl rfl) ι_dst
                          exact (RingHom.charP_iff_charP hι0 eng.charP).mp hcp
                      obtain ⟨ι₀_g, a_g, R_g, φ_g, _, hsp_g, _, hφ_g_all⟩ :=
                        towerGenSpec_self (p := eng.charP) hB_dst Ω_dst hcharΩ ι_dst
                      have hanc_g_nz : ∀ anc ∈ ancestors,
                          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω_dst},
                            TowerGenSpec eng.charP ι₀_g hB_a a_g R_a φ_a →
                            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0 := by
                        apply evalAncestorsNZ_genSound hF₀_frob hB_dst hcharΩ hsp_g ancestors ancD ancDens hanc_wf hanc_ev
                        · intro u hu
                          obtain ⟨hu_R, hu_eq⟩ := hφ_g_all (M_dst.toF u)
                          exact ⟨hu_R, by rw [hu_eq]; exact (map_ne_zero ι_dst).mpr (hancD_ne u hu)⟩
                        · intro d hd
                          obtain ⟨hd_R, hd_eq⟩ := hφ_g_all (M_dst.toF d)
                          exact ⟨hd_R, by rw [hd_eq]; exact (map_ne_zero ι_dst).mpr (hancD_wf.2 d hd).2⟩
                      obtain ⟨R_src_g, φ_src_g, hsp_src_g⟩ := hsubGen hcharΩ hsp_g hanc_g_nz
                      let M_pow_g := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                      obtain ⟨R_sh_g, φ_sh_g, hsp_sh_g, _, _⟩ :=
                        hsp_src_g.comp_frobPowK hcharΩ hF₀_frob M_pow_g
                      obtain ⟨hlen_vg, hval_vg, hvars_g⟩ := varsForSrc_genSpec st.tower hsp_g
                      obtain ⟨hcov_R_g, hcovD_R_g, hcov_eq_g⟩ := evalPolyInTower_genSound hsp_g hsp_sh_g
                        vars hlen_vg hval_vg hvars_g st.coverPoly covD den2 hwf.cover_valid hcov_ev
                        (fun d hd => by
                          obtain ⟨hd_R, hd_eq⟩ := hφ_g_all (M_dst.toF d)
                          exact ⟨hd_R, by rw [hd_eq]; exact (map_ne_zero ι_dst).mpr (hcovD_wf.2 d hd).2⟩)
                      have hcovD_map_g : polyMapSubring φ_sh_g (M_src.polyToF st.coverPoly) hcov_R_g =
                          (M_dst.polyToF covD).map ι_dst := by
                        rw [hcov_eq_g]
                        ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
                        obtain ⟨h1, h2⟩ := hφ_g_all ((M_dst.polyToF covD).coeff j)
                        exact h2
                      obtain ⟨hm1, hdeg_sh⟩ := polyMapSubring_monic φ_sh_g hcov_R_g hwf.cover_monic
                      have hcovD_mon : (M_dst.polyToF covD).Monic := by
                        have hm1' : ((M_dst.polyToF covD).map ι_dst).Monic := by
                          rw [← hcovD_map_g]; exact hm1
                        rw [Polynomial.Monic, Polynomial.leadingCoeff]
                        apply ι_dst.injective
                        rw [map_one, ← Polynomial.coeff_map,
                          ← Polynomial.natDegree_map_eq_of_injective ι_dst.injective]
                        exact hm1'.leadingCoeff
                      have hcovD_deg : 1 ≤ (M_dst.polyToF covD).natDegree := by
                        have hnd1 : (M_dst.polyToF covD).natDegree = (M_src.polyToF st.coverPoly).natDegree := by
                          rw [← Polynomial.natDegree_map_eq_of_injective ι_dst.injective, ← hcovD_map_g]
                          exact hdeg_sh
                        rw [hnd1]; exact hwf.cover_irred.natDegree_pos
                      let disc := polyResultant (B_dst.field eng.K₀) covD (polyDeriv (B_dst.field eng.K₀) covD)
                      have hdisc_v : M_dst.valid disc :=
                        (M_dst.polyResultant_spec ι_dst hcovD_wf.1 (M_dst.polyValid_deriv hcovD_wf.1)).1
                      by_cases hdeg_disc : (polyDeg (B_dst.field eng.K₀) covD == 0 ||
                          (B_dst.field eng.K₀).isZero (polyResultant (B_dst.field eng.K₀) covD (polyDeriv (B_dst.field eng.K₀) covD))) = true
                      · simp only [hdeg_disc, ↓reduceIte]
                        refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                        intro ⟨R_dst, φ_dst, hsp_dst, _⟩ _ hst_pt
                        exfalso
                        obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, _, hcov_pt, _, hcov_R2, hcov_sep2⟩ := hst_pt
                        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
                        cases hinst; cases hM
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
                        rcases Bool.or_eq_true_iff.mp hdeg_disc with hdeg0 | hdisc0
                        · have h0 : polyDeg (B_dst.field eng.K₀) covD = 0 := by simpa using hdeg0
                          have hnd := M_dst.polyToF_natDegree hcovD_wf.1; omega
                        · have hd0 : M_dst.toF disc = 0 := (M_dst.isZero_iff hdisc_v).mp hdisc0
                          obtain ⟨_, hdisc_R, hdisc_iff⟩ :=
                            polyResultant_deriv_sep_iff φ_dst hcovD_wf.1 hcovD_mon hcovD_deg hcovD_R
                          have hne := hdisc_iff.mpr hcovD_sepK
                          exact hne (by rw [show (⟨M_dst.toF disc, hdisc_R⟩ : R_dst) = 0 from Subtype.ext hd0, map_zero])
                      · simp only [hdeg_disc, ↓reduceIte]
                        have hdisc_ne : M_dst.toF disc ≠ 0 := fun h0 =>
                          hdeg_disc (Bool.or_eq_true_iff.mpr (Or.inr ((M_dst.isZero_iff hdisc_v).mpr h0)))
                        have hcovD_sepF : (M_dst.polyToF covD).Separable := by
                          obtain ⟨_, hdisc_R, hdisc_iff⟩ := polyResultant_deriv_sep_iff
                            ((RingHom.id F_dst).comp (⊤ : Subring F_dst).subtype)
                            hcovD_wf.1 hcovD_mon hcovD_deg (fun _ => Subring.mem_top _)
                          have hsep_id := hdisc_iff.mp hdisc_ne
                          have heq_id : polyMapSubring ((RingHom.id F_dst).comp (⊤ : Subring F_dst).subtype)
                              (M_dst.polyToF covD) (fun _ => Subring.mem_top _) = M_dst.polyToF covD := by
                            ext j; rw [polyMapSubring_coeff]; rfl
                          rwa [heq_id] at hsep_id
                        -- Identify local `evalGals` with `evalPolyListInTower`:
                        have hevalGals_eq : ∀ (gs : List (Poly (st.shape.Elem α₀))),
                            specializeStratumFuel.evalGals eng s_dst B_dst st vars gs =
                              evalPolyListInTower eng.K₀ B_dst vars gs := by
                          intro gs
                          induction gs with
                          | nil => rfl
                          | cons g rest ihG =>
                              simp only [specializeStratumFuel.evalGals, evalPolyListInTower, ihG]
                              cases evalPolyInTower eng.K₀ B_dst vars g with
                              | none => rfl
                              | some p =>
                                  cases evalPolyListInTower eng.K₀ B_dst vars rest with
                                  | none => rfl
                                  | some q => rfl
                        rw [hevalGals_eq]
                        cases hgal_ev : evalPolyListInTower eng.K₀ B_dst vars st.galElems with
                        | none =>
                            refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
                            intro ⟨R_dst, φ_dst, hsp_dst, _⟩ _ hst_pt
                            obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, _, _, hgal_pt, _⟩ := hst_pt
                            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
                            cases hinst; cases hM
                            let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                            have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                            obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
                            have hgal_pv : ∀ g ∈ st.galElems, M_src.PolyValid g := fun g hg => by
                              haveI : Fact (Irreducible (M_src.polyToF st.coverPoly)) := ⟨hwf.cover_irred⟩
                              exact (hwf.gal_valid g hg).1
                            obtain ⟨gsD, ds, hsome, _⟩ := evalPolyListInTower_defined_some hsp_dst M_exp hM0 hsp2
                              hlen_v hvars_sp st.galElems hgal_pv hgal_pt
                            rw [hsome] at hgal_ev; cases hgal_ev
                        | some pgals =>
                            rcases pgals with ⟨galsD, den3⟩
                            have hgal_pv : ∀ g ∈ st.galElems, M_src.PolyValid g := fun g hg => by
                              haveI : Fact (Irreducible (M_src.polyToF st.coverPoly)) := ⟨hwf.cover_irred⟩
                              exact (hwf.gal_valid g hg).1
                            have hgalD_wf := evalPolyListInTower_valid_wf hB_dst hwf.towerWF
                              ⟨hlen_vg, hvars_v⟩ st.galElems hgal_pv hgal_ev
                            obtain ⟨hgalsD_len, hgals_eq_g⟩ := evalPolyListInTower_genSound hsp_g hsp_sh_g
                              vars hlen_vg hval_vg hvars_g st.galElems hgal_pv hgal_ev
                              (fun d hd => by
                                obtain ⟨hd_R, hd_eq⟩ := hφ_g_all (M_dst.toF d)
                                exact ⟨hd_R, by rw [hd_eq]; exact (map_ne_zero ι_dst).mpr (hgalD_wf.2.2 d hd).2⟩)
                            have hgals_R_g : ∀ i : Fin st.galElems.length, ∀ j, (M_src.polyToF st.galElems[i]).coeff j ∈ R_sh_g :=
                              fun i => (hgals_eq_g i).choose
                            have hgals_map_g : ∀ i : Fin st.galElems.length,
                                polyMapSubring φ_sh_g (M_src.polyToF st.galElems[i]) (hgals_R_g i) =
                                  (M_dst.polyToF (galsD[i.val]'(hgalsD_len.symm ▸ i.isLt))).map ι_dst := by
                              intro i
                              obtain ⟨h1, h2⟩ := (hgals_eq_g i).choose_spec
                              rw [h2]
                              ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
                              obtain ⟨_, h3⟩ := hφ_g_all ((M_dst.polyToF (galsD[i.val]'(hgalsD_len.symm ▸ i.isLt))).coeff j)
                              exact h3
                            -- Apply `galCover_pullback_wf`!
                            let sd := eng.splitTower B_dst covD
                            let L_c := extField K_dst sd.minpoly
                            let covL := covD.map (polyC K_dst)
                            have hpb := galCover_pullback_wf engM hwf hB_dst covD hcovD_wf.1 hcovD_mon.ne_zero
                              hcovD_sepF hcovD_deg galsD hgalsD_len hgalD_wf.2.1 R_sh_g φ_sh_g
                              hcov_R_g hcovD_map_g hgals_R_g hgals_map_g covD hcovD_wf.1 hcovD_mon.ne_zero
                              hcovD_sepF (dvd_refl _)
                            obtain ⟨α_ex, hα₀_mem, hα₀_z⟩ := hpb.1
                            have hfind_ne : (sd.roots.find? fun r => L_c.isZero (polyEval L_c covL r)) ≠ none := by
                              intro hnone
                              have := List.find?_eq_none.mp hnone α_ex hα₀_mem
                              exact this hα₀_z
                            cases hfind : sd.roots.find? fun r => L_c.isZero (polyEval L_c covL r) with
                            | none => exact absurd hfind hfind_ne
                            | some α₁ =>
                                obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, _, _, hsd_gal_v, hsd_splits, hsd_nodup, hsd_len⟩ :=
                                  engM.splitTower_spec hB_dst covD hcovD_wf.1 hcovD_mon.ne_zero hcovD_sepF
                                haveI : Fact (Irreducible (M_dst.polyToF sd.minpoly)) := ⟨hm_irred⟩
                                let ML := M_dst.extFieldModel sd.minpoly hm_v
                                have hα₁_mem : α₁ ∈ sd.roots := List.mem_of_find?_eq_some hfind
                                have hα₁_z : L_c.isZero (polyEval L_c covL α₁) = true :=
                                  @List.find?_some _ (fun r => L_c.isZero (polyEval L_c covL r)) _ _ hfind
                                have hα₁_v : ML.valid α₁ := hroots_v α₁ hα₁_mem
                                have hcovL_v : ML.PolyValid covL := fun c hc => by
                                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                                  refine ⟨M_dst.polyValid_C (hcovD_wf.1 x hx), Or.inr ?_⟩
                                  rw [M_dst.polyToF_C (hcovD_wf.1 x hx), Polynomial.natDegree_C]
                                  exact hm_irred.natDegree_pos
                                have hcovL_toF : ML.polyToF covL =
                                    (M_dst.polyToF covD).map (AdjoinRoot.of (M_dst.polyToF sd.minpoly)) := by
                                  ext j; rw [ML.polyToF_coeff, Polynomial.coeff_map, M_dst.polyToF_coeff]
                                  by_cases hj : j < covD.length
                                  · have hjL : j < covL.length := by simpa [covL] using hj
                                    rw [List.getElem?_eq_getElem hjL, List.getElem?_eq_getElem hj]
                                    simp only [covL, List.getElem_map]
                                    change AdjoinRoot.mk (M_dst.polyToF sd.minpoly) (M_dst.polyToF (polyC K_dst covD[j])) = _
                                    rw [M_dst.polyToF_C (hcovD_wf.1 _ (List.getElem_mem hj)), AdjoinRoot.mk_C]
                                  · have hjL : ¬ j < covL.length := by simpa [covL] using hj
                                    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), map_zero]
                                have hα₁_root : ((M_dst.polyToF covD).map (AdjoinRoot.of (M_dst.polyToF sd.minpoly))).eval
                                    (ML.toF α₁) = 0 := by
                                  obtain ⟨hv_ev, heq_ev⟩ := ML.polyEval_toF hcovL_v hα₁_v
                                  have h0 := (ML.isZero_iff hv_ev).mp hα₁_z
                                  rwa [heq_ev, hcovL_toF] at h0
                                obtain ⟨ρ, hρ_find, hρ_eq, hρ_closed⟩ := hpb.2 hm_v hm_irred α₁ hα₁_v hα₁_root
                                have hm_sep : (M_dst.polyToF sd.minpoly).Separable :=
                                  separable_of_splits_nodup hm_mon hm_irred hsd_nodup (by
                                    convert hsd_splits using 2; rw [List.map_map]; rfl)
                                let conD := sd.galElems.map fun τ =>
                                  let img := polyMod K_dst (polyComp K_dst α₁ τ) sd.minpoly
                                  match (galsD.zipIdx).findSome? fun (g, idx) =>
                                    if L_c.eq (polyMod K_dst (polyComp K_dst g α₁) sd.minpoly) img then some idx
                                    else none with
                                  | some i => st.con.getD i false
                                  | none => false
                                have hconD_getD : ∀ i : Fin sd.galElems.length,
                                    conD.getD i.val false = st.con.getD (ρ i).val false := by
                                  intro i
                                  have hlt : i.val < conD.length := by simp [conD]
                                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                                  simp only [Option.getD_some, conD, List.getElem_map]
                                  exact congrArg (fun o => match o with | some j => st.con.getD j false | none => false)
                                    (hρ_find i)
                                let discSD := polyResultant K_dst sd.minpoly (polyDeriv K_dst sd.minpoly)
                                have hdiscSD_v : M_dst.valid discSD :=
                                  (M_dst.polyResultant_spec ι_dst hm_v (M_dst.polyValid_deriv hm_v)).1
                                have hdiscSD_ne : M_dst.toF discSD ≠ 0 := by
                                  obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                    ((RingHom.id F_dst).comp (⊤ : Subring F_dst).subtype)
                                    hm_v hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _)
                                  exact hiff.mpr (by
                                    have heq_id : polyMapSubring ((RingHom.id F_dst).comp (⊤ : Subring F_dst).subtype)
                                        (M_dst.polyToF sd.minpoly) (fun _ => Subring.mem_top _) = M_dst.polyToF sd.minpoly := by
                                      ext j; rw [polyMapSubring_coeff]; rfl
                                    rwa [heq_id])
                                let coreNZ := disc :: (ancD ++ ancDens ++ nzD ++ den1 ++ den2 ++ den3)
                                let sdDens := polyDenoms eng.K₀ B_dst sd.minpoly ++
                                  sd.galElems.flatMap (polyDenoms eng.K₀ B_dst) ++
                                  sd.roots.flatMap (polyDenoms eng.K₀ B_dst) ++
                                  coreNZ.flatMap (elemDenoms eng.K₀ B_dst) ++
                                  polyDenoms eng.K₀ B_dst covD ++
                                  galsD.flatMap (polyDenoms eng.K₀ B_dst)
                                let badSD := (discSD :: elemDenoms eng.K₀ B_dst discSD ++ sdDens).filter
                                  fun b => !K_dst.isZero b
                                let stMain : TowerStratum α₀ n := {
                                  shape := s_dst, tower := B_dst, nonzeros := badSD ++ coreNZ,
                                  coverPoly := sd.minpoly, galElems := sd.galElems, con := conD
                                }
                                have hcoreNZ_v : ∀ u ∈ coreNZ, M_dst.valid u ∧ M_dst.toF u ≠ 0 := by
                                  intro u hu
                                  rcases List.mem_cons.mp hu with rfl | hu'
                                  · exact ⟨hdisc_v, hdisc_ne⟩
                                  · simp only [List.mem_append] at hu'
                                    rcases hu' with ((((h | h) | h) | h) | h) | h
                                    · exact ⟨hancD_wf.1 u h, hancD_ne u h⟩
                                    · exact hancD_wf.2 u h
                                    · exact ⟨hnzD_wf.1 u h, hnzD_ne u h⟩
                                    · exact hnzD_wf.2 u h
                                    · exact hcovD_wf.2 u h
                                    · exact hgalD_wf.2.2 u h
                                have hsdDens_v : ∀ d ∈ sdDens, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
                                  intro d hd
                                  simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms] at hd
                                  rcases hd with ((((⟨c, hc, hd'⟩ | ⟨g, hg, c, hc, hd'⟩) | ⟨r, hr, c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨g, hg, c, hc, hd'⟩
                                  · exact elemDenoms_valid hB_dst c (hm_v c hc) d hd'
                                  · exact elemDenoms_valid hB_dst c ((hsd_gal_v g hg).1 c hc) d hd'
                                  · exact elemDenoms_valid hB_dst c ((hroots_v r hr).1 c hc) d hd'
                                  · exact elemDenoms_valid hB_dst c (hcoreNZ_v c hc).1 d hd'
                                  · exact elemDenoms_valid hB_dst c (hcovD_wf.1 c hc) d hd'
                                  · exact elemDenoms_valid hB_dst c (hgalD_wf.2.1 g hg c hc) d hd'
                                have hbadSD_v : ∀ b ∈ badSD, M_dst.valid b ∧ M_dst.toF b ≠ 0 := by
                                  intro b hb
                                  obtain ⟨hb_in, _⟩ := List.mem_filter.mp hb
                                  rcases List.mem_cons.mp hb_in with rfl | hb'
                                  · exact ⟨hdiscSD_v, hdiscSD_ne⟩
                                  · rcases List.mem_append.mp hb' with h1 | h2
                                    · exact elemDenoms_valid hB_dst discSD hdiscSD_v b h1
                                    · exact hsdDens_v b h2
                                have hstMain_wf : TowerStratumWFAt M₀ stMain F_dst M_dst := {
                                  towerWF := hB_dst
                                  nonzeros_valid := fun u hu =>
                                    (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).1) (fun h => (hcoreNZ_v u h).1)
                                  nonzeros_ne_zero := fun u hu =>
                                    (List.mem_append.mp hu).elim (fun h => (hbadSD_v u h).2) (fun h => (hcoreNZ_v u h).2)
                                  cover_valid := hm_v
                                  cover_monic := hm_mon
                                  cover_irred := hm_irred
                                  cover_sep := hm_sep
                                  gal_valid := hsd_gal_v
                                  gal_splits := hsd_splits
                                  gal_nodup := hsd_nodup
                                  gal_length := hsd_len
                                  con_length := by simp [stMain, conD]
                                  con_closed := fun i j k hconj => by
                                    change conD.getD i.val false = conD.getD k.val false
                                    rw [hconD_getD i, hconD_getD k]
                                    exact hρ_closed i j k hconj
                                }
                                have hstMain_cov : CoverDefinedOfNZ engM stMain := by
                                  apply coverDefinedOfNZ_of_denoms hstMain_wf
                                  · intro c hc d hd
                                    have hne := (elemDenoms_valid hB_dst c (hm_v c hc) d hd).2
                                    have hv := (elemDenoms_valid hB_dst c (hm_v c hc) d hd).1
                                    have hnz_b : (!K_dst.isZero d) = true := by
                                      have hz : (B_dst.field eng.K₀).isZero d = false :=
                                        Bool.eq_false_iff.mpr ((M_dst.isZero_iff hv).not.mpr hne)
                                      change (!((B_dst.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                    exact List.mem_append_left _ (List.mem_filter.mpr
                                      ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                        (List.mem_append_left _ (List.mem_append_left _
                                          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                                            (List.mem_flatMap.mpr ⟨c, hc, hd⟩))))))), hnz_b⟩)
                                  · intro g hg c hc d hd
                                    have hne := (elemDenoms_valid hB_dst c ((hsd_gal_v g hg).1 c hc) d hd).2
                                    have hv := (elemDenoms_valid hB_dst c ((hsd_gal_v g hg).1 c hc) d hd).1
                                    have hnz_b : (!K_dst.isZero d) = true := by
                                      have hz : (B_dst.field eng.K₀).isZero d = false :=
                                        Bool.eq_false_iff.mpr ((M_dst.isZero_iff hv).not.mpr hne)
                                      change (!((B_dst.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                    exact List.mem_append_left _ (List.mem_filter.mpr
                                      ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                        (List.mem_append_left _ (List.mem_append_left _
                                          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                                            (List.mem_flatMap.mpr ⟨g, hg, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))))))), hnz_b⟩)
                                constructor
                                · intro st' hst'
                                  rcases List.mem_cons.mp hst' with rfl | hbad_in
                                  · exact ⟨⟨F_dst, inferInstance, M_dst, hstMain_wf⟩, hstMain_cov,
                                      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))), le_refl _⟩
                                  · rw [concatWithH_mem] at hbad_in
                                    obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                    obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                    obtain ⟨hwf', hcov', hh', hdim'⟩ := (hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).1 st' hst'_in
                                    exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _)), le_of_lt hdim'⟩
                                · intro K _ _ bound hK hb a
                                  have hMain_le : max (max (max hBase (max (polyHeightTower eng.elemHeight covD)
                                        (elemHeightTower eng.elemHeight disc)))
                                      (max (polyHeightTower eng.elemHeight sd.minpoly)
                                        (max (polyListHeightTower eng.elemHeight sd.roots)
                                             (polyListHeightTower eng.elemHeight sd.galElems))))
                                    (max (elemHeightTower eng.elemHeight discSD)
                                      (max (polyListHeightTower eng.elemHeight galsD)
                                           (towerStratumHeight eng.elemHeight stMain))) ≤ bound :=
                                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
                                  have hbBase : hBase ≤ bound :=
                                    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le))
                                  have hcovD_h : polyHeightTower eng.elemHeight covD ≤ bound :=
                                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le)))
                                  have hdiscSD_h : elemHeightTower eng.elemHeight discSD ≤ bound :=
                                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMain_le)
                                  have hgalsD_h : polyListHeightTower eng.elemHeight galsD ≤ bound :=
                                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                  have hstM_h : towerStratumHeight eng.elemHeight stMain ≤ bound :=
                                    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hMain_le))
                                  have hroots_h : polyListHeightTower eng.elemHeight sd.roots ≤ bound :=
                                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le)))
                                  constructor
                                  · -- Soundness of `stMain :: badStrats`
                                    intro st' hst' hpt'
                                    rcases List.mem_cons.mp hst' with rfl | hbad_in
                                    · obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, hcov2, hgal2, hm_R2, hm_sep2⟩ := hpt'
                                      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_dst hB2
                                      cases hinst; cases hM
                                      have hcore_pt : ∀ u ∈ coreNZ, ElemDefinedAt engM hK B_dst a u ∧
                                          ∃ hu : M_dst.toF u ∈ R2, φ2 ⟨M_dst.toF u, hu⟩ ≠ 0 :=
                                        fun u hu => hnz2 u (List.mem_append_right _ hu)
                                      obtain ⟨R_src, φ_src, hsp_src, hnz_src⟩ := hsrc_of_core K hK
                                        (le_trans (le_max_left _ _) hb) hbBase hsp2
                                        (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))))).2)
                                        (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))))).2)
                                        (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu)))))).2)
                                        (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))).2)
                                      obtain ⟨hcov_src_def, hgal_src_def⟩ :=
                                        hcov_def K bound hK (le_trans hst_h_base hbBase) a hsp_src hnz_src
                                      let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                                      have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                                      obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp2
                                      have hden2_pt : ∀ d ∈ den2, ∃ hd : M_dst.toF d ∈ R2, φ2 ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                                        fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hd)))).2
                                      have hden3_pt : ∀ d ∈ den3, ∃ hd : M_dst.toF d ∈ R2, φ2 ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                                        fun d hd => (hcore_pt d (List.mem_cons_of_mem _ (List.mem_append_right _ hd))).2
                                      have hcs := evalPolyInTower_sound hsp2 M_exp hM0 hsp_src hlen_v hvars_sp
                                        st.coverPoly hwf.cover_valid covD den2 hcov_ev
                                      obtain ⟨hcovD_R, hcov_R, hcov_mapK⟩ := hcs.2.2.2 hden2_pt hcov_src_def
                                      have hcov_frob : polyMapSubring φ2 (M_dst.polyToF covD) hcovD_R =
                                          (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).map
                                            (frobPowKHom K (engM.charP_K hK) M_exp) := by
                                        rw [hcov_mapK]; unfold polyMapSubring; rw [Polynomial.map_map]
                                        ext j; simp [Polynomial.coeff_map, frobPowHom_apply, frobPowKHom]
                                      obtain ⟨_, hdisc_R, hdisc_iff⟩ :=
                                        polyResultant_deriv_sep_iff φ2 hcovD_wf.1 hcovD_mon hcovD_deg hcovD_R
                                      have hcovD_sepK : (polyMapSubring φ2 (M_dst.polyToF covD) hcovD_R).Separable :=
                                        hdisc_iff.mp (hcore_pt disc (List.mem_cons_self ..)).2.choose_spec
                                      have hcov_src_sepK : (polyMapSubring φ_src (M_src.polyToF st.coverPoly) hcov_R).Separable := by
                                        rwa [hcov_frob, Polynomial.separable_map (frobPowKHom K (engM.charP_K hK) M_exp)] at hcovD_sepK
                                      refine ⟨⟨F_src, inferInstance, M_src, hwf.towerWF, R_src, φ_src, hsp_src,
                                        hnz_src, hcov_src_def, hgal_src_def, hcov_R, hcov_src_sepK⟩, ?_,
                                        ⟨R2, φ2, hsp2⟩,
                                        evalAncestorsNZ_sound_pt hsp2 ancestors hanc_wf
                                          (fun anc hanc => le_trans (hanc_h_base anc hanc) hbBase) hanc_ev
                                          (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))))).2)
                                          (fun u hu => (hcore_pt u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))))).2)⟩
                                      -- Equivalence of `Holds` via `galCover_pullback_holds`!
                                      obtain ⟨hlen_gals, hgals_s⟩ := evalPolyListInTower_sound hsp2 M_exp hM0 hsp_src
                                        hlen_v hvars_sp st.galElems hgal_pv galsD den3 hgal_ev
                                      have hgals_eq := hgals_s hden3_pt hgal_src_def
                                      have hgalsD_R : ∀ r : Fin st.galElems.length, ∀ j,
                                          (M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))).coeff j ∈ R2 :=
                                        fun r => (hgals_eq r).choose
                                      have hgals_R : ∀ r : Fin st.galElems.length, ∀ j,
                                          (M_src.polyToF st.galElems[r]).coeff j ∈ R_src :=
                                        fun r => (hgals_eq r).choose_spec.choose
                                      have hgals_frob : ∀ r : Fin st.galElems.length,
                                          polyMapSubring φ2 (M_dst.polyToF (galsD[r.val]'(hgalsD_len.symm ▸ r.isLt))) (hgalsD_R r) =
                                          (polyMapSubring φ_src (M_src.polyToF st.galElems[r]) (hgals_R r)).map
                                            (frobPowKHom K (engM.charP_K hK) M_exp) := by
                                        intro r
                                        have h1 := (hgals_eq r).choose_spec.choose_spec
                                        rw [h1]; ext j; simp [Polynomial.coeff_map, frobPowHom_apply, frobPowKHom]
                                      -- `α₁` is defined at `a` since `polyDenoms α₁ ⊆ sdDens ⊆ badSD ⊆ stMain.nonzeros`:
                                      have hα₁_def : ∀ c ∈ α₁, ElemDefinedAt engM hK B_dst a c := by
                                        intro c hc
                                        have hc_h : elemHeightTower eng.elemHeight c ≤ bound :=
                                          le_trans ((foldl_max_le _ α₁ 1).2 c hc)
                                            (le_trans ((foldl_max_le _ sd.roots 1).2 α₁ hα₁_mem) hroots_h)
                                        apply elemDefinedAt_of_elemDenoms hsp2 c (hα₁_v.1 c hc) hc_h
                                        intro d hd
                                        have hd_v := elemDenoms_valid hB_dst c (hα₁_v.1 c hc) d hd
                                        have hnz_b : (!K_dst.isZero d) = true := by
                                          have hz : (B_dst.field eng.K₀).isZero d = false :=
                                            Bool.eq_false_iff.mpr ((M_dst.isZero_iff hd_v.1).not.mpr hd_v.2)
                                          change (!((B_dst.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                                        have hd_mem : d ∈ badSD := List.mem_filter.mpr
                                          ⟨List.mem_cons_of_mem _ (List.mem_append_right _
                                            (List.mem_append_left _ (List.mem_append_left _
                                              (List.mem_append_left _ (List.mem_append_right _
                                                (List.mem_flatMap.mpr ⟨α₁, hα₁_mem, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)))))), hnz_b⟩
                                        exact (hnz2 d (List.mem_append_left _ hd_mem)).2
                                      have hα₁_R : ∀ j, (M_dst.polyToF α₁).coeff j ∈ R2 :=
                                        poly_mem_subring_of_defined hsp2 hα₁_def
                                      have hsd_gal_R : ∀ idx : Fin sd.galElems.length, ∀ j,
                                          (M_dst.polyToF sd.galElems[idx]).coeff j ∈ R2 := fun idx =>
                                        poly_mem_subring_of_defined hsp2 (hgal2 _ (List.getElem_mem idx.isLt))
                                      -- Pick a root `β : AlgebraicClosure K` of `sd.minpoly^{φ2}`:
                                      have hm_deg_Ω : ((polyMapSubring φ2 (M_dst.polyToF sd.minpoly) hm_R2).map
                                          (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
                                        rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
                                        intro h0
                                        have h0_nat := Polynomial.natDegree_eq_of_degree_eq_some h0
                                        obtain ⟨_, hnd_eq⟩ := polyMapSubring_monic φ2 hm_R2 hm_mon
                                        rw [hnd_eq] at h0_nat; exact hm_irred.natDegree_pos.ne' h0_nat
                                      obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hm_deg_Ω
                                      obtain ⟨i_sd, hi_R, hβ_frob, _, hmain_iff⟩ :=
                                        TowerStratum.holds_iff_at_root hstMain_wf hsp2 hnz2 hcov2 hgal2 hm_R2 hm_sep2 β hβ_root
                                      have hβ_frob' : β ^ Fintype.card K =
                                          ((polyMapSubring φ2 (M_dst.polyToF sd.galElems[i_sd]) (hsd_gal_R i_sd)).map
                                            (algebraMap K (AlgebraicClosure K))).eval β := by
                                        rwa [polyMapSubring_proof_irrel φ2 _ (hsd_gal_R i_sd) hi_R]
                                      have hpb_holds := galCover_pullback_holds hwf hB_dst hsp2 hsp_src
                                        hnz_src hcov_src_def hgal_src_def (engM.charP_K hK) M_exp
                                        covD hcovD_wf.1 hcovD_R hcov_R hcov_frob hcovD_sepK
                                        galsD hgalsD_len hgalsD_R hgals_R hgals_frob
                                        sd.minpoly hm_v hm_mon hm_irred hm_R2 sd.galElems hsd_gal_R
                                        α₁ hα₁_R hα₁_root ρ hρ_eq β hβ_root i_sd hβ_frob'
                                      change stMain.Holds engM hK a ↔ st.Holds engM hK a
                                      rw [hmain_iff, hpb_holds]
                                      change conD.getD i_sd.val false = true ↔ _
                                      rw [hconD_getD i_sd]
                                    · rw [concatWithH_mem] at hbad_in
                                      obtain ⟨p, hp_mem, hst'_in⟩ := hbad_in
                                      obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp_mem
                                      have hb' : max bound0 _ ≤ bound :=
                                        max_le (le_trans (le_max_left _ _) hb)
                                          (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                      exact ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).1 st' hst'_in hpt'
                                  · -- Covering for `stMain :: badStrats`
                                    intro ⟨R_dst, φ_dst, hsp_dst, hdef_dst⟩ hanc_pt hst_pt
                                    let allItems : List (s_dst.Elem α₀) :=
                                      discSD :: (sd.minpoly ++ sd.galElems.flatten ++ sd.roots.flatten ++
                                        coreNZ ++ covD ++ galsD.flatten)
                                    have hall_v : ∀ e ∈ allItems, M_dst.valid e := by
                                      intro e he
                                      rcases List.mem_cons.mp he with rfl | he'
                                      · exact hdiscSD_v
                                      · simp only [List.mem_append, List.mem_flatten] at he'
                                        rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                        · exact hm_v e h
                                        · exact (hsd_gal_v g hg).1 e hc
                                        · exact (hroots_v r hr).1 e hc
                                        · exact (hcoreNZ_v e h).1
                                        · exact hcovD_wf.1 e h
                                        · exact hgalD_wf.2.1 g hg e hc
                                    have hall_h : ∀ e ∈ allItems, elemHeightTower eng.elemHeight e ≤ bound := by
                                      intro e he
                                      rcases List.mem_cons.mp he with rfl | he'
                                      · exact hdiscSD_h
                                      · simp only [List.mem_append, List.mem_flatten] at he'
                                        rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                        · have hm_h : polyHeightTower eng.elemHeight sd.minpoly ≤ bound :=
                                            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le))
                                          exact le_trans ((foldl_max_le _ sd.minpoly 1).2 e h) hm_h
                                        · have hgs_h : polyListHeightTower eng.elemHeight sd.galElems ≤ bound :=
                                            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le)))
                                          exact le_trans ((foldl_max_le _ g 1).2 e hc) (le_trans ((foldl_max_le _ sd.galElems 1).2 g hg) hgs_h)
                                        · exact le_trans ((foldl_max_le _ r 1).2 e hc) (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)
                                        · dsimp only [towerStratumHeight, stMain] at hstM_h
                                          have h1 := le_trans (le_max_left _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h)
                                          exact le_trans ((foldl_max_le _ (badSD ++ coreNZ) _).2 e (List.mem_append_right _ h)) h1
                                        · exact le_trans ((foldl_max_le _ covD 1).2 e h) hcovD_h
                                        · exact le_trans ((foldl_max_le _ g 1).2 e hc) (le_trans ((foldl_max_le _ galsD 1).2 g hg) hgalsD_h)
                                    have hden_sub : ∀ d ∈ allItems.flatMap (elemDenoms eng.K₀ B_dst),
                                        d ∈ elemDenoms eng.K₀ B_dst discSD ++ sdDens := by
                                      intro d hd
                                      obtain ⟨e, he, hd'⟩ := List.mem_flatMap.mp hd
                                      rcases List.mem_cons.mp he with rfl | he'
                                      · exact List.mem_append_left _ hd'
                                      · apply List.mem_append_right
                                        simp only [List.mem_append, List.mem_flatten] at he'
                                        simp only [sdDens, List.mem_append, List.mem_flatMap, polyDenoms]
                                        rcases he' with ((((h | ⟨g, hg, hc⟩) | ⟨r, hr, hc⟩) | h) | h) | ⟨g, hg, hc⟩
                                        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e, h, hd'⟩))))
                                        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨g, hg, e, hc, hd'⟩))))
                                        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, e, hc, hd'⟩)))
                                        · exact Or.inl (Or.inl (Or.inr ⟨e, h, hd'⟩))
                                        · exact Or.inl (Or.inr ⟨e, h, hd'⟩)
                                        · exact Or.inr ⟨g, hg, e, hc, hd'⟩
                                    have hden_sup : ∀ d ∈ elemDenoms eng.K₀ B_dst discSD ++ sdDens,
                                        d ∈ allItems.flatMap (elemDenoms eng.K₀ B_dst) := by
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
                                    rcases list_defined_or_exists_bad_denom hsp_dst allItems hall_v hall_h with
                                      ⟨hall_def, hden_def⟩ | ⟨b, hb_f, _, _, hb_def, hb_R, hb_0⟩
                                    · -- All of `allItems` and their denominators are defined! Now check `φ_dst(discSD)`:
                                      have hdiscSD_def : ElemDefinedAt engM hK B_dst a discSD :=
                                        hall_def discSD (List.mem_cons_self ..)
                                      have hdiscSD_R : M_dst.toF discSD ∈ R_dst :=
                                        ElemDefinedAt.mem_subring hsp_dst hdiscSD_def
                                      by_cases hdiscSD_z : φ_dst ⟨M_dst.toF discSD, hdiscSD_R⟩ = 0
                                      · -- `discSD` vanishes at `a` → covered by `badStrats` at `b = discSD`!
                                        have hnz_b : (!K_dst.isZero discSD) = true := by
                                          have hz : (B_dst.field eng.K₀).isZero discSD = false :=
                                            Bool.eq_false_iff.mpr ((M_dst.isZero_iff hdiscSD_v).not.mpr hdiscSD_ne)
                                          change (!((B_dst.field eng.K₀).isZero discSD)) = true; rw [hz]; rfl
                                        have hmem_b : discSD ∈ badSD :=
                                          List.mem_filter.mpr ⟨List.mem_cons_self .., hnz_b⟩
                                        let fBad : s_dst.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                          let (hRecB, recBs) := restrictBaseTowerZero eng B_dst b'
                                          let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                            specializeStratumFuel eng df B'' (⟨s'', B'', nz''⟩ :: ancestors) st
                                          (max hRecB hSub, subStrats)
                                        have hp_mem : fBad discSD ∈ badSD.map fBad := List.mem_map.mpr ⟨discSD, hmem_b, rfl⟩
                                        have hb' : max bound0 _ ≤ bound :=
                                          max_le (le_trans (le_max_left _ _) hb)
                                            (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                        obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                          ((hbad_rec discSD hdiscSD_v hdiscSD_ne).2 K hK hb' a).2
                                            ⟨R_dst, φ_dst, hsp_dst, hdef_dst, hdiscSD_def, hdiscSD_R, hdiscSD_z⟩ hanc_pt hst_pt
                                        exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩
                                      · -- `φ_dst(discSD) ≠ 0` → `stMain.PointOn`!
                                        have hm_def : ∀ c ∈ sd.minpoly, ElemDefinedAt engM hK B_dst a c :=
                                          fun c hc => hall_def c (List.mem_cons_of_mem _ (by simp [hc]))
                                        have hgal_def : ∀ g ∈ sd.galElems, ∀ c ∈ g, ElemDefinedAt engM hK B_dst a c :=
                                          fun g hg c hc => hall_def c (List.mem_cons_of_mem _ (by simp; right; left; exact ⟨g, hg, hc⟩))
                                        have hm_R : ∀ j, (M_dst.polyToF sd.minpoly).coeff j ∈ R_dst :=
                                          poly_mem_subring_of_defined hsp_dst hm_def
                                        obtain ⟨_, hdiscSD_R', hdiscSD_iff⟩ :=
                                          polyResultant_deriv_sep_iff φ_dst hm_v hm_mon hm_irred.natDegree_pos hm_R
                                        have hm_sepK : (polyMapSubring φ_dst (M_dst.polyToF sd.minpoly) hm_R).Separable :=
                                          hdiscSD_iff.mp hdiscSD_z
                                        -- Also all of `coreNZ` are nonzero under `φ_dst`:
                                        obtain ⟨ancD', ancDens', hsome1, hancD_nz, hancDens_nz⟩ :=
                                          evalAncestorsNZ_defined_some hsp_dst ancestors hanc_wf hanc_pt
                                        rw [hanc_ev] at hsome1; rcases Option.some.inj hsome1 with ⟨rfl, rfl⟩
                                        obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz_pt, hcov_pt, hgal_pt, hcov_R2, hcov_sep2⟩ := hst_pt
                                        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
                                        cases hinst; cases hM
                                        let M_exp := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                                        have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, h0]
                                        obtain ⟨hlen_v, hvars_sp⟩ := varsForSrc_spec st.tower hsp_dst
                                        obtain ⟨nzD', den1', hsome2, hden1_nz⟩ := evalListInTower_defined_some hsp_dst M_exp hM0 hsp2
                                          hlen_v hvars_sp st.nonzeros hwf.nonzeros_valid (fun u hu => (hnz_pt u hu).1)
                                        rw [hnz_ev] at hsome2; rcases Option.some.inj hsome2 with ⟨rfl, rfl⟩
                                        obtain ⟨covD', den2', hsome3, hden2_nz⟩ := evalPolyInTower_defined_some hsp_dst M_exp hM0 hsp2
                                          hlen_v hvars_sp st.coverPoly hwf.cover_valid hcov_pt
                                        rw [hcov_ev] at hsome3; rcases Option.some.inj hsome3 with ⟨rfl, rfl⟩
                                        obtain ⟨galsD', den3', hsome4, hden3_nz⟩ := evalPolyListInTower_defined_some hsp_dst M_exp hM0 hsp2
                                          hlen_v hvars_sp st.galElems hgal_pv hgal_pt
                                        rw [hgal_ev] at hsome4; rcases Option.some.inj hsome4 with ⟨rfl, rfl⟩
                                        have hls_s := evalListInTower_sound hsp_dst M_exp hM0 hsp2 hlen_v hvars_sp
                                          st.nonzeros hwf.nonzeros_valid nzD den1 hnz_ev
                                        obtain ⟨hlen_nz, hnz_eq⟩ := hls_s.2.2
                                        have hnzD_nz : ∀ u ∈ nzD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0 := by
                                          intro u hu
                                          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                                          have hidx' : idx < st.nonzeros.length := hlen_nz ▸ hidx
                                          obtain ⟨hy_R, hx_R, heq⟩ := hnz_eq hden1_nz (fun c hc => (hnz_pt c hc).1) idx hidx'
                                          refine ⟨hy_R, fun h0 => ?_⟩
                                          rw [h0] at heq
                                          exact (hnz_pt _ (List.getElem_mem hidx')).2.choose_spec
                                            ((frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp heq.symm)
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
                                        obtain ⟨_, hdisc_R, hdisc_iff⟩ :=
                                          polyResultant_deriv_sep_iff φ_dst hcovD_wf.1 hcovD_mon hcovD_deg hcovD_R
                                        have hdisc_nz : ∃ hd : M_dst.toF disc ∈ R_dst, φ_dst ⟨M_dst.toF disc, hd⟩ ≠ 0 :=
                                          ⟨hdisc_R, hdisc_iff.mpr hcovD_sepK⟩
                                        refine ⟨stMain, List.mem_cons_self .., ⟨F_dst, inferInstance, M_dst, hB_dst, R_dst, φ_dst, hsp_dst, ?_, hm_def, hgal_def, hm_R, hm_sepK⟩, hdef_dst⟩
                                        intro u hu
                                        rcases List.mem_append.mp hu with h1 | h2
                                        · have h1' := (List.mem_filter.mp h1).1
                                          rcases List.mem_cons.mp h1' with rfl | h1''
                                          · exact ⟨hdiscSD_def, hdiscSD_R, hdiscSD_z⟩
                                          · exact hden_def u (hden_sup u h1'')
                                        · refine ⟨hall_def u (List.mem_cons_of_mem _ (by simp; right; right; right; left; exact h2)), ?_⟩
                                          rcases List.mem_cons.mp h2 with rfl | h2'
                                          · exact hdisc_nz
                                          · simp only [List.mem_append] at h2'
                                            rcases h2' with ((((h | h) | h) | h) | h) | h
                                            · exact hancD_nz u h
                                            · exact hancDens_nz u h
                                            · exact hnzD_nz u h
                                            · exact hden1_nz u h
                                            · exact hden2_nz u h
                                            · exact hden3_nz u h
                                    · -- Some denominator `b` of `allItems` vanishes at `a` → covered by `badStrats`!
                                      obtain ⟨hb_in, hb_nz_b⟩ := List.mem_filter.mp hb_f
                                      have hb_mem : b ∈ badSD :=
                                        List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (hden_sub b hb_in), hb_nz_b⟩
                                      let fBad : s_dst.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                                        let (hRecB, recBs) := restrictBaseTowerZero eng B_dst b'
                                        let (hSub, subStrats) := concatWithH <| recBs.map fun ⟨s'', B'', nz''⟩ =>
                                          specializeStratumFuel eng df B'' (⟨s'', B'', nz''⟩ :: ancestors) st
                                        (max hRecB hSub, subStrats)
                                      have hp_mem : fBad b ∈ badSD.map fBad := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                                      have hb' : max bound0 _ ≤ bound :=
                                        max_le (le_trans (le_max_left _ _) hb)
                                          (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                                      obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                                        ((hbad_rec b (hbadSD_v b hb_mem).1 (hbadSD_v b hb_mem).2).2 K hK hb' a).2
                                          ⟨R_dst, φ_dst, hsp_dst, hdef_dst, hb_def, hb_R, hb_0⟩ hanc_pt hst_pt
                                      exact ⟨st', List.mem_cons_of_mem _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩), hpt', hdef'⟩

/-- `restrictStratumZero` restricts a well-formed stratum `st` to the zero locus `e = 0`. -/
lemma restrictStratumZero_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} (st : TowerStratum α₀ n) {F : Type} [Field F]
    {M : CompFieldModel (st.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ st F M) (hcov_def : CoverDefinedOfNZ engM st)
    (e : st.shape.Elem α₀) (he_v : M.valid e) :
    let res := restrictStratumZero eng st e
    (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
      towerStratumHeight eng.elemHeight st' ≤ res.1 ∧
      (M.toF e ≠ 0 → st'.shape.dim < st.shape.dim)) ∧
    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      res.1 ≤ bound →
      ∀ (a : Fin n → K),
        (∀ st' ∈ res.2, st'.PointOn engM hK a →
          st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
          (∃ (R : Subring F) (φ : R →+* K), TowerSpec engM hK hwf.towerWF a R φ ∧
            (ElemDefinedAt engM hK st.tower a e → ∃ he : M.toF e ∈ R, φ ⟨M.toF e, he⟩ = 0))) ∧
        (st.PointOn engM hK a →
          TowerDefinedAt engM hK st.tower a →
          ElemDefinedAt engM hK st.tower a e →
          (∀ {R : Subring F} {φ : R →+* K}, TowerSpec engM hK hwf.towerWF a R φ →
            ∃ he : M.toF e ∈ R, φ ⟨M.toF e, he⟩ = 0) →
          ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  dsimp only [restrictStratumZero]
  have hrec_sp := restrictBaseTowerZero_spec engM n st.tower hwf.towerWF e he_v
  have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n st.tower hwf.towerWF e he_v
  have hbr_sp : ∀ (br : Σ s' : TowerShape n, BaseTower α₀ s' × List (s'.Elem α₀)),
      br ∈ (restrictBaseTowerZero eng st.tower e).2 →
      let sp := specializeStratum eng br.2.1 br.2.2 st
      (∀ st' ∈ sp.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
        towerStratumHeight eng.elemHeight st' ≤ sp.1 ∧
        (M.toF e ≠ 0 → st'.shape.dim < st.shape.dim)) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max (restrictBaseTowerZero eng st.tower e).1 sp.1 ≤ bound →
        ∀ (a : Fin n → K),
          (∀ st' ∈ sp.2, st'.PointOn engM hK a →
            st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
            (∃ (R : Subring F) (φ : R →+* K), TowerSpec engM hK hwf.towerWF a R φ ∧
              (ElemDefinedAt engM hK st.tower a e → ∃ he : M.toF e ∈ R, φ ⟨M.toF e, he⟩ = 0))) ∧
          (∀ {F' : Type} [Field F'] {M' : CompFieldModel (br.2.1.field eng.K₀) F'}
            (hB' : TowerWF M₀ br.2.1 F' M') (R' : Subring F') (φ' : R' →+* K),
            TowerSpec engM hK hB' a R' φ' →
            TowerDefinedAt engM hK br.2.1 a →
            (∀ u ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a u ∧
              ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
            st.PointOn engM hK a →
            ∃ st' ∈ sp.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
    intro br hbr_mem
    obtain ⟨_, hdim_lt, F', instF', M', hB', hnz'_wf⟩ := hrec_sp.1 br hbr_mem
    have hanc_wf : AncestorsWF M₀ [br] := fun a ha => by
      rw [List.mem_singleton.mp ha]; exact ⟨F', instF', M', hB', fun u hu => (hnz'_wf u hu).1⟩
    have hsubGen : ∀ {Ω : Type} [Field Ω]
        (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
        TowerGenSpec eng.charP ι₀ hB' a R' φ' →
        (∀ anc ∈ ([br] : List _),
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R_src : Subring F) (φ_src : R_src →+* Ω),
          TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src := by
      intro Ω _ hchar ι₀ a R' φ' hsp' hanc_nz
      obtain ⟨R_src, φ_src, hsp_src, _⟩ :=
        hrec_gen br hbr_mem hB' hchar hsp' (hanc_nz br (List.mem_singleton_self _) hsp')
      exact ⟨R_src, φ_src, hsp_src⟩
    have hsubPt : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        (restrictBaseTowerZero eng st.tower e).1 ≤ bound →
        ∀ {a : Fin n → K} {R' : Subring F'} {φ' : R' →+* K},
        TowerSpec engM hK hB' a R' φ' →
        (∀ anc ∈ ([br] : List _),
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* K},
            TowerSpec engM hK hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a u ∧
              ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R_src : Subring F) (φ_src : R_src →+* K),
          TowerSpec engM hK hwf.towerWF a R_src φ_src := by
      intro K _ _ bound hK hb a R' φ' hsp' hanc_nz
      obtain ⟨R_src, φ_src, hsp_src, _⟩ := (hrec_sp.2 K bound hK hb a).1 br hbr_mem hsp'
        (fun u hu => (hanc_nz br (List.mem_singleton_self _) hsp' u hu).2)
      exact ⟨R_src, φ_src, hsp_src⟩
    have hsf := specializeStratumFuel_spec engM hF₀_frob st hwf hcov_def
      (br.1.dim + 1) br.2.1 hB' [br] hanc_wf (Nat.lt_succ_self _)
      (restrictBaseTowerZero eng st.tower e).1 hsubGen hsubPt
    refine ⟨fun st' hst' => by
        obtain ⟨h1, h2, h3, h4⟩ := hsf.1 st' hst'
        exact ⟨h1, h2, h3, fun he_ne => Nat.lt_of_le_of_lt h4 (hdim_lt he_ne)⟩,
      fun K _ _ bound hK hb a => ⟨fun st' hst' hpt' => by
        obtain ⟨h1, h2, ⟨R', φ', hsp'⟩, hanc_all⟩ := (hsf.2 K hK hb a).1 st' hst' hpt'
        obtain ⟨R, φ, hsp, he0⟩ := (hrec_sp.2 K bound hK (le_trans (le_max_left _ _) hb) a).1 br hbr_mem hsp'
          (fun u hu => (hanc_all br (List.mem_singleton_self _) hsp' u hu).2)
        exact ⟨h1, h2, ⟨R, φ, hsp, he0⟩⟩, ?_⟩⟩
    intro F2 _ M2 hB2 R2 φ2 hsp2 hdef2 hnz2 hst_pt
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB2
    cases hinst; cases hM
    refine (hsf.2 K hK hb a).2 ⟨R2, φ2, hsp2, hdef2⟩ ?_ hst_pt
    intro anc hanc; rw [List.mem_singleton.mp hanc]
    exact ⟨F', instF', M', hB', R2, φ2, hsp2, hnz2⟩
  constructor
  · intro st' hst'
    rw [concatWithH_mem] at hst'
    obtain ⟨p, hp_mem, hst'_in⟩ := hst'
    obtain ⟨br, hbr_mem, rfl⟩ := List.mem_map.mp hp_mem
    obtain ⟨hwf', hcov', hh', hdim'⟩ := (hbr_sp br hbr_mem).1 st' hst'_in
    exact ⟨hwf', hcov', le_trans hh' (le_trans (concatWithH_height_le _ _ hp_mem) (le_max_right _ _)), hdim'⟩
  · intro K _ _ bound hK hb a
    constructor
    · intro st' hst' hpt'
      rw [concatWithH_mem] at hst'
      obtain ⟨p, hp_mem, hst'_in⟩ := hst'
      obtain ⟨br, hbr_mem, rfl⟩ := List.mem_map.mp hp_mem
      have hb' : max (restrictBaseTowerZero eng st.tower e).1 (specializeStratum eng br.2.1 br.2.2 st).1 ≤ bound :=
        max_le (le_trans (le_max_left _ _) hb)
          (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) hb))
      exact ((hbr_sp br hbr_mem).2 K hK hb' a).1 st' hst'_in hpt'
    · intro hst_pt hdef_st he_def he_zero
      have hst_pt0 := hst_pt
      obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, _⟩ := hst_pt0
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2
      cases hinst; cases hM
      have hrec_le : (restrictBaseTowerZero eng st.tower e).1 ≤ bound := le_trans (le_max_left _ _) hb
      obtain ⟨br, hbr_mem, F', instF', M', hB', R', φ', hsp', hdef', hnz'_pt⟩ :=
        (hrec_sp.2 K bound hK hrec_le a).2 hsp2 hdef_st he_def (he_zero hsp2)
      have hp_mem : specializeStratum eng br.2.1 br.2.2 st ∈
          (restrictBaseTowerZero eng st.tower e).2.map (fun b => specializeStratum eng b.2.1 b.2.2 st) :=
        List.mem_map.mpr ⟨br, hbr_mem, rfl⟩
      have hb' : max (restrictBaseTowerZero eng st.tower e).1 (specializeStratum eng br.2.1 br.2.2 st).1 ≤ bound :=
        max_le hrec_le (le_trans (concatWithH_height_le _ _ hp_mem) (le_trans (le_max_right _ _) hb))
      obtain ⟨st', hst'_in, hpt', hdef_st'⟩ :=
        ((hbr_sp br hbr_mem).2 K hK hb' a).2 hB' R' φ' hsp' hdef' hnz'_pt hst_pt
      exact ⟨st', concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩, hpt', hdef_st'⟩

end FODecide.FinFields
