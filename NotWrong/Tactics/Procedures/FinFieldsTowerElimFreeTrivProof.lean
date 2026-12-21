/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimAlgProof

/-!
# Free Existential Elimination — Trivial Cover (`FinFieldsTowerElimFreeTrivProof`)

Proves `elimExFree_triv_main_spec`: open-branch soundness, completeness, and covering for
`elimExTowerStratumFuel` on a `.free s', .free B'` stratum with trivial cover (`galElems.length ≤ 1`).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

private lemma polyTrim_mem_orig {α : Type} (K_c : CompField α) (p : Poly α) :
    ∀ c ∈ polyTrim K_c p, c ∈ p := by
  induction p with
  | nil => intro c hc; simp [polyTrim] at hc
  | cons a rest ih =>
      intro c hc
      dsimp only [polyTrim] at hc
      split_ifs at hc with h
      · simp at hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih c hc')

private lemma polyTrim_idem' {α : Type} (K_c : CompField α) (p : Poly α) :
    polyTrim K_c (polyTrim K_c p) = polyTrim K_c p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [polyTrim]
      cases h : ((polyTrim K_c rest).isEmpty && K_c.isZero a)
      · simp only [Bool.false_eq_true, ↓reduceIte, polyTrim, ih, h]
      · simp only [↓reduceIte, polyTrim]

private lemma polyDeg_eq_natDegree {α : Type} {K_c : CompField α} {F : Type*} [Field F]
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

private lemma polyMapSubring_natDegree_le {F K : Type*} [Field F] [Field K]
    {R : Subring F} (φ : R →+* K) (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) :
    (polyMapSubring φ p hp).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [polyMapSubring_coeff]
  have hsub : (⟨p.coeff n, hp n⟩ : R) = 0 := Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hn)
  rw [hsub, map_zero]

private lemma polyMapSubring_ne_zero_of_lc {F K : Type*} [Field F] [Field K]
    {R : Subring F} (φ : R →+* K) (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R)
    (hlc : φ ⟨p.leadingCoeff, hp p.natDegree⟩ ≠ 0) :
    polyMapSubring φ p hp ≠ 0 := by
  intro h0
  apply hlc
  have := congrArg (fun q : Polynomial K => q.coeff p.natDegree) h0
  rw [polyMapSubring_coeff, Polynomial.coeff_zero] at this
  exact this

private lemma separable_of_monic_natDegree_one {K : Type*} [Field K]
    {p : Polynomial K} (hmon : p.Monic) (hdeg : p.natDegree = 1) :
    p.Separable := by
  have hp_eq : p = Polynomial.X - Polynomial.C (-p.coeff 0) := by
    ext n
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1
        have hlc := hmon.leadingCoeff
        rw [Polynomial.leadingCoeff, hdeg] at hlc
        simp [hlc]
      · have hgt : 1 < n := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X, Polynomial.coeff_C, h0, h1, Ne.symm h1]
  rw [hp_eq]
  exact Polynomial.separable_X_sub_C

/-- **Open-branch correctness of `elimExTowerStratumFuel` on a `.free` stratum with trivial cover**
(`galElems.length ≤ 1`): when all `badLCs` are nonzero at `a : Fin n → K` and `degSum + 1 ≤ bound`,
`∃ x₀ : K, st.PointOn (Fin.cons x₀ a) ∧ st.Holds (Fin.cons x₀ a)` holds iff `stMain.Holds a` (which
is `true`), by the polynomial root-count bound (`degSum < |K|`). -/
theorem elimExFree_triv_main_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'}
    {nonzeros : List (RatFuncPoly (s'.Elem α₀))}
    {coverPoly : Poly (RatFuncPoly (s'.Elem α₀))}
    {galElems : List (Poly (RatFuncPoly (s'.Elem α₀)))}
    {con : List Bool}
    {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
    (hB' : TowerWF M₀ B' F' M')
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con)
      (RatFunc F') (ratFuncModel M'))
    (hcov_def : CoverDefinedOfNZ engM
      (TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con))
    (hcon_any : con.any id = true)
    (htriv : galElems.length ≤ 1) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
    let K' := B'.field eng.K₀
    let nzDens := nonzeros.flatMap fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den
    let badLCs := (nonzeros.flatMap (fun u => [polyLC K' u.num, polyLC K' u.den]) ++ nzDens ++
      towerDenoms eng.K₀ B').filter fun c => !K'.isZero c
    let degSum := nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0
    let stMain : TowerStratum α₀ n := trivialTowerStratum eng.K₀ B' badLCs true
    let hM := max (degSum + 1) (towerStratumHeight eng.elemHeight st)
    TowerStratumWFAt M₀ stMain F' M' ∧
    CoverDefinedOfNZ engM stMain ∧
    (∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros) ∧
    (∀ b ∈ badLCs, M'.valid b ∧ M'.toF b ≠ 0) ∧
    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      hM ≤ bound → ∀ (a : Fin n → K),
        (stMain.PointOn engM hK a →
          (stMain.Holds engM hK a ↔
            ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧ st.Holds engM hK (Fin.cons x₀ a))) ∧
        (∀ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) →
          TowerDefinedAt engM hK (.free B') (Fin.cons x₀ a) →
          ∀ {R' : Subring F'} {φ' : R' →+* K}, TowerSpec engM hK hB' a R' φ' →
            (∀ b ∈ badLCs, ElemDefinedAt engM hK B' a b →
              ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0) →
            stMain.PointOn engM hK a)) := by
  let st : TowerStratum α₀ (n + 1) :=
    TowerStratum.mk (.free s') (.free B') nonzeros coverPoly galElems con
  let K' := B'.field eng.K₀
  let nzDens := nonzeros.flatMap fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den
  let badLCs := (nonzeros.flatMap (fun u => [polyLC K' u.num, polyLC K' u.den]) ++ nzDens ++
    towerDenoms eng.K₀ B').filter fun c => !K'.isZero c
  let degSum := nonzeros.foldl (fun acc u => acc + polyDeg K' u.num + polyDeg K' u.den) 0
  let stMain : TowerStratum α₀ n := trivialTowerStratum eng.K₀ B' badLCs true
  let hM := max (degSum + 1) (towerStratumHeight eng.elemHeight st)
  -- Helper: each `u ∈ nonzeros` has `u.num` and `u.den` valid and nonzero in `F'[X]`:
  have hnz_poly : ∀ u ∈ nonzeros,
      M'.PolyValid u.num ∧ M'.polyToF u.num ≠ 0 ∧ M'.PolyValid u.den ∧ M'.polyToF u.den ≠ 0 := by
    intro u hu
    have hv := hwf.nonzeros_valid u hu
    have hne := hwf.nonzeros_ne_zero u hu
    refine ⟨hv.1, ?_, hv.2.1, hv.2.2⟩
    intro h0
    apply hne
    change polyToRF F' (M'.polyToF u.num) / polyToRF F' (M'.polyToF u.den) = 0
    rw [h0, map_zero, zero_div]
  -- Every `b ∈ badLCs` is valid and nonzero in `M'`:
  have hbad_v : ∀ b ∈ badLCs, M'.valid b ∧ M'.toF b ≠ 0 := by
    intro b hb
    obtain ⟨hb1, hb_nz⟩ := List.mem_filter.mp hb
    have hbv : M'.valid b := by
      simp only [List.mem_append, List.mem_flatMap, nzDens, polyDenoms] at hb1
      rcases hb1 with (⟨u, hu, hlc⟩ | ⟨u, hu, hden⟩) | htd
      · obtain ⟨hnum_v, hnum_nz, hden_v, hden_nz⟩ := hnz_poly u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
        rcases hlc with rfl | rfl
        · have := polyLC_toF M' hnum_v hnum_nz
          simpa [polyLC, polyTrim_idem'] using this.1
        · have := polyLC_toF M' hden_v hden_nz
          simpa [polyLC, polyTrim_idem'] using this.1
      · obtain ⟨hnum_v, _, hden_v, _⟩ := hnz_poly u hu
        rcases hden with ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩
        · exact (elemDenoms_valid hB' c (hnum_v c hc) b hd).1
        · exact (elemDenoms_valid hB' c (hden_v c hc) b hd).1
      · exact (towerDenoms_valid hB' b htd).1
    refine ⟨hbv, ?_⟩
    have hfalse : K'.isZero b = false := by
      have h1 : (!K'.isZero b) = true := hb_nz
      cases h : K'.isZero b <;> simp_all
    exact (M'.isZero_iff hbv).not.mp (by rw [hfalse]; exact Bool.false_ne_true)
  have htd_in : ∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros := by
    intro d hd
    have hdv := towerDenoms_valid hB' d hd
    have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
    exact List.mem_filter.mpr ⟨List.mem_append_right _ hd,
      by change (!K'.isZero d) = true; rw [hz]; rfl⟩
  have hstMain_wf : TowerStratumWFAt M₀ stMain F' M' :=
    trivialTowerStratum_wf hB' (fun b hb => (hbad_v b hb).1) (fun b hb => (hbad_v b hb).2) true
  have hstMain_cov : CoverDefinedOfNZ engM stMain :=
    trivialTowerStratum_coverDefinedOfNZ engM B' badLCs true
  refine ⟨hstMain_wf, hstMain_cov, htd_in, hbad_v, ?_⟩
  intro K _ _ bound hK hbound a
  have hdeg_le : degSum + 1 ≤ bound := le_trans (le_max_left _ _) hbound
  have hst_h : towerStratumHeight eng.elemHeight st ≤ bound := le_trans (le_max_right _ _) hbound
  have hnz_h : ∀ u ∈ nonzeros,
      (∀ c ∈ u.num, elemHeightTower eng.elemHeight c ≤ bound) ∧
      (∀ c ∈ u.den, elemHeightTower eng.elemHeight c ≤ bound) := by
    intro u hu
    have h1 : elemHeightTower (s := .free s') eng.elemHeight u ≤ bound := by
      dsimp only [towerStratumHeight, st] at hst_h
      have hfold1 := (foldl_max_le (fun g => polyHeightTower (s := .free s') eng.elemHeight g) galElems
        (max (List.foldl (fun acc u => max acc (elemHeightTower (s := .free s') eng.elemHeight u))
                (towerHeight eng.elemHeight B'.free) nonzeros)
             (polyHeightTower (s := .free s') eng.elemHeight coverPoly))).1
      have hfold2 := (foldl_max_le (fun x => elemHeightTower (s := .free s') eng.elemHeight x) nonzeros
        (towerHeight eng.elemHeight B'.free)).2 u hu
      exact le_trans hfold2 (le_trans (le_max_left _ _) (le_trans hfold1 hst_h))
    dsimp only [elemHeightTower] at h1
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · exact le_trans ((foldl_max_le _ u.num 1).2 c hc) (le_trans (foldl_max_le _ u.den _).1 h1)
    · exact le_trans ((foldl_max_le _ u.den _).2 c hc) h1
  have hcov_deg1 : ((ratFuncModel M').polyToF coverPoly).natDegree = 1 := by
    have hpos : 0 < ((ratFuncModel M').polyToF coverPoly).natDegree := hwf.cover_irred.natDegree_pos
    have hlen : galElems.length = ((ratFuncModel M').polyToF coverPoly).natDegree := hwf.gal_length
    omega
  constructor
  · -- Soundness & completeness on `stMain.PointOn`:
    intro hptMain
    rw [trivialTowerStratum_holds_iff hB' (fun b hb => (hbad_v b hb).1) (fun b hb => (hbad_v b hb).2) true hptMain]
    simp only [true_iff]
    obtain ⟨F1, inst1, M1, hB1, R1, φ1, hsp1, hnz1, _, _, _, _⟩ := hptMain
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB1
    cases hinst; cases hM
    -- Helper: every `c` in `u.num` or `u.den` (`u ∈ nonzeros`) is defined and in `R1`:
    have hdef_of_denoms : ∀ (e : s'.Elem α₀), M'.valid e → elemHeightTower eng.elemHeight e ≤ bound →
        (∀ d ∈ elemDenoms eng.K₀ B' e, d ∈ badLCs) → ElemDefinedAt engM hK B' a e := by
      intro e he hh hd_in
      rcases elemDefinedAt_or_exists_denom_zero hsp1 e he hh with hdef | ⟨d, hd, _, _, hd_0⟩
      · exact hdef
      · obtain ⟨_, hd_ne⟩ := (hnz1 d (hd_in d hd)).2
        exact absurd hd_0 hd_ne
    have hnum_R : ∀ u ∈ nonzeros, ∀ j, (M'.polyToF u.num).coeff j ∈ R1 := by
      intro u hu
      obtain ⟨hnum_v, _, _, _⟩ := hnz_poly u hu
      have hnum_def : ∀ c ∈ u.num, ElemDefinedAt engM hK B' a c := fun c hc =>
        hdef_of_denoms c (hnum_v c hc) ((hnz_h u hu).1 c hc)
          fun d hd => by
            have hdv := elemDenoms_valid hB' c (hnum_v c hc) d hd
            have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
            exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩)),
              by change (!K'.isZero d) = true; rw [hz]; rfl⟩
      exact poly_mem_subring_of_defined hsp1 hnum_def
    have hden_R : ∀ u ∈ nonzeros, ∀ j, (M'.polyToF u.den).coeff j ∈ R1 := by
      intro u hu
      obtain ⟨_, _, hden_v, _⟩ := hnz_poly u hu
      have hden_def : ∀ c ∈ u.den, ElemDefinedAt engM hK B' a c := fun c hc =>
        hdef_of_denoms c (hden_v c hc) ((hnz_h u hu).2 c hc)
          fun d hd => by
            have hdv := elemDenoms_valid hB' c (hden_v c hc) d hd
            have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
            exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩)),
              by change (!K'.isZero d) = true; rw [hz]; rfl⟩
      exact poly_mem_subring_of_defined hsp1 hden_def
    -- Each `(u.num)^φ1` and `(u.den)^φ1` is nonzero in `K[X]` of degree ≤ `polyDeg K'`:
    have hnum_ne : ∀ u (hu : u ∈ nonzeros), polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) ≠ 0 := by
      intro u hu
      obtain ⟨hnum_v, hnum_nz, _, _⟩ := hnz_poly u hu
      apply polyMapSubring_ne_zero_of_lc
      have hlc := polyLC_toF M' hnum_v hnum_nz
      have hlc_eq : polyLC K' (polyTrim K' u.num) = polyLC K' u.num := by
        simp only [polyLC, polyTrim_idem']
      rw [hlc_eq] at hlc
      have hlc_in : polyLC K' u.num ∈ badLCs := by
        have hz : K'.isZero (polyLC K' u.num) = false :=
          Bool.eq_false_iff.mpr ((M'.isZero_iff hlc.1).not.mpr (by rw [hlc.2]; exact Polynomial.leadingCoeff_ne_zero.mpr hnum_nz))
        exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self ..⟩)),
          by change (!K'.isZero (polyLC K' u.num)) = true; rw [hz]; rfl⟩
      obtain ⟨hb, hne⟩ := (hnz1 (polyLC K' u.num) hlc_in).2
      have hsub : (⟨(M'.polyToF u.num).leadingCoeff, hnum_R u hu (M'.polyToF u.num).natDegree⟩ : R1) =
          ⟨M'.toF (polyLC K' u.num), hb⟩ := Subtype.ext hlc.2.symm
      rw [hsub]; exact hne
    have hden_ne : ∀ u (hu : u ∈ nonzeros), polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu) ≠ 0 := by
      intro u hu
      obtain ⟨_, _, hden_v, hden_nz⟩ := hnz_poly u hu
      apply polyMapSubring_ne_zero_of_lc
      have hlc := polyLC_toF M' hden_v hden_nz
      have hlc_eq : polyLC K' (polyTrim K' u.den) = polyLC K' u.den := by
        simp only [polyLC, polyTrim_idem']
      rw [hlc_eq] at hlc
      have hlc_in : polyLC K' u.den ∈ badLCs := by
        have hz : K'.isZero (polyLC K' u.den) = false :=
          Bool.eq_false_iff.mpr ((M'.isZero_iff hlc.1).not.mpr (by rw [hlc.2]; exact Polynomial.leadingCoeff_ne_zero.mpr hden_nz))
        exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)),
          by change (!K'.isZero (polyLC K' u.den)) = true; rw [hz]; rfl⟩
      obtain ⟨hb, hne⟩ := (hnz1 (polyLC K' u.den) hlc_in).2
      have hsub : (⟨(M'.polyToF u.den).leadingCoeff, hden_R u hu (M'.polyToF u.den).natDegree⟩ : R1) =
          ⟨M'.toF (polyLC K' u.den), hb⟩ := Subtype.ext hlc.2.symm
      rw [hsub]; exact hne
    -- Product of all `(u.num)^φ1 * (u.den)^φ1` is nonzero of degree ≤ `degSum`:
    let P_nz : Polynomial K :=
      (nonzeros.attach.map fun ⟨u, hu⟩ =>
        polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) *
        polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu)).prod
    have hP_ne : P_nz ≠ 0 := by
      intro h0
      obtain ⟨x, _, hq0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      exact mul_ne_zero (hnum_ne x.1 x.2) (hden_ne x.1 x.2) hq0
    have hP_deg : P_nz.natDegree ≤ degSum := by
      have hgen : ∀ (us : List (RatFuncPoly (s'.Elem α₀))) (hus : ∀ u ∈ us, u ∈ nonzeros) (acc : ℕ),
          ((us.attach.map fun x =>
            polyMapSubring φ1 (M'.polyToF x.1.num) (hnum_R x.1 (hus x.1 x.2)) *
            polyMapSubring φ1 (M'.polyToF x.1.den) (hden_R x.1 (hus x.1 x.2))).prod).natDegree + acc ≤
          us.foldl (fun a u => a + polyDeg K' u.num + polyDeg K' u.den) acc := by
        intro us
        induction us with
        | nil =>
            intro _ acc
            change (1 : Polynomial K).natDegree + acc ≤ acc
            simp
        | cons u rest ih =>
            intro hus acc
            have hu : u ∈ nonzeros := hus u (List.mem_cons_self ..)
            have hrest : ∀ v ∈ rest, v ∈ nonzeros := fun v hv => hus v (List.mem_cons_of_mem _ hv)
            obtain ⟨hnum_v, hnum_nz, hden_v, hden_nz⟩ := hnz_poly u hu
            have hd1 : (polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) *
                polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu)).natDegree ≤
                polyDeg K' u.num + polyDeg K' u.den := by
              rw [polyDeg_eq_natDegree M' hnum_v hnum_nz, polyDeg_eq_natDegree M' hden_v hden_nz]
              exact le_trans (Polynomial.natDegree_mul_le)
                (Nat.add_le_add (polyMapSubring_natDegree_le _ _ _) (polyMapSubring_natDegree_le _ _ _))
            have hprod_eq : ((u :: rest).attach.map fun x =>
                polyMapSubring φ1 (M'.polyToF x.1.num) (hnum_R x.1 (hus x.1 x.2)) *
                polyMapSubring φ1 (M'.polyToF x.1.den) (hden_R x.1 (hus x.1 x.2))).prod =
                (polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) *
                  polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu)) *
                (rest.attach.map fun x =>
                  polyMapSubring φ1 (M'.polyToF x.1.num) (hnum_R x.1 (hrest x.1 x.2)) *
                  polyMapSubring φ1 (M'.polyToF x.1.den) (hden_R x.1 (hrest x.1 x.2))).prod := by
              simp only [List.attach_cons, List.map_cons, List.map_map, List.prod_cons]; rfl
            rw [hprod_eq]
            have hstep := ih hrest (acc + polyDeg K' u.num + polyDeg K' u.den)
            have hmul_le := Polynomial.natDegree_mul_le (p := polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) *
              polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu))
              (q := (rest.attach.map fun x =>
                polyMapSubring φ1 (M'.polyToF x.1.num) (hnum_R x.1 (hrest x.1 x.2)) *
                polyMapSubring φ1 (M'.polyToF x.1.den) (hden_R x.1 (hrest x.1 x.2))).prod)
            dsimp only [List.foldl]
            omega
      have := hgen nonzeros (fun _ h => h) 0
      simpa only [Nat.add_zero] using this
    -- Since `degSum < Fintype.card K`, there exists `x₀ : K` with `P_nz.eval x₀ ≠ 0`:
    classical
    have hcard_lt : P_nz.roots.toFinset.card < Fintype.card K := by
      have h1 : P_nz.roots.toFinset.card ≤ P_nz.roots.card := Multiset.toFinset_card_le _
      have h2 : P_nz.roots.card ≤ P_nz.natDegree := Polynomial.card_roots' P_nz
      have h3 : bound < Fintype.card K := engM.card_gt_bound hK
      omega
    have hex_x₀ : ∃ x₀ : K, P_nz.eval x₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hsub : (Finset.univ : Finset K) ⊆ P_nz.roots.toFinset := by
        intro x _
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hall x))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨x₀, hx₀⟩ := hex_x₀
    have hux₀ : ∀ u (hu : u ∈ nonzeros),
        (polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu)).eval x₀ ≠ 0 ∧
        (polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu)).eval x₀ ≠ 0 := by
      intro u hu
      have hmem : polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) *
          polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu) ∈
          nonzeros.attach.map fun ⟨v, hv⟩ =>
            polyMapSubring φ1 (M'.polyToF v.num) (hnum_R v hv) *
            polyMapSubring φ1 (M'.polyToF v.den) (hden_R v hv) :=
        List.mem_map.mpr ⟨⟨u, hu⟩, List.mem_attach _ _, rfl⟩
      have hev_prod := Polynomial.eval_list_prod (x := x₀)
        (nonzeros.attach.map fun ⟨v, hv⟩ =>
          polyMapSubring φ1 (M'.polyToF v.num) (hnum_R v hv) *
          polyMapSubring φ1 (M'.polyToF v.den) (hden_R v hv))
      have hne_mul : (polyMapSubring φ1 (M'.polyToF u.num) (hnum_R u hu) *
          polyMapSubring φ1 (M'.polyToF u.den) (hden_R u hu)).eval x₀ ≠ 0 := by
        intro h0
        apply hx₀
        rw [hev_prod]
        exact List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, h0⟩)
      rw [Polynomial.eval_mul] at hne_mul
      exact ⟨left_ne_zero_of_mul hne_mul, right_ne_zero_of_mul hne_mul⟩
    -- Construct `TowerSpec` for `.free B'` at `Fin.cons x₀ a` and `st.PointOn` + `st.Holds`!
    have hsp_free : TowerSpec engM hK (.free hB') (Fin.cons x₀ a)
        (ratFuncSpecSubring φ1 x₀) (ratFuncSpecHom φ1 x₀) :=
      TowerSpec.free hsp1
    have hnz_free : ∀ u ∈ st.nonzeros,
        ElemDefinedAt engM hK (.free B') (Fin.cons x₀ a) u ∧
        ∃ hu : (ratFuncModel M').toF u ∈ ratFuncSpecSubring φ1 x₀,
          ratFuncSpecHom φ1 x₀ ⟨(ratFuncModel M').toF u, hu⟩ ≠ 0 := by
      intro u hu
      obtain ⟨hnum_ev, hden_ev⟩ := hux₀ u hu
      obtain ⟨hnum_v, _, hden_v, _⟩ := hnz_poly u hu
      have hnum_def : ∀ c ∈ u.num, ElemDefinedAt engM hK B' a c := fun c hc =>
        hdef_of_denoms c (hnum_v c hc) ((hnz_h u hu).1 c hc)
          fun d hd => by
            have hdv := elemDenoms_valid hB' c (hnum_v c hc) d hd
            have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
            exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩)),
              by change (!K'.isZero d) = true; rw [hz]; rfl⟩
      have hden_def : ∀ c ∈ u.den, ElemDefinedAt engM hK B' a c := fun c hc =>
        hdef_of_denoms c (hden_v c hc) ((hnz_h u hu).2 c hc)
          fun d hd => by
            have hdv := elemDenoms_valid hB' c (hden_v c hc) d hd
            have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
            exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩)),
              by change (!K'.isZero d) = true; rw [hz]; rfl⟩
      obtain ⟨hmem_u, hval_u⟩ := ratFuncSpecHom_div φ1 x₀ (hnum_R u hu) (hden_R u hu) hden_ev
      refine ⟨⟨hnum_def, hden_def, fun F2 _ M2 hB2 R2 φ2 hsp2 => ?_⟩, hmem_u, ?_⟩
      · obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB2
        cases hinst; cases hM
        have hsp2' : TowerSpec engM hK hB' a R2 φ2 := hsp2
        obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp1 hsp2'
        cases hφ
        exact ⟨hden_R u hu, hden_ev⟩
      · change ratFuncSpecHom φ1 x₀ ⟨polyToRF F' (M'.polyToF u.num) / polyToRF F' (M'.polyToF u.den), hmem_u⟩ ≠ 0
        rw [hval_u]
        exact div_ne_zero hnum_ev hden_ev
    obtain ⟨hpt_st, hholds_iff⟩ := isTrivialTowerCover_holds_iff hwf hcov_def hst_h
      (by dsimp only [isTrivialTowerCover]; exact decide_eq_true htriv) hsp_free hnz_free
    refine ⟨x₀, hpt_st, hholds_iff.mpr ?_⟩
    have hcon_len : con.length = 1 := by
      have h1 : con.length = galElems.length := hwf.con_length
      have h2 : galElems.length = ((ratFuncModel M').polyToF coverPoly).natDegree := hwf.gal_length
      omega
    cases hc : con with
    | nil => rw [hc] at hcon_len; simp at hcon_len
    | cons b tl =>
        rw [hc] at hcon_len hcon_any
        cases tl with
        | cons _ _ => simp at hcon_len
        | nil => simpa using hcon_any
  · -- Covering on `stMain`:
    intro x₀ hpt_st hdef_free R' φ' hsp' hbad_nz
    have hdef_B' : TowerDefinedAt engM hK B' a := hdef_free
    have hdef_of_denoms : ∀ (e : s'.Elem α₀), M'.valid e → elemHeightTower eng.elemHeight e ≤ bound →
        (∀ d ∈ elemDenoms eng.K₀ B' e, d ∈ badLCs) → ElemDefinedAt engM hK B' a e := by
      intro e he hh hd_in
      rcases elemDefinedAt_or_exists_denom_zero hsp' e he hh with hdef | ⟨d, hd, hd_def, _, hd_0⟩
      · exact hdef
      · obtain ⟨_, hd_ne⟩ := hbad_nz d (hd_in d hd) hd_def
        exact absurd hd_0 hd_ne
    have hnum_def : ∀ u ∈ nonzeros, ∀ c ∈ u.num, ElemDefinedAt engM hK B' a c := fun u hu c hc =>
      hdef_of_denoms c ((hnz_poly u hu).1 c hc) ((hnz_h u hu).1 c hc)
        fun d hd => by
          have hdv := elemDenoms_valid hB' c ((hnz_poly u hu).1 c hc) d hd
          have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩)),
            by change (!K'.isZero d) = true; rw [hz]; rfl⟩
    have hden_def : ∀ u ∈ nonzeros, ∀ c ∈ u.den, ElemDefinedAt engM hK B' a c := fun u hu c hc =>
      hdef_of_denoms c ((hnz_poly u hu).2.2.1 c hc) ((hnz_h u hu).2 c hc)
        fun d hd => by
          have hdv := elemDenoms_valid hB' c ((hnz_poly u hu).2.2.1 c hc) d hd
          have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨u, hu, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩)),
            by change (!K'.isZero d) = true; rw [hz]; rfl⟩
    have hnz_pt : ∀ b ∈ badLCs,
        ElemDefinedAt engM hK B' a b ∧ ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0 := by
      intro b hb
      have hb_def : ElemDefinedAt engM hK B' a b := by
        have hb1 := (List.mem_filter.mp hb).1
        simp only [List.mem_append, List.mem_flatMap, nzDens, polyDenoms] at hb1
        rcases hb1 with (⟨u, hu, hlc⟩ | ⟨u, hu, hden⟩) | htd
        · obtain ⟨hnum_v, hnum_nz, hden_v, hden_nz⟩ := hnz_poly u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
          rcases hlc with rfl | rfl
          · have hmem : polyLC K' u.num ∈ u.num := by
              have h1 := polyLC_mem_polyTrim M' hnum_v hnum_nz
              have h2 := polyTrim_mem_orig K' u.num _ h1
              simpa [polyLC, polyTrim_idem'] using h2
            exact hnum_def u hu _ hmem
          · have hmem : polyLC K' u.den ∈ u.den := by
              have h1 := polyLC_mem_polyTrim M' hden_v hden_nz
              have h2 := polyTrim_mem_orig K' u.den _ h1
              simpa [polyLC, polyTrim_idem'] using h2
            exact hden_def u hu _ hmem
        · obtain ⟨hnum_v, _, hden_v, _⟩ := hnz_poly u hu
          rcases hden with ⟨c, hc, hd⟩ | ⟨c, hc, hd⟩
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hnum_v c hc) (hnum_def u hu c hc) b hd).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hden_v c hc) (hden_def u hu c hc) b hd).1
        · exact towerDenoms_defined_of_towerDefinedAt hsp' hdef_B' b htd
      exact ⟨hb_def, hbad_nz b hb hb_def⟩
    obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp'
    have hcov_pt : ∀ c ∈ stMain.coverPoly, ElemDefinedAt engM hK B' a c := by
      intro c hc
      change c ∈ [(B'.field eng.K₀).zero, (B'.field eng.K₀).one] at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h0_def
      · rw [List.mem_singleton.mp hc']; exact h1_def
    have hgal_pt : ∀ g ∈ stMain.galElems, ∀ c ∈ g, ElemDefinedAt engM hK B' a c := by
      intro g hg c hc
      change g ∈ ([[]] : List (Poly (s'.Elem α₀))) at hg
      rw [List.mem_singleton.mp hg] at hc
      cases hc
    have hm_R' : ∀ j, (M'.polyToF [K'.zero, K'.one]).coeff j ∈ R' := poly_mem_subring_of_defined hsp' hcov_pt
    have hm_sep' : (polyMapSubring φ' (M'.polyToF [K'.zero, K'.one]) hm_R').Separable := by
      have hX : M'.polyToF [K'.zero, K'.one] = Polynomial.X := by
        change M'.polyToF [(B'.field eng.K₀).zero, (B'.field eng.K₀).one] = Polynomial.X
        simp [CompFieldModel.polyToF, M'.toF_zero, M'.toF_one]
      have hmapX : polyMapSubring φ' (M'.polyToF [K'.zero, K'.one]) hm_R' = Polynomial.X := by
        ext j
        rw [polyMapSubring_coeff, Polynomial.coeff_X]
        have hc : (M'.polyToF [K'.zero, K'.one]).coeff j = (if 1 = j then 1 else 0) := by
          rw [hX, Polynomial.coeff_X]
        split_ifs with hj
        · have hsub : (⟨(M'.polyToF [K'.zero, K'.one]).coeff j, hm_R' j⟩ : R') = 1 :=
            Subtype.ext (by simp [hc, hj])
          rw [hsub, map_one]
        · have hsub : (⟨(M'.polyToF [K'.zero, K'.one]).coeff j, hm_R' j⟩ : R') = 0 :=
            Subtype.ext (by simp [hc, hj])
          rw [hsub, map_zero]
      rw [hmapX]
      exact Polynomial.separable_X
    exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz_pt, hcov_pt, hgal_pt, hm_R', hm_sep'⟩

end FODecide.FinFields
