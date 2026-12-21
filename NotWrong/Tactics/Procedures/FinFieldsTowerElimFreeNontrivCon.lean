/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimFreeNontrivSetup

/-!
# Free Existential Elimination — Nontrivial Cover `con'` & WF (`FinFieldsTowerElimFreeNontrivCon`)

Proves the algebraic characterization of `con'` and well-formedness (`TowerStratumWFAt`,
`CoverDefinedOfNZ`, `towerDenoms`, `badList` validity) for `stMain` in the `.free` nontrivial
branch of `elimExTowerStratumFuel`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

private lemma galEquiv_comp_root {E : Type*} [Field E] {m : Polynomial E}
    [Fact (Irreducible m)] (hm_mon : m.Monic)
    (σ τ : AdjoinRoot m ≃ₐ[E] AdjoinRoot m) (p q : Polynomial E)
    (hp : σ (AdjoinRoot.root m) = AdjoinRoot.mk m p)
    (hq : τ (AdjoinRoot.root m) = AdjoinRoot.mk m q) :
    (σ * τ) (AdjoinRoot.root m) = AdjoinRoot.mk m (q.comp p) := by
  change σ (τ (AdjoinRoot.root m)) = _
  rw [hq]
  have h1 : ∀ r : Polynomial E, σ (AdjoinRoot.mk m r) = AdjoinRoot.mk m (r.comp p) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ =>
        simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
    | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
            map_mul, map_pow, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, hp, Polynomial.mul_comp,
            Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow,
            AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
  exact h1 q

private lemma galEquiv_eq_of_root {E : Type*} [Field E] {m : Polynomial E}
    [Fact (Irreducible m)] (hm_mon : m.Monic)
    {σ τ : AdjoinRoot m ≃ₐ[E] AdjoinRoot m}
    (h : σ (AdjoinRoot.root m) = τ (AdjoinRoot.root m)) : σ = τ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply (AdjoinRoot.powerBasis hm_mon.ne_zero).algHom_ext
  rw [AdjoinRoot.powerBasis_gen hm_mon.ne_zero]; exact h

private lemma prod_X_sub_C_separable {E : Type*} [Field E] :
    ∀ ls : List E, ls.Nodup → (ls.map fun r => Polynomial.X - Polynomial.C r).prod.Separable := by
  intro ls
  induction ls with
  | nil => intro _; exact Polynomial.separable_one
  | cons r tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons]
      refine Polynomial.Separable.mul Polynomial.separable_X_sub_C (ih hnd.2) ?_
      set q := (tl.map fun s => Polynomial.X - Polynomial.C s).prod
      have hq_ne : q.eval r ≠ 0 := by
        rw [Polynomial.eval_list_prod]
        apply List.prod_ne_zero
        intro h0
        rcases List.mem_map.mp h0 with ⟨p, hp, hp0⟩
        rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
        exact hnd.1 (hp0 ▸ hs)
      obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr (show (q - Polynomial.C (q.eval r)).eval r = 0 by simp)
      refine ⟨-Polynomial.C (q.eval r)⁻¹ * u, Polynomial.C (q.eval r)⁻¹, ?_⟩
      have h1 : Polynomial.C (q.eval r)⁻¹ * Polynomial.C (q.eval r) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hq_ne, map_one]
      linear_combination h1 + Polynomial.C (q.eval r)⁻¹ * hu

private lemma isCoprime_of_mul_separable {E : Type*} [Field E] {p q : Polynomial E}
    (h : (p * q).Separable) : IsCoprime p q := by
  obtain ⟨u, v, huv⟩ := h
  rw [Polynomial.derivative_mul] at huv
  refine ⟨u * q + v * Polynomial.derivative q, v * Polynomial.derivative p, ?_⟩
  linear_combination huv

private lemma splits_list_prod_X_sub_C {E : Type*} [Field E] (l : List E) :
    (l.map fun r => Polynomial.X - Polynomial.C r).prod.Splits := by
  induction l with
  | nil => exact Polynomial.Splits.one
  | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (Polynomial.Splits.X_sub_C a).mul ih

private lemma polyMapSubring_top_subtype {E : Type*} [CommRing E]
    (q : Polynomial E) (hq : ∀ k, q.coeff k ∈ (⊤ : Subring E)) :
    polyMapSubring (⊤ : Subring E).subtype q hq = q := by
  ext k; rw [polyMapSubring_coeff]; rfl

private noncomputable def liftPolyToSubring' {F' : Type*} [Field F'] {R' : Subring F'}
    (p : Polynomial F') (hp_R : ∀ j, p.coeff j ∈ R') : Polynomial R' :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j ⟨p.coeff j, hp_R j⟩

private lemma liftPolyToSubring'_map {F' : Type*} [Field F'] {R' : Subring F'}
    (p : Polynomial F') (hp_R : ∀ j, p.coeff j ∈ R') :
    (liftPolyToSubring' p hp_R).map R'.subtype = p := by
  ext j
  dsimp only [liftPolyToSubring']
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

set_option maxHeartbeats 1600000 in
/-- Complete algebraic characterization of `con'` and well-formedness of `stMain` for the `.free`
nontrivial branch of `elimExTowerStratumFuel`. -/
theorem elimExFree_nontriv_con_and_wf {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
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
    (hnontriv : ¬ galElems.length ≤ 1) :
    let K' := B'.field eng.K₀
    let covTrim := polyTrim (ratFuncField K') coverPoly
    let gs := eng.geomSplit B' covTrim
    let L0 := extField K' gs.minpoly
    let df := polyDeg (ratFuncField K') covTrim
    let Fbiv := rfClearDenom K' covTrim
    let D := Fbiv.getLastD (polyOne K')
    let FmonK : Poly (Poly (s'.Elem α₀)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
    let cGal : Poly (s'.Elem α₀) :=
      galElems.foldl (fun acc γ =>
        γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
    let discCov := polyResultant (ratFuncField K') covTrim (polyDeriv (ratFuncField K') covTrim)
    let D_a0 := polyEval L0 (D.map (polyC K')) gs.basePt
    let con' : List Bool :=
      match gs.geomFactors.head? with
      | none => gs.galElems.map fun _ => false
      | some G1 =>
          let G1_a0 := rfEvalBase L0 G1 gs.basePt
          let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
          let D_a0_inv := L0.inv D_a0
          let activeGals := (galElems.zip con).filterMap fun (γ, b) =>
            if b then some γ else none
          let evalGalAtA0 (γ : Poly (RatFuncPoly (s'.Elem α₀))) : Poly (Poly (s'.Elem α₀)) :=
            γ.map fun rf =>
              let g := polyGcd K' rf.num rf.den
              let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
              let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
              let nv := polyEval L0 (num'.map (polyC K')) gs.basePt
              let dv := polyEval L0 (den'.map (polyC K')) gs.basePt
              L0.mul nv (L0.inv dv)
          gs.galElems.map fun τ =>
            match R1.head? with
            | none => false
            | some r1 =>
                activeGals.any fun γ =>
                  let γ_a0 := evalGalAtA0 γ
                  let z1 := L0.mul D_a0_inv r1
                  let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                  let τG1 := bivGalApply K' gs.minpoly τ G1
                  let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                  L0.isZero (polyEval L0 τG1_a0 γr1)
    let witNorms := gs.witnesses.map fun w => polyResultant K' gs.minpoly w
    let da0Norm := polyResultant K' gs.minpoly D_a0
    let FmonL := FmonK.map fun cX => cX.map (polyC K')
    let Fmon_a0 := rfEvalBase L0 FmonL gs.basePt
    let discFa0 := polyResultant L0 Fmon_a0 (polyDeriv L0 Fmon_a0)
    let discFa0Norm := polyResultant K' gs.minpoly discFa0
    let nzLCs := nonzeros.flatMap fun u => [polyLC K' u.num, polyLC K' u.den]
    let discGS := polyResultant K' gs.minpoly (polyDeriv K' gs.minpoly)
    let gsDens := polyDenoms eng.K₀ B' gs.minpoly ++
      gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
      polyDenoms eng.K₀ B' gs.basePt ++
      gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
      gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
      gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
      nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
      coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
      galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
      polyDenoms eng.K₀ B' D ++
      polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
      polyDenoms eng.K₀ B' cGal
    let badList := (discGS :: da0Norm :: discFa0Norm ::
      polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
      elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
      elemDenoms eng.K₀ B' discFa0Norm ++
      witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++ gsDens ++
      towerDenoms eng.K₀ B').filter
      fun c => !K'.isZero c
    let stMain : TowerStratum α₀ n := {
      shape := s', tower := B', nonzeros := badList,
      coverPoly := gs.minpoly, galElems := gs.galElems, con := con'
    }
    ∃ (hm_v : M'.PolyValid gs.minpoly) (hm_irred : Irreducible (M'.polyToF gs.minpoly)),
      haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred⟩
      haveI : Fact (Irreducible ((ratFuncModel M').polyToF coverPoly)) := ⟨hwf.cover_irred⟩
      let ML0 := M'.extFieldModel gs.minpoly hm_v
      let m := M'.polyToF gs.minpoly
      let f := (ratFuncModel M').polyToF coverPoly
      let G_f := (AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f)
      ∃ (G1 : Poly (Poly (Poly (s'.Elem α₀)))) (e_G : Fin galElems.length ≃ G_f)
        (e_L : Fin gs.galElems.length ≃ (AdjoinRoot m ≃ₐ[F'] AdjoinRoot m))
        (act : G_f → Polynomial (Polynomial (AdjoinRoot m)) → Polynomial (Polynomial (AdjoinRoot m)))
        (H : Subgroup G_f),
        H.Normal ∧
        gs.geomFactors.head? = some G1 ∧
        G1 ∈ gs.geomFactors ∧
        (∀ i : Fin galElems.length,
          e_G i (AdjoinRoot.root f) = AdjoinRoot.mk f ((ratFuncModel M').polyToF galElems[i])) ∧
        (∀ i : Fin gs.galElems.length,
          e_L i (AdjoinRoot.root m) = AdjoinRoot.mk m (M'.polyToF gs.galElems[i])) ∧
        (∀ G ∈ gs.geomFactors.map ML0.bivToF, act 1 G = G) ∧
        (∀ g h : G_f, ∀ G ∈ gs.geomFactors.map ML0.bivToF, act (g * h) G = act h (act g G)) ∧
        (∀ g : G_f, ∀ G ∈ gs.geomFactors.map ML0.bivToF, act g G ∈ gs.geomFactors.map ML0.bivToF) ∧
        (∀ G ∈ gs.geomFactors.map ML0.bivToF, ∃ g : G_f, act g (ML0.bivToF G1) = G) ∧
        (∀ (τ : AdjoinRoot m ≃ₐ[F'] AdjoinRoot m) (g : G_f), ∀ G ∈ gs.geomFactors.map ML0.bivToF,
          (act g G).map (Polynomial.mapRingHom τ.toRingHom) =
            act g (G.map (Polynomial.mapRingHom τ.toRingHom))) ∧
        (∀ g : G_f, g ∈ H ↔ act g (ML0.bivToF G1) = ML0.bivToF G1) ∧
        (∃ (_ : Fintype H), Fintype.card H = (ML0.bivToF G1).natDegree) ∧
        (∀ (g : G_f) (G : Polynomial (Polynomial (AdjoinRoot m))),
          G ∈ gs.geomFactors.map ML0.bivToF →
          ∀ γ : Polynomial (RatFunc F'), g (AdjoinRoot.root f) = AdjoinRoot.mk f γ →
          ∀ (Ω_X : Type) [Field Ω_X] (ι : RatFunc (AdjoinRoot m) →+* Ω_X) (w : Ω_X),
            ((G.map (polyToRF _)).map ι).eval w = 0 →
            (((act g G).map (polyToRF _)).map ι).eval
              (ι (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m))) *
                ((γ.map (ι.comp (ratFuncMapRingHom (AdjoinRoot.of m)))).eval
                  (w / ι (polyToRF (AdjoinRoot m) ((M'.polyToF D).map (AdjoinRoot.of m)))))) = 0) ∧
        (∀ idx : Fin gs.galElems.length,
          con'.getD idx.val false = true ↔
            ∃ g : G_f, con.getD (e_G.symm g).val false = true ∧
              (ML0.bivToF G1).map (Polynomial.mapRingHom (e_L idx).toRingHom) = act g (ML0.bivToF G1)) ∧
        TowerStratumWFAt M₀ stMain F' M' ∧
        CoverDefinedOfNZ engM stMain ∧
        (∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros) ∧
        (∀ b ∈ badList, M'.valid b ∧ M'.toF b ≠ 0) := by
  classical
  let K' := B'.field eng.K₀
  let RF := ratFuncField K'
  let MF := ratFuncModel M'
  let covTrim := polyTrim RF coverPoly
  let gs := eng.geomSplit B' covTrim
  let L0 := extField K' gs.minpoly
  let df := polyDeg RF covTrim
  let Fbiv := rfClearDenom K' covTrim
  let D := Fbiv.getLastD (polyOne K')
  let FmonK : Poly (Poly (s'.Elem α₀)) :=
    (Fbiv.zipIdx).map fun (c, j) =>
      if j == df then polyOne K' else polyMul K' c (polyPow K' D (df - 1 - j))
  let cGal : Poly (s'.Elem α₀) :=
    galElems.foldl (fun acc γ =>
      γ.foldl (fun a2 rf => polyMul K' a2 rf.den) acc) (polyPow K' D df)
  let discCov := polyResultant RF covTrim (polyDeriv RF covTrim)
  let D_a0 := polyEval L0 (D.map (polyC K')) gs.basePt
  let FmonL := FmonK.map fun cX => cX.map (polyC K')
  let Fmon_a0 := rfEvalBase L0 FmonL gs.basePt
  let discFa0 := polyResultant L0 Fmon_a0 (polyDeriv L0 Fmon_a0)
  let discFa0Norm := polyResultant K' gs.minpoly discFa0
  let witNorms := gs.witnesses.map fun w => polyResultant K' gs.minpoly w
  let da0Norm := polyResultant K' gs.minpoly D_a0
  let nzLCs := nonzeros.flatMap fun u => [polyLC K' u.num, polyLC K' u.den]
  let discGS := polyResultant K' gs.minpoly (polyDeriv K' gs.minpoly)
  have hcov_deg2 : 2 ≤ (MF.polyToF coverPoly).natDegree := by
    have hlen := hwf.gal_length
    change galElems.length = (MF.polyToF coverPoly).natDegree at hlen
    omega
  have htrim_v : MF.PolyValid covTrim := MF.polyValid_trim hwf.cover_valid
  have htrim_eq : MF.polyToF covTrim = MF.polyToF coverPoly := MF.polyToF_trim hwf.cover_valid
  have hcov_mon' : (MF.polyToF covTrim).Monic := htrim_eq.symm ▸ hwf.cover_monic
  have hcov_irred' : Irreducible (MF.polyToF covTrim) := htrim_eq.symm ▸ hwf.cover_irred
  have hcov_sep' : (MF.polyToF covTrim).Separable := htrim_eq.symm ▸ hwf.cover_sep
  have hcov_deg2' : 2 ≤ (MF.polyToF covTrim).natDegree := htrim_eq.symm ▸ hcov_deg2
  obtain ⟨hdf_eq, hFbiv_v, hD_v, hD_ne, hFmonK_v, hFmonK_mon, hFmonK_deg, hscale, _, _⟩ :=
    fmonK_scale_and_degD M' hwf.cover_valid hwf.cover_monic hwf.cover_irred hcov_deg2
  -- Apply `engM.geomSplit_spec` to `covTrim`:
  have hgs_spec := engM.geomSplit_spec hB' covTrim htrim_v hcov_mon' hcov_irred' hcov_sep' hcov_deg2'
  -- Note `polyTrim RF covTrim = covTrim`:
  have htrim_idem : polyTrim RF covTrim = covTrim := by
    have haux : ∀ p : Poly (RatFuncPoly (s'.Elem α₀)), polyTrim RF (polyTrim RF p) = polyTrim RF p := by
      intro p; induction p with
      | nil => rfl
      | cons a tl ih =>
          dsimp only [polyTrim]
          cases h : ((polyTrim RF tl).isEmpty && RF.isZero a)
          · simp only [Bool.false_eq_true, ↓reduceIte, polyTrim, ih, h]
          · simp only [↓reduceIte, polyTrim]
    exact haux coverPoly
  dsimp only at hgs_spec
  rw [htrim_idem] at hgs_spec
  obtain ⟨hm_v, hm_irred, hm_mon, hm_sep, hgs_gal_v, hgs_gal_splits, hgs_gal_nd, hgs_gal_len,
    hgs_a0_v, hgs_roots_v, hgs_roots_nd, hgs_roots_len, hD_a0_ne, hFmonL_a0, hgs_gf_eq, hgs_wit_eq⟩ := hgs_spec
  haveI : Fact (Irreducible (M'.polyToF gs.minpoly)) := ⟨hm_irred⟩
  haveI : Fact (Irreducible (MF.polyToF coverPoly)) := ⟨hwf.cover_irred⟩
  let ML0 := M'.extFieldModel gs.minpoly hm_v
  let m := M'.polyToF gs.minpoly
  let f := MF.polyToF coverPoly
  let G_f := (AdjoinRoot f ≃ₐ[RatFunc F'] AdjoinRoot f)
  let i₀ : F' →+* AdjoinRoot m := AdjoinRoot.of m
  have hm_deg_pos : 0 < m.natDegree := by
    by_contra h0
    have h0' : m.natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
  -- `FmonL` valid & equals `FmonK.map (mapRingHom i₀)`:
  obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M' hm_v hm_mon FmonK hFmonK_v
  have hFmonL_mon : (ML0.bivToF FmonL).Monic := by
    rw [hFmonL_eq]; exact hFmonK_mon.map (Polynomial.mapRingHom i₀)
  have hFmonL_deg : (ML0.bivToF FmonL).natDegree = df := by
    rw [hFmonL_eq, hFmonK_mon.natDegree_map (Polynomial.mapRingHom i₀), hFmonK_deg]
  -- Apply `geomFactor_spec` to `gs.geomFactors`:
  have hdf2 : 2 ≤ df := by
    have h1 : df = (MF.polyToF coverPoly).natDegree := hdf_eq
    rw [h1]; exact hcov_deg2
  have hgf_spec := ML0.geomFactor_spec hFmonL_v hFmonL_mon
    (by rw [hFmonL_deg]; omega)
    hgs_a0_v hgs_roots_v hgs_roots_nd hFmonL_a0
  rw [← hgs_gf_eq] at hgf_spec
  obtain ⟨hgf_all, hgf_prod⟩ := hgf_spec
  -- `gs.geomFactors` is nonempty since its product is `FmonL` of degree `df ≥ 2`:
  have hgf_ne : gs.geomFactors ≠ [] := by
    intro hnil
    have h1 := hgf_prod
    rw [hnil, List.map_nil, List.prod_nil] at h1
    have hdeg0 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_one, hFmonL_deg] at hdeg0
    have h0 : 0 = (MF.polyToF coverPoly).natDegree := hdeg0.trans hdf_eq
    omega
  cases hgf_head : gs.geomFactors with
  | nil => exact absurd hgf_head hgf_ne
  | cons G1 gf_tl =>
    have hG1_mem : G1 ∈ gs.geomFactors := by rw [hgf_head]; exact List.mem_cons_self ..
    have hG1_head : gs.geomFactors.head? = some G1 := by rw [hgf_head]; rfl
    have hFmonL_a0_sep : ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).Separable := by
      rw [hFmonL_a0]
      have h1 := prod_X_sub_C_separable (gs.rootsW.map ML0.toF) hgs_roots_nd
      simpa only [List.map_map, Function.comp_def] using h1
    have hgf_mapped_nodup : (gs.geomFactors.map ML0.bivToF).Nodup := by
      -- If `l` is a list of monic polys of degree `≥ 1` whose product evaluated at `a₀` is separable, `l.Nodup`:
      have hnodup_of_prod : ∀ l : List (Polynomial (Polynomial (AdjoinRoot m))),
          (∀ P ∈ l, P.Monic ∧ 1 ≤ P.natDegree) →
          (l.prod.map (Polynomial.evalRingHom (ML0.toF gs.basePt))).Separable → l.Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons P tl ih =>
            intro hall hsep
            rw [List.prod_cons, Polynomial.map_mul] at hsep
            rw [List.nodup_cons]
            refine ⟨?_, ih (fun Q hQ => hall Q (List.mem_cons_of_mem _ hQ)) hsep.of_mul_right⟩
            intro hP_mem
            have hP_dvd_tl : P ∣ tl.prod := List.dvd_prod hP_mem
            have hPa0_dvd : P.map (Polynomial.evalRingHom (ML0.toF gs.basePt)) ∣
                tl.prod.map (Polynomial.evalRingHom (ML0.toF gs.basePt)) :=
              Polynomial.map_dvd _ hP_dvd_tl
            have hcop : IsCoprime (P.map (Polynomial.evalRingHom (ML0.toF gs.basePt)))
                (tl.prod.map (Polynomial.evalRingHom (ML0.toF gs.basePt))) :=
              isCoprime_of_mul_separable hsep
            have hunit : IsUnit (P.map (Polynomial.evalRingHom (ML0.toF gs.basePt))) :=
              isUnit_of_dvd_one (by
                obtain ⟨a, b, hab⟩ := hcop
                obtain ⟨c, hc⟩ := hPa0_dvd
                exact ⟨a + b * c, by linear_combination -hab + b * hc⟩)
            have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
            have hPmon := (hall P (List.mem_cons_self ..)).1
            have hPdeg := (hall P (List.mem_cons_self ..)).2
            rw [hPmon.natDegree_map] at hdeg0
            omega
      refine hnodup_of_prod (gs.geomFactors.map ML0.bivToF) ?_ ?_
      · intro P hP
        rcases List.mem_map.mp hP with ⟨G, hG, rfl⟩
        exact ⟨(hgf_all G hG).2.1, (hgf_all G hG).2.2.1⟩
      · rw [hgf_prod]; exact hFmonL_a0_sep
    -- Build `e_G : Fin galElems.length ≃ G_f` and `e_L : Fin gs.galElems.length ≃ (AdjoinRoot m ≃ₐ[F'] AdjoinRoot m)`:
    obtain ⟨e_G, he_G⟩ := exists_galEquivOfSplits (E := RatFunc F') (f := f) hwf.cover_monic
      (galElems.map MF.polyToF) (by
        rw [List.map_map]; exact hwf.gal_splits)
      (by
        rw [List.map_map]; exact hwf.gal_nodup)
    have he_G_fin : ∃ eG : Fin galElems.length ≃ G_f,
        ∀ i : Fin galElems.length, eG i (AdjoinRoot.root f) = AdjoinRoot.mk f (MF.polyToF galElems[i]) := by
      refine ⟨(Fin.castOrderIso (List.length_map _).symm).toEquiv.trans e_G, fun i => ?_⟩
      change e_G (Fin.cast (List.length_map _).symm i) (AdjoinRoot.root f) = _
      rw [he_G (Fin.cast (List.length_map _).symm i)]
      simp
    obtain ⟨eG, heG⟩ := he_G_fin
    obtain ⟨e_L0, he_L0⟩ := exists_galEquivOfSplits (E := F') (f := m) hm_mon
      (gs.galElems.map M'.polyToF) (by rw [List.map_map]; exact hgs_gal_splits)
      (by rw [List.map_map]; exact hgs_gal_nd)
    have he_L_fin : ∃ eL : Fin gs.galElems.length ≃ (AdjoinRoot m ≃ₐ[F'] AdjoinRoot m),
        ∀ i : Fin gs.galElems.length, eL i (AdjoinRoot.root m) = AdjoinRoot.mk m (M'.polyToF gs.galElems[i]) := by
      refine ⟨(Fin.castOrderIso (List.length_map _).symm).toEquiv.trans e_L0, fun i => ?_⟩
      change e_L0 (Fin.cast (List.length_map _).symm i) (AdjoinRoot.root m) = _
      rw [he_L0 (Fin.cast (List.length_map _).symm i)]
      simp
    obtain ⟨eL, heL⟩ := he_L_fin
    -- Apply `geomFactor_gal_action`!
    have hm_splits : (m.map (AdjoinRoot.of m)).Splits := by
      change ((M'.polyToF gs.minpoly).map (AdjoinRoot.of _)).Splits
      rw [hgs_gal_splits]
      simpa only [List.map_map, Function.comp_def] using
        splits_list_prod_X_sub_C (gs.galElems.map ML0.toF)
    have hf_splits : (f.map (AdjoinRoot.of f)).Splits := by
      have hsp := hwf.gal_splits
      change (f.map (AdjoinRoot.of f)) = _ at hsp
      rw [hsp]
      convert splits_list_prod_X_sub_C
        (galElems.map (MF.extFieldModel coverPoly hwf.cover_valid).toF) using 1
      rw [List.map_map]; rfl
    have hscale' : ((M'.bivToF FmonK).map (polyToRF F')).comp
        (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X) =
        Polynomial.C ((polyToRF F' (M'.polyToF D)) ^ f.natDegree) * f := by
      rw [← hdf_eq]; exact hscale
    have hact_thm := geomFactor_gal_action (F' := F') (m := m) hm_mon hm_sep hm_splits
      (f := f) hwf.cover_monic hwf.cover_sep hf_splits
      (D := M'.polyToF D) hD_ne (Fmon := M'.bivToF FmonK) hFmonK_mon hscale'
      (geomFactors := gs.geomFactors.map ML0.bivToF)
      (by
        intro G hG
        rcases List.mem_map.mp hG with ⟨G0, hG0, rfl⟩
        exact ⟨(hgf_all G0 hG0).2.1, (hgf_all G0 hG0).2.2.1, fun Ω _ ι => (hgf_all G0 hG0).2.2.2 Ω ι⟩)
      (by rw [hgf_prod, hFmonL_eq])
      hgf_mapped_nodup
      (G₁ := ML0.bivToF G1) (List.mem_map.mpr ⟨G1, hG1_mem, rfl⟩)
    obtain ⟨act, H, hH_norm, hH_iff, hH_card_val, hact_one, hact_mul, hact_mem, hτ_mem,
      hact_comm, _hτ_trans, hact_trans, hact_root, hcon_conj_thm⟩ := hact_thm
    have hH_card : ∃ (_ : Fintype H), Fintype.card H = (ML0.bivToF G1).natDegree := by
      haveI : FiniteDimensional (RatFunc F') (AdjoinRoot f) := (AdjoinRoot.powerBasis hwf.cover_monic.ne_zero).finite
      haveI : Fintype G_f := Fintype.ofFinite G_f
      haveI : DecidablePred (· ∈ H) := Classical.decPred _
      refine ⟨inferInstance, ?_⟩
      convert hH_card_val
    -- Prove `con'` characterization:
    -- First, `R1` is nonempty and every `r ∈ R1` is a root of `G1_a0`:
    let G1_a0 := rfEvalBase L0 G1 gs.basePt
    let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
    have hG1_v : ML0.BivValid G1 := (hgf_all G1 hG1_mem).1
    have hG1_mon : (ML0.bivToF G1).Monic := (hgf_all G1 hG1_mem).2.1
    have hG1_deg_pos : 1 ≤ (ML0.bivToF G1).natDegree := (hgf_all G1 hG1_mem).2.2.1
    obtain ⟨hG1a0_v, hG1a0_eq⟩ := rfEvalBase_spec ML0 hG1_v hgs_a0_v
    have hG1a0_dvd : ML0.polyToF G1_a0 ∣ (ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) := by
      rw [hG1a0_eq, ← hgf_prod]
      exact Polynomial.map_dvd _ (List.dvd_prod (List.mem_map.mpr ⟨G1, hG1_mem, rfl⟩))
    have hR1_ne : R1 ≠ [] := by
      -- Since `G1_a0` is monic of degree `≥ 1` and divides `∏_{r ∈ rootsW} (X - C r)`, it has a root in `rootsW`:
      have hdeg_pos : 1 ≤ (ML0.polyToF G1_a0).natDegree := by
        rw [hG1a0_eq, hG1_mon.natDegree_map]; exact hG1_deg_pos
      have hG1a0_mon : (ML0.polyToF G1_a0).Monic := by
        rw [hG1a0_eq]; exact hG1_mon.map _
      have hnot_u : ¬ IsUnit (ML0.polyToF G1_a0) := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_u hG1a0_mon.ne_zero
      have hp_dvd_prod : p ∣ (gs.rootsW.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod :=
        hFmonL_a0 ▸ dvd_trans hp_dvd hG1a0_dvd
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      -- `p` divides some `X - C (ML0.toF r)` with `r ∈ gs.rootsW`:
      have hex_r : ∃ r ∈ gs.rootsW, p ∣ Polynomial.X - Polynomial.C (ML0.toF r) := by
        have haux : ∀ ls : List (Poly (s'.Elem α₀)),
            p ∣ (ls.map fun r => Polynomial.X - Polynomial.C (ML0.toF r)).prod →
            ∃ r ∈ ls, p ∣ Polynomial.X - Polynomial.C (ML0.toF r) := by
          intro ls
          induction ls with
          | nil => intro hd; exact absurd (isUnit_of_dvd_one hd) hp_irr.not_isUnit
          | cons r tl ih =>
              intro hd
              rw [List.map_cons, List.prod_cons] at hd
              rcases hp_prime.dvd_or_dvd hd with h1 | h2
              · exact ⟨r, List.mem_cons_self .., h1⟩
              · obtain ⟨s, hs, hps⟩ := ih h2
                exact ⟨s, List.mem_cons_of_mem _ hs, hps⟩
        exact haux gs.rootsW hp_dvd_prod
      obtain ⟨r, hr_mem, hp_dvd_lin⟩ := hex_r
      have hlin_irr : Irreducible (Polynomial.X - Polynomial.C (ML0.toF r)) :=
        Polynomial.irreducible_X_sub_C _
      obtain ⟨u, hu⟩ := (hlin_irr.dvd_iff.mp hp_dvd_lin).resolve_left hp_irr.not_isUnit
      have hlin_dvd_G1 : Polynomial.X - Polynomial.C (ML0.toF r) ∣ ML0.polyToF G1_a0 := by
        obtain ⟨k, hk⟩ := hp_dvd
        exact ⟨(↑u : Polynomial (AdjoinRoot m)) * k, by rw [hk, ← hu]; ring⟩
      have hroot_r : (ML0.polyToF G1_a0).eval (ML0.toF r) = 0 :=
        Polynomial.dvd_iff_isRoot.mp hlin_dvd_G1
      have hr_in_R1 : r ∈ R1 := by
        rw [List.mem_filter]
        refine ⟨hr_mem, ?_⟩
        have ⟨hev_eq, hev_v⟩ := ML0.polyToF_eval hG1a0_v (hgs_roots_v r hr_mem)
        exact (ML0.isZero_iff hev_v).mpr (hev_eq.trans hroot_r)
      intro hnil; rw [hnil] at hr_in_R1; simp at hr_in_R1
    -- `D_a0` valid & nonzero in `L₀`:
    have hD_L_lift : ML0.PolyValid (D.map (polyC K')) ∧ ML0.polyToF (D.map (polyC K')) = (M'.polyToF D).map i₀ := by
      have haux : ∀ p : Poly (s'.Elem α₀), M'.PolyValid p →
          ML0.PolyValid (p.map (polyC K')) ∧ ML0.polyToF (p.map (polyC K')) = (M'.polyToF p).map i₀ := by
        intro p
        induction p with
        | nil => intro _; exact ⟨fun _ h => by simp at h, by simp [CompFieldModel.polyToF]⟩
        | cons c tl ih =>
            intro hp
            have hc := hp c (List.mem_cons_self ..)
            obtain ⟨htl_v, htl_eq⟩ := ih (fun c' hc' => hp c' (List.mem_cons_of_mem _ hc'))
            have hcL : ML0.valid (polyC K' c) :=
              ⟨M'.polyValid_C hc, Or.inr (by rw [M'.polyToF_C hc, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
            have hcEq : ML0.toF (polyC K' c) = i₀ (M'.toF c) := by
              change AdjoinRoot.mk m (M'.polyToF (polyC K' c)) = AdjoinRoot.of _ _
              rw [M'.polyToF_C hc, AdjoinRoot.mk_C]
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hcL
              · exact htl_v x hx'
            · simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
                Polynomial.map_mul, Polynomial.map_X, hcEq, htl_eq]
      exact haux D hD_v
    have ⟨hDa0_eq, hDa0_v⟩ := ML0.polyToF_eval hD_L_lift.1 hgs_a0_v
    have hDa0_val : ML0.toF D_a0 = ((M'.polyToF D).map i₀).eval (ML0.toF gs.basePt) :=
      hDa0_eq.trans (by rw [hD_L_lift.2])
    have hDa0_ne : ML0.toF D_a0 ≠ 0 := hDa0_val.symm ▸ hD_a0_ne
    -- Characterization of `con'`:
    let evalGalAtA0 (γ : Poly (RatFuncPoly (s'.Elem α₀))) : Poly (Poly (s'.Elem α₀)) :=
      γ.map fun rf =>
        let g := polyGcd K' rf.num rf.den
        let num' := if polyDeg K' g == 0 then rf.num else polyDiv K' rf.num g
        let den' := if polyDeg K' g == 0 then rf.den else polyDiv K' rf.den g
        let nv := polyEval L0 (num'.map (polyC K')) gs.basePt
        let dv := polyEval L0 (den'.map (polyC K')) gs.basePt
        L0.mul nv (L0.inv dv)
    -- Every `γ ∈ galElems` is regular at `ML0.toF gs.basePt` by `gal_regular_at_sep_basePt`:
    have hgal_reg : ∀ i : Fin galElems.length,
        ∃ γ_a0_poly : Polynomial (AdjoinRoot m),
          ML0.PolyValid (evalGalAtA0 galElems[i]) ∧
          ML0.polyToF (evalGalAtA0 galElems[i]) = γ_a0_poly ∧
          ∀ (r : AdjoinRoot m),
            ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval r = 0 →
            ∀ G ∈ gs.geomFactors.map ML0.bivToF,
              (G.map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval r = 0 →
              ((act (eG i) G).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval
                (ML0.toF D_a0 * γ_a0_poly.eval (r / ML0.toF D_a0)) = 0 := by
      intro i
      have hγ_v : MF.PolyValid galElems[i] := (hwf.gal_valid galElems[i] (List.getElem_mem i.isLt)).1
      -- First check `f` is regular and separable at `ML0.toF gs.basePt`:
      have hD_L_ne : (M'.polyToF D).map i₀ ≠ 0 :=
        fun h0 => hD_ne (Polynomial.map_injective i₀ i₀.injective (h0.trans (Polynomial.map_zero _).symm))
      have hf_at_a0 : ∃ f_a0 : Polynomial (AdjoinRoot m),
          f_a0.Monic ∧ f_a0.Separable ∧
          (∀ j, ∃ p q : Polynomial (AdjoinRoot m), q.eval (ML0.toF gs.basePt) ≠ 0 ∧
            ratFuncMapRingHom i₀ (f.coeff j) = polyToRF _ p / polyToRF _ q ∧
            f_a0.coeff j = p.eval (ML0.toF gs.basePt) / q.eval (ML0.toF gs.basePt)) := by
        -- From `hscale`: `f.coeff j = (FmonK.coeff j) / D ^ (df - j)`!
        refine ⟨(ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) |>.comp
            (Polynomial.C (ML0.toF D_a0) * Polynomial.X) |> fun Q =>
            Polynomial.C ((ML0.toF D_a0) ^ df)⁻¹ * Q, ?_, ?_, ?_⟩
        · -- Monic:
          have hQ_coeff : ∀ j,
              (((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).comp
                (Polynomial.C (ML0.toF D_a0) * Polynomial.X)).coeff j =
              ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).coeff j *
                (ML0.toF D_a0) ^ j := by
            intro j
            rw [Polynomial.comp_eq_sum_left]
            simp only [Polynomial.sum_def, mul_pow, ← Polynomial.C_pow]
            change Polynomial.lcoeff _ j _ = _
            rw [map_sum]
            set P := (ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))
            by_cases hj : j ∈ P.support
            · rw [Finset.sum_eq_single j]
              · change (Polynomial.C (P.coeff j) * (Polynomial.C (ML0.toF D_a0 ^ j) * Polynomial.X ^ j)).coeff j = _
                rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp
              · intro l _ hlj
                change (Polynomial.C (P.coeff l) * (Polynomial.C (ML0.toF D_a0 ^ l) * Polynomial.X ^ l)).coeff j = 0
                rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj]
              · intro h; exact absurd hj h
            · rw [Finset.sum_eq_zero (fun l hl => by
                  have hlj : l ≠ j := fun h => hj (h ▸ hl)
                  change (Polynomial.C (P.coeff l) * (Polynomial.C (ML0.toF D_a0 ^ l) * Polynomial.X ^ l)).coeff j = 0
                  rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj])]
              rw [Polynomial.notMem_support_iff.mp hj, zero_mul]
          have hdeg_P : ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).natDegree = df := by
            rw [hFmonL_mon.natDegree_map, hFmonL_deg]
          have hdeg_Q : (((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).comp
              (Polynomial.C (ML0.toF D_a0) * Polynomial.X)).natDegree = df := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hDa0_ne, mul_one, hdeg_P]
          rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero df hDa0_ne)),
              hdeg_Q, Polynomial.coeff_C_mul, hQ_coeff df]
          have hlc : ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).coeff df = 1 := by
            rw [← hdeg_P]; exact (hFmonL_mon.map _).leadingCoeff
          rw [hlc, one_mul, inv_mul_cancel₀ (pow_ne_zero df hDa0_ne)]
        · -- Separable:
          -- Scaling by `X ↦ D_a0 * X` and multiplying by nonzero constant preserves separability:
          change IsCoprime _ _
          obtain ⟨u, v, huv⟩ := hFmonL_a0_sep
          set P := (ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))
          have hcomp_deriv : Polynomial.derivative (P.comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X)) =
              Polynomial.C (ML0.toF D_a0) * (Polynomial.derivative P).comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X) := by
            rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
                zero_add, Polynomial.derivative_X, mul_one, mul_comm]
          rw [Polynomial.derivative_C_mul, hcomp_deriv]
          refine ⟨Polynomial.C ((ML0.toF D_a0) ^ df) * u.comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X),
            Polynomial.C ((ML0.toF D_a0) ^ df * (ML0.toF D_a0)⁻¹) * v.comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X), ?_⟩
          have hcomp1 : (u * P + v * Polynomial.derivative P).comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X) = 1 := by
            rw [huv, Polynomial.one_comp]
          rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp] at hcomp1
          have hc1 : Polynomial.C ((ML0.toF D_a0) ^ df) * Polynomial.C ((ML0.toF D_a0) ^ df)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero df hDa0_ne), map_one]
          have hc2 : Polynomial.C ((ML0.toF D_a0) ^ df * (ML0.toF D_a0)⁻¹) *
              Polynomial.C ((ML0.toF D_a0) ^ df)⁻¹ * Polynomial.C (ML0.toF D_a0) = 1 := by
            rw [← map_mul, ← map_mul]
            have : (ML0.toF D_a0) ^ df * (ML0.toF D_a0)⁻¹ * ((ML0.toF D_a0) ^ df)⁻¹ * ML0.toF D_a0 = 1 := by
              field_simp [hDa0_ne]
            rw [this, map_one]
          linear_combination hcomp1 +
            (u.comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X) * P.comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X)) * hc1 +
            (v.comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X) * (Polynomial.derivative P).comp (Polynomial.C (ML0.toF D_a0) * Polynomial.X)) * hc2
        · -- Coefficient representation:
          intro j
          by_cases hj : j ≤ df
          · refine ⟨((M'.bivToF FmonK).coeff j).map i₀, ((M'.polyToF D).map i₀) ^ (df - j), ?_, ?_, ?_⟩
            · rw [Polynomial.eval_pow]; exact pow_ne_zero _ hD_a0_ne
            · have h1 := congrArg (fun P : Polynomial (RatFunc F') => P.coeff j) hscale
              rw [Polynomial.coeff_C_mul] at h1
              have hcomp_c : (((M'.bivToF FmonK).map (polyToRF F')).comp
                  (Polynomial.C (polyToRF F' (M'.polyToF D)) * Polynomial.X)).coeff j =
                  polyToRF F' ((M'.bivToF FmonK).coeff j) * polyToRF F' (M'.polyToF D) ^ j := by
                rw [Polynomial.comp_eq_sum_left]
                simp only [Polynomial.sum_def, mul_pow, ← Polynomial.C_pow]
                change Polynomial.lcoeff _ j _ = _
                rw [map_sum]
                set P := (M'.bivToF FmonK).map (polyToRF F')
                by_cases hjs : j ∈ P.support
                · rw [Finset.sum_eq_single j]
                  · change (Polynomial.C (P.coeff j) * (Polynomial.C (polyToRF F' (M'.polyToF D) ^ j) * Polynomial.X ^ j)).coeff j = _
                    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [P]
                  · intro l _ hlj
                    change (Polynomial.C (P.coeff l) * (Polynomial.C (polyToRF F' (M'.polyToF D) ^ l) * Polynomial.X ^ l)).coeff j = 0
                    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj]
                  · intro h; exact absurd hjs h
                · rw [Finset.sum_eq_zero (fun l hl => by
                      have hlj : l ≠ j := fun h => hjs (h ▸ hl)
                      change (Polynomial.C (P.coeff l) * (Polynomial.C (polyToRF F' (M'.polyToF D) ^ l) * Polynomial.X ^ l)).coeff j = 0
                      rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj])]
                  have h0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hjs
                  rw [Polynomial.coeff_map] at h0; rw [h0, zero_mul]
              rw [hcomp_c] at h1
              have h2 := congrArg (ratFuncMapRingHom i₀) h1
              rw [map_mul, map_mul, map_pow, map_pow, ratFuncMapRingHom_polyToRF, ratFuncMapRingHom_polyToRF] at h2
              have hDL_rf_ne : polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ≠ 0 :=
                mt (polyToRF_eq_zero_iff _).mp hD_L_ne
              rw [map_pow, eq_div_iff (pow_ne_zero _ hDL_rf_ne)]
              have hexp : df - j + j = df := by omega
              calc ratFuncMapRingHom i₀ (f.coeff j) * polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ (df - j)
                  = (polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ df * ratFuncMapRingHom i₀ (f.coeff j)) /
                      polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ j := by
                    rw [eq_div_iff (pow_ne_zero _ hDL_rf_ne)]
                    calc ratFuncMapRingHom i₀ (f.coeff j) * polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ (df - j) *
                          polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ j
                        = polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ (df - j + j) *
                            ratFuncMapRingHom i₀ (f.coeff j) := by ring
                      _ = polyToRF (AdjoinRoot m) ((M'.polyToF D).map i₀) ^ df * ratFuncMapRingHom i₀ (f.coeff j) := by rw [hexp]
                _ = polyToRF (AdjoinRoot m) (((M'.bivToF FmonK).coeff j).map i₀) := by
                    rw [← h2, mul_div_cancel_right₀ _ (pow_ne_zero _ hDL_rf_ne)]
            · rw [Polynomial.coeff_C_mul]
              have hcomp_c : (((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).comp
                  (Polynomial.C (ML0.toF D_a0) * Polynomial.X)).coeff j =
                  ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).coeff j *
                    (ML0.toF D_a0) ^ j := by
                rw [Polynomial.comp_eq_sum_left]
                simp only [Polynomial.sum_def, mul_pow, ← Polynomial.C_pow]
                change Polynomial.lcoeff _ j _ = _
                rw [map_sum]
                set P := (ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))
                by_cases hjs : j ∈ P.support
                · rw [Finset.sum_eq_single j]
                  · change (Polynomial.C (P.coeff j) * (Polynomial.C (ML0.toF D_a0 ^ j) * Polynomial.X ^ j)).coeff j = _
                    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp
                  · intro l _ hlj
                    change (Polynomial.C (P.coeff l) * (Polynomial.C (ML0.toF D_a0 ^ l) * Polynomial.X ^ l)).coeff j = 0
                    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj]
                  · intro h; exact absurd hjs h
                · rw [Finset.sum_eq_zero (fun l hl => by
                      have hlj : l ≠ j := fun h => hjs (h ▸ hl)
                      change (Polynomial.C (P.coeff l) * (Polynomial.C (ML0.toF D_a0 ^ l) * Polynomial.X ^ l)).coeff j = 0
                      rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj])]
                  rw [Polynomial.notMem_support_iff.mp hjs, zero_mul]
              rw [hcomp_c, Polynomial.coeff_map, Polynomial.coe_evalRingHom, hFmonL_eq,
                  Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.eval_pow, ← hDa0_val]
              have hexp : df - j + j = df := by omega
              rw [eq_div_iff (pow_ne_zero _ hDa0_ne)]
              calc ((ML0.toF D_a0) ^ df)⁻¹ *
                    ((((M'.bivToF FmonK).coeff j).map i₀).eval (ML0.toF gs.basePt) * (ML0.toF D_a0) ^ j) *
                    (ML0.toF D_a0) ^ (df - j)
                  = (((M'.bivToF FmonK).coeff j).map i₀).eval (ML0.toF gs.basePt) *
                      (((ML0.toF D_a0) ^ df)⁻¹ * (ML0.toF D_a0) ^ (df - j + j)) := by ring
                _ = (((M'.bivToF FmonK).coeff j).map i₀).eval (ML0.toF gs.basePt) := by
                    rw [hexp, inv_mul_cancel₀ (pow_ne_zero df hDa0_ne), mul_one]
          · refine ⟨0, 1, by simp, ?_, ?_⟩
            · have hfd : f.natDegree = df := hdf_eq.symm
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfd]; omega), map_zero, map_zero, zero_div]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero,
                  Polynomial.eval_zero, zero_div]
              rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hDa0_ne, mul_one,
                  hFmonL_mon.natDegree_map, hFmonL_deg]; omega
      obtain ⟨f_a0, hf_a0_mon, hf_a0_sep, hf_a0_coeff⟩ := hf_at_a0
      -- Apply `gal_regular_at_sep_basePt` to `f.map (ratFuncMapRingHom i₀)` and `γ.map (ratFuncMapRingHom i₀)`:
      have hγ_dvd : f.map (ratFuncMapRingHom i₀) ∣
          (f.map (ratFuncMapRingHom i₀)).comp ((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)) := by
        -- `f ∣ f.comp γ` in `(RatFunc F')[Z]`:
        have h0 : AdjoinRoot.mk f (f.comp (MF.polyToF galElems[i])) = 0 := by
          have h1 : eG i (AdjoinRoot.mk f f) = 0 := by rw [AdjoinRoot.mk_self, map_zero]
          have h2 : eG i (AdjoinRoot.mk f f) = AdjoinRoot.mk f (f.comp (MF.polyToF galElems[i])) := by
            have haux : ∀ r : Polynomial (RatFunc F'),
                eG i (AdjoinRoot.mk f r) = AdjoinRoot.mk f (r.comp (MF.polyToF galElems[i])) := by
              intro r; induction r using Polynomial.induction_on' with
              | add r₁ r₂ ih₁ ih₂ => simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
              | monomial k c =>
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
                      map_mul, map_pow, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, heG i,
                      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
                      map_mul, map_pow, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
            exact haux f
          exact h2.symm.trans h1
        have hdvd_F : f ∣ f.comp (MF.polyToF galElems[i]) := (AdjoinRoot.mk_eq_zero).mp h0
        have := Polynomial.map_dvd (ratFuncMapRingHom i₀) hdvd_F
        rwa [Polynomial.map_comp] at this
      have hγ_deg_lt : ((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)).natDegree <
          (f.map (ratFuncMapRingHom i₀)).natDegree := by
        have hf_mon : f.Monic := hwf.cover_monic
        rw [hf_mon.natDegree_map]
        have hdeg : MF.polyToF galElems[i] = 0 ∨
            (MF.polyToF galElems[i]).natDegree < (MF.polyToF coverPoly).natDegree :=
          (hwf.gal_valid galElems[i] (List.getElem_mem i.isLt)).2
        rcases hdeg with h0 | hlt
        · rw [h0, Polynomial.map_zero, Polynomial.natDegree_zero]
          have : 2 ≤ f.natDegree := hcov_deg2
          omega
        · exact lt_of_le_of_lt Polynomial.natDegree_map_le hlt
      have hpoly_ev : ∀ q : Polynomial (AdjoinRoot m),
          ∃ hq : polyToRF (AdjoinRoot m) q ∈ ratFuncSpecSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt),
            ratFuncSpecHom (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) ⟨polyToRF (AdjoinRoot m) q, hq⟩ =
              q.eval (ML0.toF gs.basePt) := by
        intro q
        obtain ⟨hq, heq⟩ := ratFuncSpecHom_poly (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) (p := q) (fun _ => trivial)
        exact ⟨hq, heq.trans (by erw [polyMapSubring_top_subtype])⟩
      have hf_reg : ∀ j, (f.map (ratFuncMapRingHom i₀)).coeff j ∈
          ratFuncSpecSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) := by
        intro j
        obtain ⟨p, q, hq, heq, _⟩ := hf_a0_coeff j
        rw [Polynomial.coeff_map, heq]
        exact ⟨p, q, fun _ => trivial, fun _ => trivial,
          by erw [polyMapSubring_top_subtype]; exact hq, rfl⟩
      have hf_ev_eq : polyMapSubring (ratFuncSpecHom (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt))
          (f.map (ratFuncMapRingHom i₀)) hf_reg = f_a0 := by
        ext j
        rw [polyMapSubring_coeff]
        obtain ⟨p, q, hq, heq, hc⟩ := hf_a0_coeff j
        rw [hc]
        obtain ⟨hdiv_m, hdiv_e⟩ := ratFuncSpecHom_div (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) (p := p) (q := q)
          (fun _ => trivial) (fun _ => trivial) (by erw [polyMapSubring_top_subtype]; exact hq)
        have hdiv_e' : ratFuncSpecHom (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) ⟨polyToRF _ p / polyToRF _ q, hdiv_m⟩ =
            p.eval (ML0.toF gs.basePt) / q.eval (ML0.toF gs.basePt) := by
          erw [polyMapSubring_top_subtype, polyMapSubring_top_subtype] at hdiv_e
          exact hdiv_e
        have hsub : (⟨(f.map (ratFuncMapRingHom i₀)).coeff j, hf_reg j⟩ :
            ratFuncSpecSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt)) = ⟨polyToRF _ p / polyToRF _ q, hdiv_m⟩ :=
          Subtype.ext (by change (f.map (ratFuncMapRingHom i₀)).coeff j = _; rw [Polynomial.coeff_map]; exact heq)
        rw [hsub, hdiv_e']
      have hreg := gal_regular_at_sep_basePt (ML0.toF gs.basePt)
        (hwf.cover_monic.map (ratFuncMapRingHom i₀)) hf_reg
        (hf_ev_eq.symm ▸ hf_a0_sep) hγ_deg_lt hγ_dvd
      let γ_a0_poly : Polynomial (AdjoinRoot m) :=
        polyMapSubring (ratFuncSpecHom (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt))
          ((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)) hreg
      have hcoeff_reg : ∀ j, ∃ p q : Polynomial (AdjoinRoot m),
          q.eval (ML0.toF gs.basePt) ≠ 0 ∧
          ratFuncMapRingHom i₀ ((MF.polyToF galElems[i]).coeff j) = polyToRF _ p / polyToRF _ q ∧
          γ_a0_poly.coeff j = p.eval (ML0.toF gs.basePt) / q.eval (ML0.toF gs.basePt) := by
        intro j
        obtain ⟨p, q, _, _, hq, heq⟩ := hreg j
        erw [polyMapSubring_top_subtype] at hq
        have heq_div : ratFuncMapRingHom i₀ ((MF.polyToF galElems[i]).coeff j) =
            polyToRF _ p / polyToRF _ q := by
          rw [← Polynomial.coeff_map]; exact heq
        refine ⟨p, q, hq, heq_div, ?_⟩
        dsimp only [γ_a0_poly]
        rw [polyMapSubring_coeff]
        obtain ⟨hdiv_m, hdiv_e⟩ := ratFuncSpecHom_div (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) (p := p) (q := q)
          (fun _ => trivial) (fun _ => trivial) (by erw [polyMapSubring_top_subtype]; exact hq)
        have hdiv_e' : ratFuncSpecHom (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt) ⟨polyToRF _ p / polyToRF _ q, hdiv_m⟩ =
            p.eval (ML0.toF gs.basePt) / q.eval (ML0.toF gs.basePt) := by
          erw [polyMapSubring_top_subtype, polyMapSubring_top_subtype] at hdiv_e
          exact hdiv_e
        have hsub : (⟨((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)).coeff j, hreg j⟩ :
            ratFuncSpecSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt)) = ⟨polyToRF _ p / polyToRF _ q, hdiv_m⟩ :=
          Subtype.ext heq
        rw [hsub, hdiv_e']
      -- Verify `evalGalAtA0 galElems[i]` is valid and equals `γ_a0_poly`:
      have hev_valid_eq : ML0.PolyValid (evalGalAtA0 galElems[i]) ∧
          ML0.polyToF (evalGalAtA0 galElems[i]) = γ_a0_poly := by
        have hlen_ev : (evalGalAtA0 galElems[i]).length = galElems[i].length := List.length_map _
        have hcoeff_poly : ∀ (l : Poly (RatFuncPoly (s'.Elem α₀))) (k : ℕ) (hk : k < l.length),
            (MF.polyToF l).coeff k = MF.toF l[k] := by
          intro l; induction l with
          | nil => intro k hk; simp at hk
          | cons a tl ih =>
              intro k hk; cases k with
              | zero => simp [CompFieldModel.polyToF]
              | succ k' =>
                  simp only [CompFieldModel.polyToF, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                    zero_add, Polynomial.coeff_X_mul, List.getElem_cons_succ]
                  exact ih k' (by simpa using hk)
        have hcoeff_L0 : ∀ (l : Poly (Poly (s'.Elem α₀))) (k : ℕ) (hk : k < l.length),
            (ML0.polyToF l).coeff k = ML0.toF l[k] := by
          intro l; induction l with
          | nil => intro k hk; simp at hk
          | cons a tl ih =>
              intro k hk; cases k with
              | zero => simp [CompFieldModel.polyToF]
              | succ k' =>
                  simp only [CompFieldModel.polyToF, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                    zero_add, Polynomial.coeff_X_mul, List.getElem_cons_succ]
                  exact ih k' (by simpa using hk)
        have hcoeff_L0_ge : ∀ (l : Poly (Poly (s'.Elem α₀))) (k : ℕ), l.length ≤ k →
            (ML0.polyToF l).coeff k = 0 := by
          intro l; induction l with
          | nil => intro k _; simp [CompFieldModel.polyToF]
          | cons a tl ih =>
              intro k hk; cases k with
              | zero => simp at hk
              | succ k' =>
                  simp only [CompFieldModel.polyToF, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                    zero_add, Polynomial.coeff_X_mul]
                  exact ih k' (by simpa using hk)
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_map.mp hc with ⟨rf, hrf, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrf
          obtain ⟨p, q, hq, heq, _⟩ := hcoeff_reg k
          rw [hcoeff_poly galElems[i] k hk] at heq
          exact (evalRatFuncReduced_spec M' hm_v hm_mon hgs_a0_v galElems[i][k]
            (hγ_v _ (List.getElem_mem hk)) hq heq).1
        · ext k
          by_cases hk : k < galElems[i].length
          · have hk' : k < (evalGalAtA0 galElems[i]).length := by rw [hlen_ev]; exact hk
            rw [hcoeff_L0 _ k hk']
            obtain ⟨p, q, hq, heq, hc⟩ := hcoeff_reg k
            rw [hcoeff_poly galElems[i] k hk] at heq
            have hspec := (evalRatFuncReduced_spec M' hm_v hm_mon hgs_a0_v galElems[i][k]
              (hγ_v _ (List.getElem_mem hk)) hq heq).2
            rw [hc]
            simpa [evalGalAtA0] using hspec
          · rw [hcoeff_L0_ge _ k (by rw [hlen_ev]; omega)]
            dsimp only [γ_a0_poly]
            rw [polyMapSubring_coeff]
            have h0 : (MF.polyToF galElems[i]).coeff k = 0 := by
              have haux : ∀ (l : Poly (RatFuncPoly (s'.Elem α₀))) (m : ℕ), l.length ≤ m →
                  (MF.polyToF l).coeff m = 0 := by
                intro l; induction l with
                | nil => intro m _; simp [CompFieldModel.polyToF]
                | cons a tl ih =>
                    intro m hm; cases m with
                    | zero => simp at hm
                    | succ m' =>
                        simp only [CompFieldModel.polyToF, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                          zero_add, Polynomial.coeff_X_mul]
                        exact ih m' (by simpa using hm)
              exact haux galElems[i] k (by omega)
            have hsub0 : (⟨((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)).coeff k, hreg k⟩ :
                ratFuncSpecSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt)) = 0 :=
              Subtype.ext (by
                change ((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)).coeff k = 0
                rw [Polynomial.coeff_map, h0, map_zero])
            rw [hsub0, map_zero]
      refine ⟨γ_a0_poly, hev_valid_eq.1, hev_valid_eq.2, ?_⟩
      -- Now show root image at `a₀`:
      intro r hr_Fmon G hG_mem hr_G
      let R_a0 := ratFuncSpecSubring (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt)
      let ev_a0 : R_a0 →+* AdjoinRoot m := ratFuncSpecHom (⊤ : Subring (AdjoinRoot m)).subtype (ML0.toF gs.basePt)
      let γ_L := (MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)
      have hγL_R : ∀ j, γ_L.coeff j ∈ R_a0 := hreg
      have hγL_ev : polyMapSubring ev_a0 γ_L hγL_R = γ_a0_poly := rfl
      -- `D_L⁻¹ ∈ R_a0` since `D_L(a₀) = ML0.toF D_a0 ≠ 0`:
      let D_L_poly := (M'.polyToF D).map i₀
      have hDL_inv_R : (polyToRF (AdjoinRoot m) D_L_poly)⁻¹ ∈ R_a0 :=
        ⟨1, D_L_poly, fun _ => trivial, fun _ => trivial,
          by erw [polyMapSubring_top_subtype]; exact hD_a0_ne,
          by simp [one_div]⟩
      -- Let `Q_comp := ((act (eG i) G).map (polyToRF _)).comp (C (polyToRF _ D_L_poly) * γ_L.comp (C (polyToRF _ D_L_poly)⁻¹ * X))`:
      let S_rf : Polynomial (RatFunc (AdjoinRoot m)) :=
        Polynomial.C (polyToRF (AdjoinRoot m) D_L_poly) *
          γ_L.comp (Polynomial.C (polyToRF (AdjoinRoot m) D_L_poly)⁻¹ * Polynomial.X)
      let Q_comp : Polynomial (RatFunc (AdjoinRoot m)) :=
        ((act (eG i) G).map (polyToRF (AdjoinRoot m))).comp S_rf
      -- `G.map (polyToRF _) ∣ Q_comp` in `(RatFunc (AdjoinRoot m))[W]`:
      have hG_rf_mon : (G.map (polyToRF (AdjoinRoot m))).Monic := by
        rcases List.mem_map.mp hG_mem with ⟨G0, hG0, rfl⟩
        exact (hgf_all G0 hG0).2.1.map _
      have hG_rf_irred : Irreducible (G.map (polyToRF (AdjoinRoot m))) := by
        rcases List.mem_map.mp hG_mem with ⟨G0, hG0, rfl⟩
        have h1 := (hgf_all G0 hG0).2.2.2 (AdjoinRoot m) (RingHom.id _)
        have h2 : (ML0.bivToF G0).map (Polynomial.mapRingHom (RingHom.id _)) = ML0.bivToF G0 := by
          simp [Polynomial.mapRingHom_id]
        rw [h2] at h1
        exact monic_irred_to_ratFunc (hgf_all G0 hG0).2.1 h1
      have hG_dvd_Q : G.map (polyToRF (AdjoinRoot m)) ∣ Q_comp := by
        let G_rf := G.map (polyToRF (AdjoinRoot m))
        haveI : Fact (Irreducible G_rf) := ⟨hG_rf_irred⟩
        change G_rf ∣ Q_comp
        rw [← AdjoinRoot.mk_eq_zero]
        have hroot_G : (G_rf.map (AdjoinRoot.of G_rf)).eval (AdjoinRoot.root G_rf) = 0 := by
          rw [Polynomial.eval_map, AdjoinRoot.eval₂_root]
        have hroot_act := hact_root (eG i) G hG_mem (MF.polyToF galElems[i]) (heG i)
          (AdjoinRoot G_rf) (AdjoinRoot.of G_rf) (AdjoinRoot.root G_rf) hroot_G
        have hmk_eq : AdjoinRoot.mk G_rf Q_comp =
            (((act (eG i) G).map (polyToRF (AdjoinRoot m))).map (AdjoinRoot.of G_rf)).eval
              (AdjoinRoot.of G_rf (polyToRF (AdjoinRoot m) D_L_poly) *
                ((MF.polyToF galElems[i]).map ((AdjoinRoot.of G_rf).comp (ratFuncMapRingHom i₀))).eval
                  (AdjoinRoot.root G_rf / AdjoinRoot.of G_rf (polyToRF (AdjoinRoot m) D_L_poly))) := by
          rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
          dsimp only [Q_comp, S_rf]
          rw [Polynomial.eval₂_comp, Polynomial.eval_map]
          congr 1
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_comp,
              Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
          congr 1
          · rw [map_inv₀, ← div_eq_inv_mul]
            change Polynomial.eval₂ (AdjoinRoot.of G_rf) _ ((MF.polyToF galElems[i]).map (ratFuncMapRingHom i₀)) = _
            rw [Polynomial.eval_map, Polynomial.eval₂_map, AdjoinRoot.algebraMap_eq]
        exact hmk_eq.trans hroot_act
      -- Since `G.map (polyToRF _)` is monic in `R_a0[W]` and `Q_comp ∈ R_a0[W]`, the quotient `K_q` is in `R_a0[W]`!
      obtain ⟨K_q, hK_q⟩ := hG_dvd_Q
      have hG_R : ∀ j, (G.map (polyToRF (AdjoinRoot m))).coeff j ∈ R_a0 := fun j => by
        rw [Polynomial.coeff_map]; exact (hpoly_ev (G.coeff j)).1
      have hAct_R : ∀ j, ((act (eG i) G).map (polyToRF (AdjoinRoot m))).coeff j ∈ R_a0 := fun j => by
        rw [Polynomial.coeff_map]; exact (hpoly_ev ((act (eG i) G).coeff j)).1
      have hS_R : ∀ j, S_rf.coeff j ∈ R_a0 := by
        intro j; dsimp only [S_rf]
        rw [Polynomial.coeff_C_mul]
        refine R_a0.mul_mem (hpoly_ev D_L_poly).1 ?_
        -- `γ_L.comp (C D_L⁻¹ * X)` has coeff `j` = `γ_L.coeff j * (D_L⁻¹)^j ∈ R_a0`:
        have hc : (γ_L.comp (Polynomial.C (polyToRF (AdjoinRoot m) D_L_poly)⁻¹ * Polynomial.X)).coeff j =
            γ_L.coeff j * ((polyToRF (AdjoinRoot m) D_L_poly)⁻¹) ^ j := by
          rw [Polynomial.comp_eq_sum_left]
          simp only [Polynomial.sum_def, mul_pow, ← Polynomial.C_pow]
          change Polynomial.lcoeff _ j _ = _
          rw [map_sum]
          by_cases hjs : j ∈ γ_L.support
          · rw [Finset.sum_eq_single j]
            · change (Polynomial.C (γ_L.coeff j) * (Polynomial.C ((polyToRF _ D_L_poly)⁻¹ ^ j) * Polynomial.X ^ j)).coeff j = _
              rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp
            · intro l _ hlj
              change (Polynomial.C (γ_L.coeff l) * (Polynomial.C ((polyToRF _ D_L_poly)⁻¹ ^ l) * Polynomial.X ^ l)).coeff j = 0
              rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj]
            · intro h; exact absurd hjs h
          · rw [Finset.sum_eq_zero (fun l hl => by
                have hlj : l ≠ j := fun h => hjs (h ▸ hl)
                change (Polynomial.C (γ_L.coeff l) * (Polynomial.C ((polyToRF _ D_L_poly)⁻¹ ^ l) * Polynomial.X ^ l)).coeff j = 0
                rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlj])]
            rw [Polynomial.notMem_support_iff.mp hjs, zero_mul]
        rw [hc]
        exact R_a0.mul_mem (hγL_R j) (R_a0.pow_mem hDL_inv_R j)
      have hQ_R : ∀ j, Q_comp.coeff j ∈ R_a0 := by
        intro j
        -- `Q_comp = ((act (eG i) G).map _).comp S_rf` is a polynomial combination of `R_a0`-polys:
        let P_R := liftPolyToSubring' ((act (eG i) G).map (polyToRF (AdjoinRoot m))) hAct_R
        let S_R := liftPolyToSubring' S_rf hS_R
        have hmap : (P_R.comp S_R).map R_a0.subtype = Q_comp := by
          rw [Polynomial.map_comp, liftPolyToSubring'_map, liftPolyToSubring'_map]
        have h1 := congrArg (fun p : Polynomial (RatFunc (AdjoinRoot m)) => p.coeff j) hmap
        rw [Polynomial.coeff_map] at h1
        rw [← h1]; exact ((P_R.comp S_R).coeff j).2
      -- By monic division of `Q_comp` by `G.map (polyToRF _)` in `R_a0[W]`, `K_q` is in `R_a0[W]`:
      have hKq_R : ∀ j, K_q.coeff j ∈ R_a0 := by
        let G_R := liftPolyToSubring' (G.map (polyToRF (AdjoinRoot m))) hG_R
        let Q_R := liftPolyToSubring' Q_comp hQ_R
        have hGR_map : G_R.map R_a0.subtype = G.map (polyToRF (AdjoinRoot m)) := liftPolyToSubring'_map _ _
        have hQR_map : Q_R.map R_a0.subtype = Q_comp := liftPolyToSubring'_map _ _
        have hGR_mon : G_R.Monic := by
          have hdeg : G_R.natDegree = (G.map (polyToRF (AdjoinRoot m))).natDegree := by
            rw [← hGR_map]; exact (Polynomial.natDegree_map_eq_of_injective R_a0.subtype_injective G_R).symm
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
          apply Subtype.ext
          have h2 := congrArg (fun p : Polynomial (RatFunc (AdjoinRoot m)) =>
            p.coeff (G.map (polyToRF (AdjoinRoot m))).natDegree) hGR_map
          rw [Polynomial.coeff_map] at h2; exact h2.trans hG_rf_mon.leadingCoeff
        set qR := Q_R /ₘ G_R
        set rR := Q_R %ₘ G_R
        have hdiv : Q_R = G_R * qR + rR := (Polynomial.modByMonic_add_div Q_R G_R).symm.trans (add_comm _ _)
        have hmap_div : Q_comp = G.map (polyToRF (AdjoinRoot m)) * qR.map R_a0.subtype + rR.map R_a0.subtype := by
          have := congrArg (Polynomial.map R_a0.subtype) hdiv
          simpa only [Polynomial.map_add, Polynomial.map_mul, hGR_map, hQR_map] using this
        have hr0 : rR = 0 := by
          by_contra hr_ne
          haveI : Nontrivial R_a0 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
          have hlt := Polynomial.natDegree_lt_natDegree hr_ne (Polynomial.degree_modByMonic_lt Q_R hGR_mon)
          have hdvd_r : G.map (polyToRF (AdjoinRoot m)) ∣ rR.map R_a0.subtype :=
            ⟨K_q - qR.map R_a0.subtype, by linear_combination hK_q - hmap_div⟩
          have hr_map_ne : rR.map R_a0.subtype ≠ 0 := fun h0 =>
            hr_ne (Polynomial.map_injective R_a0.subtype R_a0.subtype_injective
              (h0.trans (Polynomial.map_zero _).symm))
          have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_map_ne
          rw [Polynomial.natDegree_map_eq_of_injective R_a0.subtype_injective] at hle
          have hGdeg : G_R.natDegree = (G.map (polyToRF (AdjoinRoot m))).natDegree := by
            rw [← hGR_map]; exact (Polynomial.natDegree_map_eq_of_injective R_a0.subtype_injective G_R).symm
          omega
        have hKq_eq : K_q = qR.map R_a0.subtype := by
          rw [hr0, Polynomial.map_zero, add_zero] at hmap_div
          exact mul_left_cancel₀ hG_rf_mon.ne_zero (hK_q.symm.trans hmap_div)
        intro j; rw [hKq_eq, Polynomial.coeff_map]; exact (qR.coeff j).2
      -- Now apply `polyMapSubring ev_a0` to `Q_comp = G.map (polyToRF _) * K_q` and evaluate at `r`:
      have hG_ev : polyMapSubring ev_a0 (G.map (polyToRF (AdjoinRoot m))) hG_R =
          G.map (Polynomial.evalRingHom (ML0.toF gs.basePt)) := by
        ext j; rw [polyMapSubring_coeff]
        have h1 := (hpoly_ev (G.coeff j)).2
        rw [Polynomial.coeff_map (Polynomial.evalRingHom _), Polynomial.coe_evalRingHom, ← h1]
        congr 1; exact Subtype.ext (Polynomial.coeff_map _ _)
      have hAct_ev : polyMapSubring ev_a0 ((act (eG i) G).map (polyToRF (AdjoinRoot m))) hAct_R =
          (act (eG i) G).map (Polynomial.evalRingHom (ML0.toF gs.basePt)) := by
        ext j; rw [polyMapSubring_coeff]
        have h1 := (hpoly_ev ((act (eG i) G).coeff j)).2
        rw [Polynomial.coeff_map (Polynomial.evalRingHom _), Polynomial.coe_evalRingHom, ← h1]
        congr 1; exact Subtype.ext (Polynomial.coeff_map _ _)
      have hS_ev : polyMapSubring ev_a0 S_rf hS_R =
          Polynomial.C (ML0.toF D_a0) * γ_a0_poly.comp (Polynomial.C (ML0.toF D_a0)⁻¹ * Polynomial.X) := by
        ext j
        rw [polyMapSubring_coeff]
        have hcomp_c : ∀ {R : Type} [CommRing R] (P : Polynomial R) (c : R) (k : ℕ),
            (P.comp (Polynomial.C c * Polynomial.X)).coeff k = P.coeff k * c ^ k := by
          intro R _ P c k
          rw [Polynomial.comp_eq_sum_left]
          simp only [Polynomial.sum_def, mul_pow, ← Polynomial.C_pow]
          change Polynomial.lcoeff R k _ = _
          rw [map_sum]
          by_cases hk : k ∈ P.support
          · rw [Finset.sum_eq_single k]
            · change (Polynomial.C (P.coeff k) * (Polynomial.C (c ^ k) * Polynomial.X ^ k)).coeff k = _
              rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp
            · intro l _ hlk
              change (Polynomial.C (P.coeff l) * (Polynomial.C (c ^ l) * Polynomial.X ^ l)).coeff k = 0
              rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlk]
            · intro h; exact absurd hk h
          · rw [Finset.sum_eq_zero (fun l hl => by
                have hlk : l ≠ k := fun h => hk (h ▸ hl)
                change (Polynomial.C (P.coeff l) * (Polynomial.C (c ^ l) * Polynomial.X ^ l)).coeff k = 0
                rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hlk])]
            rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
        have hrhs : (Polynomial.C (ML0.toF D_a0) * γ_a0_poly.comp (Polynomial.C (ML0.toF D_a0)⁻¹ * Polynomial.X)).coeff j =
            ML0.toF D_a0 * (γ_a0_poly.coeff j * ((ML0.toF D_a0)⁻¹) ^ j) := by
          rw [Polynomial.coeff_C_mul]
          congr 1; exact hcomp_c γ_a0_poly (ML0.toF D_a0)⁻¹ j
        rw [hrhs]
        have hS_c : S_rf.coeff j = polyToRF _ D_L_poly * (γ_L.coeff j * ((polyToRF _ D_L_poly)⁻¹) ^ j) := by
          dsimp only [S_rf]; rw [Polynomial.coeff_C_mul]
          congr 1; exact hcomp_c γ_L (polyToRF (AdjoinRoot m) D_L_poly)⁻¹ j
        have hDL_e : ev_a0 ⟨polyToRF _ D_L_poly, (hpoly_ev D_L_poly).1⟩ = ML0.toF D_a0 := by
          rw [(hpoly_ev D_L_poly).2, hDa0_val]
        have hDLinv_e : ev_a0 ⟨(polyToRF _ D_L_poly)⁻¹, hDL_inv_R⟩ = (ML0.toF D_a0)⁻¹ := by
          have h1 : ev_a0 ⟨polyToRF _ D_L_poly, (hpoly_ev D_L_poly).1⟩ *
              ev_a0 ⟨(polyToRF _ D_L_poly)⁻¹, hDL_inv_R⟩ = 1 := by
            rw [← map_mul]
            have hsub : (⟨polyToRF _ D_L_poly, (hpoly_ev D_L_poly).1⟩ : R_a0) *
                ⟨(polyToRF _ D_L_poly)⁻¹, hDL_inv_R⟩ = 1 :=
              Subtype.ext (mul_inv_cancel₀ (mt (polyToRF_eq_zero_iff _).mp hD_L_ne))
            rw [hsub, map_one]
          rw [hDL_e] at h1; exact eq_inv_of_mul_eq_one_right h1
        have hγ_e : ev_a0 ⟨γ_L.coeff j, hγL_R j⟩ = γ_a0_poly.coeff j := by
          rw [← hγL_ev, polyMapSubring_coeff]
        have hsub_eq : (⟨S_rf.coeff j, hS_R j⟩ : R_a0) =
            ⟨polyToRF _ D_L_poly, (hpoly_ev D_L_poly).1⟩ *
              (⟨γ_L.coeff j, hγL_R j⟩ * ⟨(polyToRF _ D_L_poly)⁻¹, hDL_inv_R⟩ ^ j) := by
          apply Subtype.ext; exact hS_c
        rw [hsub_eq, map_mul, map_mul, map_pow, hDL_e, hγ_e, hDLinv_e]
      have hQ_ev : polyMapSubring ev_a0 Q_comp hQ_R =
          ((act (eG i) G).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).comp
            (Polynomial.C (ML0.toF D_a0) * γ_a0_poly.comp (Polynomial.C (ML0.toF D_a0)⁻¹ * Polynomial.X)) := by
        let P_R := liftPolyToSubring' ((act (eG i) G).map (polyToRF (AdjoinRoot m))) hAct_R
        let S_R := liftPolyToSubring' S_rf hS_R
        have h1 : (P_R.comp S_R).map ev_a0 = polyMapSubring ev_a0 Q_comp hQ_R := by
          ext j; rw [Polynomial.coeff_map, polyMapSubring_coeff]
          congr 1; apply Subtype.ext
          have hmap : (P_R.comp S_R).map R_a0.subtype = Q_comp := by
            rw [Polynomial.map_comp, liftPolyToSubring'_map, liftPolyToSubring'_map]
          have h2 := congrArg (fun p : Polynomial (RatFunc (AdjoinRoot m)) => p.coeff j) hmap
          rwa [Polynomial.coeff_map] at h2
        rw [← h1, Polynomial.map_comp]
        have hP_m : P_R.map ev_a0 = polyMapSubring ev_a0 ((act (eG i) G).map (polyToRF _)) hAct_R := by
          ext j; rw [Polynomial.coeff_map, polyMapSubring_coeff]
          congr 1; apply Subtype.ext
          have h2 := congrArg (fun p : Polynomial (RatFunc (AdjoinRoot m)) => p.coeff j) (liftPolyToSubring'_map _ hAct_R)
          rwa [Polynomial.coeff_map] at h2
        have hS_m : S_R.map ev_a0 = polyMapSubring ev_a0 S_rf hS_R := by
          ext j; rw [Polynomial.coeff_map, polyMapSubring_coeff]
          congr 1; apply Subtype.ext
          have h2 := congrArg (fun p : Polynomial (RatFunc (AdjoinRoot m)) => p.coeff j) (liftPolyToSubring'_map _ hS_R)
          rwa [Polynomial.coeff_map] at h2
        rw [hP_m, hS_m, hAct_ev, hS_ev]
      have hprod_ev : polyMapSubring ev_a0 Q_comp hQ_R =
          polyMapSubring ev_a0 (G.map (polyToRF (AdjoinRoot m))) hG_R *
            polyMapSubring ev_a0 K_q hKq_R := by
        rw [← polyMapSubring_mul ev_a0 hG_R hKq_R]
        ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
        congr 1; apply Subtype.ext; exact congrArg (fun p : Polynomial _ => p.coeff j) hK_q
      have hev_r := congrArg (Polynomial.eval r) (hQ_ev.symm.trans hprod_ev)
      rw [hG_ev, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          ← div_eq_inv_mul, Polynomial.eval_mul, hr_G, zero_mul] at hev_r
      exact hev_r
    -- Now prove the `con'` iff!
    have hcon'_iff : ∀ idx : Fin gs.galElems.length,
        let con' : List Bool :=
          match gs.geomFactors.head? with
          | none => gs.galElems.map fun _ => false
          | some G1 =>
              let G1_a0 := rfEvalBase L0 G1 gs.basePt
              let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
              let D_a0_inv := L0.inv D_a0
              let activeGals := (galElems.zip con).filterMap fun (γ, b) =>
                if b then some γ else none
              gs.galElems.map fun τ =>
                match R1.head? with
                | none => false
                | some r1 =>
                    activeGals.any fun γ =>
                      let γ_a0 := evalGalAtA0 γ
                      let z1 := L0.mul D_a0_inv r1
                      let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                      let τG1 := bivGalApply K' gs.minpoly τ G1
                      let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                      L0.isZero (polyEval L0 τG1_a0 γr1)
        con'.getD idx.val false = true ↔
          ∃ g : G_f, con.getD (eG.symm g).val false = true ∧
            (ML0.bivToF G1).map (Polynomial.mapRingHom (eL idx).toRingHom) = act g (ML0.bivToF G1) := by
      intro idx
      dsimp only
      rw [hG1_head]
      dsimp only
      cases hR1_hd : R1 with
      | nil => exact absurd hR1_hd hR1_ne
      | cons r1 r1_tl =>
        have hr1_mem : r1 ∈ R1 := by rw [hR1_hd]; exact List.mem_cons_self ..
        have hr1_roots : r1 ∈ gs.rootsW := (List.mem_filter.mp hr1_mem).1
        have hr1_v : ML0.valid r1 := hgs_roots_v r1 hr1_roots
        have hr1_root_G1 : ((ML0.bivToF G1).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval (ML0.toF r1) = 0 := by
          have h1 := (List.mem_filter.mp hr1_mem).2
          have ⟨hev_eq, hev_v⟩ := ML0.polyToF_eval hG1a0_v hr1_v
          rw [← hG1a0_eq, ← hev_eq]
          exact (ML0.isZero_iff hev_v).mp h1
        have hr1_root_Fmon : ((ML0.bivToF FmonL).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval (ML0.toF r1) = 0 := by
          obtain ⟨k, hk⟩ := hG1a0_dvd
          rw [hk, Polynomial.eval_mul, hG1a0_eq, hr1_root_G1, zero_mul]
        -- Simplify `con'.getD idx.val false`:
        have hgetD : (gs.galElems.map fun τ =>
            match R1.head? with
            | none => false
            | some r1 =>
                ((galElems.zip con).filterMap fun (γ, b) => if b then some γ else none).any fun γ =>
                  let γ_a0 := evalGalAtA0 γ
                  let z1 := L0.mul (L0.inv D_a0) r1
                  let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                  let τG1 := bivGalApply K' gs.minpoly τ G1
                  let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                  L0.isZero (polyEval L0 τG1_a0 γr1)).getD idx.val false =
            ((galElems.zip con).filterMap fun (γ, b) => if b then some γ else none).any fun γ =>
              let γ_a0 := evalGalAtA0 γ
              let z1 := L0.mul (L0.inv D_a0) r1
              let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
              let τG1 := bivGalApply K' gs.minpoly gs.galElems[idx] G1
              let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
              L0.isZero (polyEval L0 τG1_a0 γr1) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem idx.isLt, Option.map_some, Option.getD_some,
            hR1_hd, List.head?_cons]
          rfl
        rw [hgetD, List.any_eq_true]
        -- `bivGalApply K' gs.minpoly gs.galElems[idx] G1` equals `(ML0.bivToF G1).map (mapRingHom (eL idx))`:
        have hτ_act : ∀ p : Poly (s'.Elem α₀), ML0.valid p →
            ML0.valid (polyMod K' (polyComp K' p gs.galElems[idx]) gs.minpoly) ∧
            ML0.toF (polyMod K' (polyComp K' p gs.galElems[idx]) gs.minpoly) = (eL idx) (ML0.toF p) := by
          intro p hp
          have hσ_v : ML0.valid gs.galElems[idx] := hgs_gal_v _ (List.getElem_mem idx.isLt)
          obtain ⟨hcomp_v, hcomp_eq⟩ := M'.polyComp_spec hp.1 hσ_v.1
          have hdm := M'.polyDivMod_spec hcomp_v hm_v hm_mon.ne_zero
          rcases hmod : polyDivMod K' (polyComp K' p gs.galElems[idx]) gs.minpoly with ⟨q, r⟩
          rw [hmod] at hdm
          obtain ⟨_, hr_v, hq_eq, hr_deg⟩ := hdm
          have hr_valid : ML0.valid (polyMod K' (polyComp K' p gs.galElems[idx]) gs.minpoly) := by
            unfold polyMod; rw [hmod]; exact ⟨hr_v, hr_deg⟩
          refine ⟨hr_valid, ?_⟩
          change AdjoinRoot.mk m (M'.polyToF (polyMod K' (polyComp K' p gs.galElems[idx]) gs.minpoly)) =
            (eL idx) (AdjoinRoot.mk m (M'.polyToF p))
          have hmk_r : AdjoinRoot.mk m (M'.polyToF r) = AdjoinRoot.mk m ((M'.polyToF p).comp (M'.polyToF gs.galElems[idx])) := by
            rw [← hcomp_eq, ← hq_eq, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add]
          unfold polyMod; rw [hmod, hmk_r]
          have haux : ∀ u : Polynomial F', (eL idx) (AdjoinRoot.mk m u) =
              AdjoinRoot.mk m (u.comp (M'.polyToF gs.galElems[idx])) := by
            intro u; induction u using Polynomial.induction_on' with
            | add u₁ u₂ ih₁ ih₂ => simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
            | monomial k c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
                    map_mul, map_pow, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, heL idx,
                    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
                    map_mul, map_pow, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
          exact (haux (M'.polyToF p)).symm
        obtain ⟨hτG1_v, hτG1_eq⟩ := bivGalApply_spec_alg M' hm_v hm_mon
          (hgs_gal_v _ (List.getElem_mem idx.isLt)) (eL idx).toAlgHom hτ_act G1 hG1_v
        obtain ⟨hτG1a0_v, hτG1a0_eq⟩ := rfEvalBase_spec ML0 hτG1_v hgs_a0_v
        -- Helper: for any `i : Fin galElems.length`, the test on `galElems[i]` holds iff `τ(G1) = act (eG i) G1`:
        have htest_iff : ∀ i : Fin galElems.length,
            let γ := galElems[i]
            let γ_a0 := evalGalAtA0 γ
            let z1 := L0.mul (L0.inv D_a0) r1
            let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
            let τG1 := bivGalApply K' gs.minpoly gs.galElems[idx] G1
            let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
            L0.isZero (polyEval L0 τG1_a0 γr1) = true ↔
              (ML0.bivToF G1).map (Polynomial.mapRingHom (eL idx).toRingHom) = act (eG i) (ML0.bivToF G1) := by
          intro i
          obtain ⟨γ_a0_poly, hγa0_v, hγa0_eq, hγa0_root⟩ := hgal_reg i
          have hz1_v : ML0.valid (L0.mul (L0.inv D_a0) r1) := ML0.valid_mul (ML0.valid_inv hDa0_v) hr1_v
          have hz1_eq : ML0.toF (L0.mul (L0.inv D_a0) r1) = ML0.toF r1 / ML0.toF D_a0 := by
            rw [ML0.toF_mul (ML0.valid_inv hDa0_v) hr1_v, ML0.toF_inv hDa0_v, div_eq_inv_mul]
          obtain ⟨hpe_eq, hpe_v⟩ := ML0.polyToF_eval hγa0_v hz1_v
          have hγr1_v : ML0.valid (L0.mul D_a0 (polyEval L0 (evalGalAtA0 galElems[i]) (L0.mul (L0.inv D_a0) r1))) :=
            ML0.valid_mul hDa0_v hpe_v
          have hγr1_eq : ML0.toF (L0.mul D_a0 (polyEval L0 (evalGalAtA0 galElems[i]) (L0.mul (L0.inv D_a0) r1))) =
              ML0.toF D_a0 * γ_a0_poly.eval (ML0.toF r1 / ML0.toF D_a0) := by
            rw [ML0.toF_mul hDa0_v hpe_v, hpe_eq, hγa0_eq, hz1_eq]
          obtain ⟨hev_τ_eq, hev_τ_v⟩ := ML0.polyToF_eval hτG1a0_v hγr1_v
          dsimp only
          erw [ML0.isZero_iff hev_τ_v, hev_τ_eq, hτG1a0_eq, hτG1_eq, hγr1_eq]
          have hact_root_γr1 : ((act (eG i) (ML0.bivToF G1)).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).eval
              (ML0.toF D_a0 * γ_a0_poly.eval (ML0.toF r1 / ML0.toF D_a0)) = 0 :=
            hγa0_root (ML0.toF r1) hr1_root_Fmon (ML0.bivToF G1) (List.mem_map.mpr ⟨G1, hG1_mem, rfl⟩) hr1_root_G1
          constructor
          · intro h0
            -- Both `τ(G1)` and `act (eG i) G1` are in `gs.geomFactors.map ML0.bivToF`!
            -- First show `τ(G1) ∈ gs.geomFactors.map ML0.bivToF`:
            have hτG1_in : (ML0.bivToF G1).map (Polynomial.mapRingHom (eL idx).toRingHom) ∈
                gs.geomFactors.map ML0.bivToF :=
              hτ_mem (eL idx) (ML0.bivToF G1) (List.mem_map.mpr ⟨G1, hG1_mem, rfl⟩)
            have hact_in : act (eG i) (ML0.bivToF G1) ∈ gs.geomFactors.map ML0.bivToF :=
              hact_mem (eG i) (ML0.bivToF G1) (List.mem_map.mpr ⟨G1, hG1_mem, rfl⟩)
            -- Two distinct elements of `gs.geomFactors.map ML0.bivToF` cannot share a root at `a₀`!
            by_contra hne
            -- `τ(G1) * act (eG i) G1 ∣ FmonL`:
            have hmul_dvd : (ML0.bivToF G1).map (Polynomial.mapRingHom (eL idx).toRingHom) *
                act (eG i) (ML0.bivToF G1) ∣ ML0.bivToF FmonL := by
              rw [← hgf_prod]
              have hprod_eq : (gs.geomFactors.map ML0.bivToF).prod =
                  ∏ x ∈ (gs.geomFactors.map ML0.bivToF).toFinset, x := by
                simpa using (List.prod_toFinset id hgf_mapped_nodup).symm
              rw [hprod_eq]
              have hsub : {(ML0.bivToF G1).map (Polynomial.mapRingHom (eL idx).toRingHom),
                  act (eG i) (ML0.bivToF G1)} ⊆ (gs.geomFactors.map ML0.bivToF).toFinset := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [List.mem_toFinset]; rcases hx with rfl | rfl <;> assumption
              have hd := Finset.prod_dvd_prod_of_subset _ _ id hsub
              rwa [Finset.prod_pair hne] at hd
            have hsep_pair := (Polynomial.map_dvd (Polynomial.evalRingHom (ML0.toF gs.basePt)) hmul_dvd)
            rw [Polynomial.map_mul] at hsep_pair
            have hpair_sep : (((ML0.bivToF G1).map (Polynomial.mapRingHom (eL idx).toRingHom)).map
                (Polynomial.evalRingHom (ML0.toF gs.basePt)) *
                (act (eG i) (ML0.bivToF G1)).map (Polynomial.evalRingHom (ML0.toF gs.basePt))).Separable :=
              hFmonL_a0_sep.of_dvd hsep_pair
            have hcop := isCoprime_of_mul_separable hpair_sep
            obtain ⟨u, v, huv⟩ := hcop
            have hev1 := congrArg (Polynomial.eval (ML0.toF D_a0 * γ_a0_poly.eval (ML0.toF r1 / ML0.toF D_a0))) huv
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
              hact_root_γr1, mul_zero, add_zero] at hev1
            erw [h0] at hev1
            rw [mul_zero] at hev1
            exact zero_ne_one hev1
          · intro heq; erw [heq]; exact hact_root_γr1
        -- Relate `activeGals` membership to `∃ i : Fin galElems.length, con.getD i.val false = true`:
        constructor
        · rintro ⟨γ, hγ_act, hγ_test⟩
          rw [List.mem_filterMap] at hγ_act
          obtain ⟨⟨γ', b⟩, hzip, hif⟩ := hγ_act
          dsimp only at hif
          split_ifs at hif with hb
          · cases hif
            obtain ⟨k, hk_lt, hget⟩ := List.mem_iff_getElem.mp hzip
            have hk_gal : k < galElems.length := by
              have := List.length_zip (l₁ := galElems) (l₂ := con); omega
            have hk_con : k < con.length := by
              have := List.length_zip (l₁ := galElems) (l₂ := con); omega
            have hγ_eq : galElems[k] = γ := by
              have := congrArg Prod.fst hget; simpa [List.getElem_zip] using this
            have hb_eq : con[k] = true := by
              have := congrArg Prod.snd hget; simpa [List.getElem_zip, hb] using this
            refine ⟨eG ⟨k, hk_gal⟩, ?_, ?_⟩
            · rw [Equiv.symm_apply_apply]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_con, Option.getD_some]
              exact hb_eq
            · exact (htest_iff ⟨k, hk_gal⟩).mp (by simpa [hγ_eq] using hγ_test)
        · rintro ⟨g, hg_con, hg_eq⟩
          let i := eG.symm g
          have hi_con : i.val < con.length := by
            have hcl : con.length = galElems.length := hwf.con_length
            rw [hcl]; exact i.isLt
          have hcon_i : con[i.val] = true := by
            have hg_con' : con.getD i.val false = true := hg_con
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_con, Option.getD_some] at hg_con'
            exact hg_con'
          refine ⟨galElems[i], ?_, (htest_iff i).mpr (by simpa [i] using hg_eq)⟩
          rw [List.mem_filterMap]
          refine ⟨(galElems[i], true), ?_, by simp⟩
          have hzip_lt : i.val < (galElems.zip con).length := by
            have hcl : con.length = galElems.length := hwf.con_length
            rw [List.length_zip, hcl, min_self]; exact i.isLt
          have hmem := List.getElem_mem hzip_lt
          simpa [List.getElem_zip, hcon_i] using hmem
    -- Now assemble `TowerStratumWFAt`, `CoverDefinedOfNZ`, `towerDenoms`, and `badList` validity!
    -- Validity of every candidate in `badList`:
    have hD_a0_res_v : M'.valid da0Norm :=
      (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v hDa0_v.1).1
    have hFmon_a0_v : ML0.PolyValid Fmon_a0 := (rfEvalBase_spec ML0 hFmonL_v hgs_a0_v).1
    have hdiscFa0_v : ML0.valid discFa0 :=
      (ML0.polyResultant_spec (algebraMap (AdjoinRoot m) (AlgebraicClosure (AdjoinRoot m)))
        hFmon_a0_v (ML0.polyValid_deriv hFmon_a0_v)).1
    have hdiscFa0Norm_v : M'.valid discFa0Norm :=
      (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v hdiscFa0_v.1).1
    have hdiscGS_v : M'.valid discGS :=
      (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v (M'.polyValid_deriv hm_v)).1
    have hdiscCov_v : MF.valid discCov :=
      (MF.polyResultant_spec (algebraMap (RatFunc F') (AlgebraicClosure (RatFunc F')))
        htrim_v (MF.polyValid_deriv htrim_v)).1
    have hcGal_v : M'.PolyValid cGal :=
      (cGal_divisibility M' D df hD_v hD_ne galElems (fun γ hγ => (hwf.gal_valid γ hγ).1)).1
    have hwit_v : ∀ w ∈ gs.witnesses, ML0.valid w := by
      rw [hgs_wit_eq, hG1_head]
      exact fun w hw => (ostrowskiWitnesses_valid_nonzero ML0 hG1_v hgs_a0_v hgs_roots_v w hw).1
    have hbad_valid : ∀ b ∈ (discGS :: da0Norm :: discFa0Norm ::
        polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
        elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
        elemDenoms eng.K₀ B' discFa0Norm ++
        witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++
        (polyDenoms eng.K₀ B' gs.minpoly ++
          gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
          polyDenoms eng.K₀ B' gs.basePt ++
          gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
          gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
          gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
          nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
          coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
          galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
          polyDenoms eng.K₀ B' D ++
          polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
          polyDenoms eng.K₀ B' cGal) ++
        towerDenoms eng.K₀ B'), M'.valid b := by
      have hpolyLC_v : ∀ p : Poly (s'.Elem α₀), M'.PolyValid p → M'.valid (polyLC K' p) := by
        intro p hp
        dsimp only [polyLC]
        have ht := M'.polyValid_trim hp
        cases h : polyTrim K' p with
        | nil => exact M'.valid_zero
        | cons a tl =>
            have hmem : (a :: tl).getLastD K'.zero ∈ polyTrim K' p := by
              rw [h]
              have haux : ∀ (l : Poly (s'.Elem α₀)) (x : s'.Elem α₀), (x :: l).getLastD K'.zero ∈ x :: l := by
                intro l; induction l with
                | nil => intro x; exact List.mem_cons_self ..
                | cons y tl' ih => intro x; exact List.mem_cons_of_mem _ (ih y)
              exact haux tl a
            exact ht _ hmem
      have hpolyDen_v : ∀ p : Poly (s'.Elem α₀), M'.PolyValid p → ∀ d ∈ polyDenoms eng.K₀ B' p, M'.valid d := by
        intro p hp d hd
        rcases List.mem_flatMap.mp hd with ⟨c, hc, hdc⟩
        exact (elemDenoms_valid hB' c (hp c hc) d hdc).1
      intro b hb
      simp only [witNorms, nzLCs, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.not_mem_nil, or_false] at hb
      rcases hb with (((((((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd1) | hd2) | hd3) |
        ⟨w, hw, rfl⟩) | ⟨w, ⟨w0, hw0, rfl⟩, hd⟩) | ⟨u, hu, hlc⟩) | hgsD) | htd))
      · exact hdiscGS_v
      · exact hD_a0_res_v
      · exact hdiscFa0Norm_v
      · exact hpolyLC_v D hD_v
      · exact hpolyLC_v discCov.num hdiscCov_v.1
      · exact hpolyLC_v discCov.den hdiscCov_v.2.1
      · exact hpolyLC_v cGal hcGal_v
      · exact (elemDenoms_valid hB' discGS hdiscGS_v b hd1).1
      · exact (elemDenoms_valid hB' da0Norm hD_a0_res_v b hd2).1
      · exact (elemDenoms_valid hB' discFa0Norm hdiscFa0Norm_v b hd3).1
      · exact (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v (hwit_v w hw).1).1
      · exact (elemDenoms_valid hB' _
          (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hm_v (hwit_v w0 hw0).1).1 b hd).1
      · rcases hlc with rfl | rfl
        · exact hpolyLC_v u.num (hwf.nonzeros_valid u hu).1
        · exact hpolyLC_v u.den (hwf.nonzeros_valid u hu).2.1
      · rcases hgsD with (((((((((((h1 | ⟨g, hg, h2⟩) | h3) | ⟨r, hr, h4⟩) | ⟨w, hw, h5⟩) |
          ⟨G, hG, p, hp, q, hq, h6⟩) | ⟨u, hu, h7⟩) | ⟨u, hu, h8⟩) | ⟨γ, hγ, u, hu, h9⟩) | h10) | h11) | h12) | h13
        · exact hpolyDen_v gs.minpoly hm_v b h1
        · exact hpolyDen_v g (hgs_gal_v g hg).1 b h2
        · exact hpolyDen_v gs.basePt hgs_a0_v.1 b h3
        · exact hpolyDen_v r (hgs_roots_v r hr).1 b h4
        · exact hpolyDen_v w (hwit_v w hw).1 b h5
        · exact hpolyDen_v q ((hgf_all G hG).1 p hp q hq).1 b h6
        · rcases h7 with h7a | h7b
          · exact hpolyDen_v u.num (hwf.nonzeros_valid u hu).1 b h7a
          · exact hpolyDen_v u.den (hwf.nonzeros_valid u hu).2.1 b h7b
        · rcases h8 with h8a | h8b
          · exact hpolyDen_v u.num (hwf.cover_valid u hu).1 b h8a
          · exact hpolyDen_v u.den (hwf.cover_valid u hu).2.1 b h8b
        · rcases h9 with h9a | h9b
          · exact hpolyDen_v u.num ((hwf.gal_valid γ hγ).1 u hu).1 b h9a
          · exact hpolyDen_v u.den ((hwf.gal_valid γ hγ).1 u hu).2.1 b h9b
        · exact hpolyDen_v D hD_v b h10
        · exact hpolyDen_v discCov.num hdiscCov_v.1 b h11
        · exact hpolyDen_v discCov.den hdiscCov_v.2.1 b h12
        · exact hpolyDen_v cGal hcGal_v b h13
      · exact (towerDenoms_valid hB' b htd).1
    have hbad_ok : ∀ b ∈ (discGS :: da0Norm :: discFa0Norm ::
        polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
        elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
        elemDenoms eng.K₀ B' discFa0Norm ++
        witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++
        (polyDenoms eng.K₀ B' gs.minpoly ++
          gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
          polyDenoms eng.K₀ B' gs.basePt ++
          gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
          gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
          gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
          nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
          coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
          galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
          polyDenoms eng.K₀ B' D ++
          polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
          polyDenoms eng.K₀ B' cGal) ++
        towerDenoms eng.K₀ B').filter (fun c => !K'.isZero c), M'.valid b ∧ M'.toF b ≠ 0 := by
      intro b hb
      obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
      have hv := hbad_valid b hb1
      refine ⟨hv, fun h0 => ?_⟩
      have hz : K'.isZero b = true := (M'.isZero_iff hv).mpr h0
      simp [hz] at hb2
    -- Prove `con_closed` for `stMain`:
    let con'_val : List Bool :=
      match gs.geomFactors.head? with
      | none => gs.galElems.map fun _ => false
      | some G1 =>
          let G1_a0 := rfEvalBase L0 G1 gs.basePt
          let R1 := gs.rootsW.filter fun r => L0.isZero (polyEval L0 G1_a0 r)
          let D_a0_inv := L0.inv D_a0
          let activeGals := (galElems.zip con).filterMap fun (γ, b) =>
            if b then some γ else none
          gs.galElems.map fun τ =>
            match R1.head? with
            | none => false
            | some r1 =>
                activeGals.any fun γ =>
                  let γ_a0 := evalGalAtA0 γ
                  let z1 := L0.mul D_a0_inv r1
                  let γr1 := L0.mul D_a0 (polyEval L0 γ_a0 z1)
                  let τG1 := bivGalApply K' gs.minpoly τ G1
                  let τG1_a0 := rfEvalBase L0 τG1 gs.basePt
                  L0.isZero (polyEval L0 τG1_a0 γr1)
    have hcon_closed_main : ∀ (i j k : Fin gs.galElems.length),
        AdjoinRoot.mk m ((M'.polyToF gs.galElems[j]).comp (M'.polyToF gs.galElems[i])) =
        AdjoinRoot.mk m ((M'.polyToF gs.galElems[k]).comp (M'.polyToF gs.galElems[j])) →
        con'_val.getD i.val false = con'_val.getD k.val false := by
      intro i j k heq
      have hcomm : eL i * eL j = eL j * eL k := by
        apply galEquiv_eq_of_root hm_mon
        rw [galEquiv_comp_root hm_mon (eL i) (eL j) _ _ (heL i) (heL j),
            galEquiv_comp_root hm_mon (eL j) (eL k) _ _ (heL j) (heL k)]
        exact heq
      -- `Con : G_f → Prop` is conjugacy-closed by `hwf.con_closed`:
      have hCon_closed : ∀ g h : G_f, con.getD (eG.symm g).val false = true →
          con.getD (eG.symm (h⁻¹ * g * h)).val false = true := by
        intro g h hg
        let ig := eG.symm g
        let ih := eG.symm h
        let ik := eG.symm (h⁻¹ * g * h)
        have hrel : eG ig * eG ih = eG ih * eG ik := by
          simp only [ig, ih, ik, Equiv.apply_symm_apply]
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        have hmk : AdjoinRoot.mk f ((MF.polyToF galElems[ih]).comp (MF.polyToF galElems[ig])) =
            AdjoinRoot.mk f ((MF.polyToF galElems[ik]).comp (MF.polyToF galElems[ih])) := by
          rw [← galEquiv_comp_root (m := f) hwf.cover_monic (eG ig) (eG ih) _ _ (heG ig) (heG ih),
              ← galEquiv_comp_root (m := f) hwf.cover_monic (eG ih) (eG ik) _ _ (heG ih) (heG ik), hrel]
        have hcc := hwf.con_closed ig ih ik hmk
        exact hcc.symm.trans hg
      apply Bool.eq_iff_iff.mpr
      have hi_iff := hcon'_iff i; dsimp only at hi_iff
      have hk_iff := hcon'_iff k; dsimp only at hk_iff
      change con'_val.getD i.val false = true ↔ con'_val.getD k.val false = true
      rw [hi_iff, hk_iff]
      constructor
      · intro hi
        exact hcon_conj_thm (fun g => con.getD (eG.symm g).val false = true) hCon_closed
          (eL i) (eL k) (eL j)⁻¹ (by rw [inv_inv, mul_assoc, hcomm, inv_mul_cancel_left]) hi
      · intro hk
        exact hcon_conj_thm (fun g => con.getD (eG.symm g).val false = true) hCon_closed
          (eL k) (eL i) (eL j) (by exact eq_mul_inv_of_mul_eq hcomm) hk
    have hstMain_wf : TowerStratumWFAt M₀
        { shape := s', tower := B',
          nonzeros := (discGS :: da0Norm :: discFa0Norm ::
            polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
            elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
            elemDenoms eng.K₀ B' discFa0Norm ++
            witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++
            (polyDenoms eng.K₀ B' gs.minpoly ++
              gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
              polyDenoms eng.K₀ B' gs.basePt ++
              gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
              gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
              gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
              nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
              coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
              galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
              polyDenoms eng.K₀ B' D ++
              polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
              polyDenoms eng.K₀ B' cGal) ++
            towerDenoms eng.K₀ B').filter (fun c => !K'.isZero c),
          coverPoly := gs.minpoly, galElems := gs.galElems, con := con'_val } F' M' := by
      refine ⟨hB', fun b hb => (hbad_ok b hb).1, fun b hb => (hbad_ok b hb).2,
        hm_v, hm_mon, hm_irred, hm_sep, hgs_gal_v, hgs_gal_splits, hgs_gal_nd, hgs_gal_len, ?_, hcon_closed_main⟩
      dsimp only [con'_val]
      rw [hG1_head]; simp
    have hstMain_cov : CoverDefinedOfNZ engM
        { shape := s', tower := B',
          nonzeros := (discGS :: da0Norm :: discFa0Norm ::
            polyLC K' D :: polyLC K' discCov.num :: polyLC K' discCov.den :: polyLC K' cGal ::
            elemDenoms eng.K₀ B' discGS ++ elemDenoms eng.K₀ B' da0Norm ++
            elemDenoms eng.K₀ B' discFa0Norm ++
            witNorms ++ witNorms.flatMap (elemDenoms eng.K₀ B') ++ nzLCs ++
            (polyDenoms eng.K₀ B' gs.minpoly ++
              gs.galElems.flatMap (polyDenoms eng.K₀ B') ++
              polyDenoms eng.K₀ B' gs.basePt ++
              gs.rootsW.flatMap (polyDenoms eng.K₀ B') ++
              gs.witnesses.flatMap (polyDenoms eng.K₀ B') ++
              gs.geomFactors.flatMap (fun G => G.flatMap (fun p => p.flatMap (polyDenoms eng.K₀ B'))) ++
              nonzeros.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
              coverPoly.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den) ++
              galElems.flatMap (fun γ => γ.flatMap (fun u => polyDenoms eng.K₀ B' u.num ++ polyDenoms eng.K₀ B' u.den)) ++
              polyDenoms eng.K₀ B' D ++
              polyDenoms eng.K₀ B' discCov.num ++ polyDenoms eng.K₀ B' discCov.den ++
              polyDenoms eng.K₀ B' cGal) ++
            towerDenoms eng.K₀ B').filter (fun c => !K'.isZero c),
          coverPoly := gs.minpoly, galElems := gs.galElems, con := con'_val } :=
      coverDefinedOfNZ_of_denoms hstMain_wf
        (fun c hc d hd => List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))))))))))))), by
          have hdv := elemDenoms_valid hB' c (hm_v c hc) d hd
          have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          change (!K'.isZero d) = true; rw [hz]; rfl⟩)
        (fun g hg c hc d hd => List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨g, hg, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)))))))))))))), by
          have hdv := elemDenoms_valid hB' c ((hgs_gal_v g hg).1 c hc) d hd
          have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          change (!K'.isZero d) = true; rw [hz]; rfl⟩)
    refine ⟨hm_v, hm_irred, G1, eG, eL, act, H, hH_norm, hG1_head, hG1_mem, heG, heL,
      hact_one, hact_mul, hact_mem, hact_trans, hact_comm, hH_iff, hH_card,
      hact_root, hcon'_iff, hstMain_wf, hstMain_cov, ?_, hbad_ok⟩
    · -- `∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros`
      intro d hd
      have hdv := towerDenoms_valid hB' d hd
      refine List.mem_filter.mpr ⟨List.mem_append_right _ hd, ?_⟩
      have hz : K'.isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      change (!K'.isZero d) = true; rw [hz]; rfl

end FODecide.FinFields
