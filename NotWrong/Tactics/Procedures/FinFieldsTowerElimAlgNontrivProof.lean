/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerElimAlgProof

/-!
# Quantifier Elimination on Algebraic Steps (`.alg`): Nontrivial-Cover Open Branch

Proves `elimExAlg_nontriv_main_spec`: open-branch correctness for `.alg` strata with nontrivial
cover (`¬ galElems.length ≤ 1`), including:
- Galois-invariance descent of `prodCovL1` to `prodCovK' : Poly (s'.Elem α₀)`,
- `compPoly = lcm(g, prodCovK')` separability and splitting,
- conjugacy-class invariance (`con_closed`) of the projected `con'`,
- pointwise equivalence and covering on `stMain`.
-/

@[expose] public section

namespace FODecide.FinFields

/-- Two monic separable polynomials of the same degree over a field `L` such that every root of `p`
in `AlgebraicClosure L` is a root of `q` are equal. -/
private lemma monic_sep_eq_of_roots_subset {L : Type*} [Field L] {p q : Polynomial L}
    (hp_mon : p.Monic) (hq_mon : q.Monic) (hp_sep : p.Separable) (hq_sep : q.Separable)
    (hdeg : p.natDegree = q.natDegree)
    (hroots : ∀ α : AlgebraicClosure L,
      (p.map (algebraMap L (AlgebraicClosure L))).eval α = 0 →
      (q.map (algebraMap L (AlgebraicClosure L))).eval α = 0) :
    p = q := by
  classical
  let i := algebraMap L (AlgebraicClosure L)
  have hp_map_mon : (p.map i).Monic := hp_mon.map i
  have hq_map_mon : (q.map i).Monic := hq_mon.map i
  have hp_nd : (p.map i).roots.Nodup := Polynomial.nodup_roots hp_sep.map
  have hq_nd : (q.map i).roots.Nodup := Polynomial.nodup_roots hq_sep.map
  have hp_card : (p.map i).roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hp_nd, (IsAlgClosed.splits (p.map i)).natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective i.injective]
  have hq_card : (q.map i).roots.toFinset.card = q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hq_nd, (IsAlgClosed.splits (q.map i)).natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map_eq_of_injective i.injective]
  have hsub : (p.map i).roots.toFinset ⊆ (q.map i).roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_map_mon.ne_zero]
    exact hroots α ((Polynomial.mem_roots hp_map_mon.ne_zero).mp (Multiset.mem_toFinset.mp hα))
  have hfin_eq : (p.map i).roots.toFinset = (q.map i).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hp_card, hq_card, hdeg])
  have hroots_eq : (p.map i).roots = (q.map i).roots := by
    rw [Multiset.ext]; intro α
    by_cases hα : α ∈ (p.map i).roots
    · have hαq : α ∈ (q.map i).roots :=
        Multiset.mem_toFinset.mp (hfin_eq ▸ Multiset.mem_toFinset.mpr hα)
      rw [Multiset.nodup_iff_count_eq_one.mp hp_nd α hα,
          Multiset.nodup_iff_count_eq_one.mp hq_nd α hαq]
    · have hαq : α ∉ (q.map i).roots := fun h =>
        hα (Multiset.mem_toFinset.mp (hfin_eq.symm ▸ Multiset.mem_toFinset.mpr h))
      rw [Multiset.count_eq_zero.mpr hα, Multiset.count_eq_zero.mpr hαq]
  have hp_prod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_map_mon
    (IsAlgClosed.splits (p.map i)).natDegree_eq_card_roots.symm
  have hq_prod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_map_mon
    (IsAlgClosed.splits (q.map i)).natDegree_eq_card_roots.symm
  have hmap_eq : p.map i = q.map i := by rw [← hp_prod, hroots_eq, hq_prod]
  exact Polynomial.map_injective i i.injective hmap_eq

/-- Monic + separable + root-union characterization of one `lcm` step `f₁ * (f₂ / gcd(f₁, f₂))`. -/
private lemma polyLcm_monic_roots {α : Type} {K : CompField α} {F : Type} [Field F]
    (M : CompFieldModel K F) {f₁ f₂ : Poly α}
    (hf₁_v : M.PolyValid f₁) (hf₂_v : M.PolyValid f₂)
    (hf₁_mon : (M.polyToF f₁).Monic) (hf₂_mon : (M.polyToF f₂).Monic)
    (hf₁_sep : (M.polyToF f₁).Separable) (hf₂_sep : (M.polyToF f₂).Separable) :
    let prodF := polyMul K f₁ (polyDiv K f₂ (polyGcd K f₁ f₂))
    M.PolyValid prodF ∧ (M.polyToF prodF).Monic ∧ (M.polyToF prodF).Separable ∧
    M.polyToF f₁ ∣ M.polyToF prodF ∧ M.polyToF f₂ ∣ M.polyToF prodF ∧
    ∀ α : AlgebraicClosure F,
      ((M.polyToF prodF).map (algebraMap F (AlgebraicClosure F))).eval α = 0 ↔
        ((M.polyToF f₁).map (algebraMap F (AlgebraicClosure F))).eval α = 0 ∨
        ((M.polyToF f₂).map (algebraMap F (AlgebraicClosure F))).eval α = 0 := by
  intro prodF
  obtain ⟨hv, hne, hsep, hdvd1, hdvd2⟩ :=
    polyLcm_sep_dvd M hf₁_v hf₂_v hf₁_mon.ne_zero hf₂_mon.ne_zero hf₁_sep hf₂_sep
  let g := polyGcd K f₁ f₂
  obtain ⟨hg_v, hg_dvd1, hg_dvd2, _, hg_mon_fn⟩ := M.polyGcd_spec hf₁_v hf₂_v
  have hg_mon : (M.polyToF g).Monic := hg_mon_fn (Or.inl hf₁_mon.ne_zero)
  let q := polyDiv K f₂ g
  obtain ⟨hq_v, _, hdiv_eq, hr_deg⟩ := M.polyDivMod_spec hf₂_v hg_v hg_mon.ne_zero
  change M.polyToF q * M.polyToF g + M.polyToF (polyMod K f₂ g) = M.polyToF f₂ at hdiv_eq
  change M.polyToF (polyMod K f₂ g) = 0 ∨ (M.polyToF (polyMod K f₂ g)).natDegree < (M.polyToF g).natDegree at hr_deg
  have hmod0 : M.polyToF (polyMod K f₂ g) = 0 := by
    obtain ⟨c, hc⟩ := hg_dvd2
    have hdiv : M.polyToF g ∣ M.polyToF (polyMod K f₂ g) := ⟨c - M.polyToF q, by
      rw [mul_sub, ← hc, ← hdiv_eq]; ring⟩
    rcases hr_deg with h0 | hlt
    · exact h0
    · by_contra hne_r
      exact absurd (Polynomial.natDegree_le_of_dvd hdiv hne_r) (not_le.mpr hlt)
  have hf₂_eq : M.polyToF f₂ = M.polyToF g * M.polyToF q := by
    rw [← hdiv_eq, hmod0, add_zero, mul_comm]
  have hq_mon : (M.polyToF q).Monic := by
    have hlc : (M.polyToF f₂).leadingCoeff = (M.polyToF g).leadingCoeff * (M.polyToF q).leadingCoeff := by
      rw [hf₂_eq, Polynomial.leadingCoeff_mul]
    rw [hf₂_mon.leadingCoeff, hg_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hprod_eq : M.polyToF prodF = M.polyToF f₁ * M.polyToF q := M.polyToF_mul hf₁_v hq_v
  have hprod_mon : (M.polyToF prodF).Monic := by rw [hprod_eq]; exact hf₁_mon.mul hq_mon
  refine ⟨hv, hprod_mon, hsep, hdvd1, hdvd2, fun α => ?_⟩
  constructor
  · intro hα
    rw [hprod_eq, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hα
    rcases hα with h1 | h2
    · exact Or.inl h1
    · right
      rw [hf₂_eq, Polynomial.map_mul, Polynomial.eval_mul, h2, mul_zero]
  · rintro (h1 | h2)
    · obtain ⟨c, hc⟩ := hdvd1
      rw [hc, Polynomial.map_mul, Polynomial.eval_mul, h1, zero_mul]
    · obtain ⟨c, hc⟩ := hdvd2
      rw [hc, Polynomial.map_mul, Polynomial.eval_mul, h2, zero_mul]

/-- Helper: evaluating `polyMapSubring ψ P` at `α = ψ θ` equals `ψ (P.eval θ)`. -/
private lemma polyMapSubring_eval_eq {F K : Type*} [CommRing F] [CommRing K]
    {R : Subring F} (ψ : R →+* K) (P : Polynomial F) (hP : ∀ j, P.coeff j ∈ R)
    {θ : F} (hθ : θ ∈ R) {α : K} (hα : ψ ⟨θ, hθ⟩ = α) :
    ∃ hmem : P.eval θ ∈ R, (polyMapSubring ψ P hP).eval α = ψ ⟨P.eval θ, hmem⟩ := by
  have hmem : P.eval θ ∈ R := by
    rw [Polynomial.eval_eq_sum_range]
    exact R.sum_mem fun k _ => R.mul_mem (hP k) (pow_mem hθ k)
  refine ⟨hmem, ?_⟩
  have hdeg_le : (polyMapSubring ψ P hP).natDegree ≤ P.natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; rw [polyMapSubring_coeff]
    have hc0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
    rw [show (⟨P.coeff k, hP k⟩ : R) = 0 from Subtype.ext hc0, map_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
  have hsub : (⟨P.eval θ, hmem⟩ : R) =
      ∑ k ∈ Finset.range (P.natDegree + 1), ⟨P.coeff k, hP k⟩ * ⟨θ, hθ⟩ ^ k := by
    apply Subtype.ext; dsimp only; rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, polyMapSubring_coeff, hα]

/-- Helper: product of `X - C r` over a list `rs` is monic and has `natDegree = rs.length`. -/
private lemma list_prod_X_sub_C_monic_deg {L : Type*} [Field L] (rs : List L) :
    (rs.map fun r => (Polynomial.X : Polynomial L) - Polynomial.C r).prod.Monic ∧
    (rs.map fun r => (Polynomial.X : Polynomial L) - Polynomial.C r).prod.natDegree = rs.length := by
  induction rs with
  | nil => simp [Polynomial.monic_one]
  | cons r rest ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hmon : ((Polynomial.X : Polynomial L) - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      refine ⟨hmon.mul ih.1, ?_⟩
      rw [Polynomial.natDegree_mul hmon.ne_zero ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2, Nat.add_comm]

/-- Helper: `X - C r` is coprime to `P` over a field `L` iff `P.eval r ≠ 0`. -/
private lemma isCoprime_X_sub_C_of_eval_ne_zero {L : Type*} [Field L] (r : L) (P : Polynomial L)
    (h : P.eval r ≠ 0) : IsCoprime (Polynomial.X - Polynomial.C r) P :=
  (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr (fun hdvd => h (Polynomial.dvd_iff_isRoot.mp hdvd))

/-- Auxiliary: polynomial composition preserves coefficients in a subring `R'` and commutes with
`polyMapSubring φ'`. -/
private lemma polyMapSubring_comp_aux {F K : Type*} [CommRing F] [CommRing K] {R' : Subring F}
    (φ' : R' →+* K) (p q : Polynomial F) (hp : ∀ j, p.coeff j ∈ R') (hq : ∀ j, q.coeff j ∈ R') :
    ∃ hcomp : ∀ j, (p.comp q).coeff j ∈ R',
      polyMapSubring φ' (p.comp q) hcomp =
        (polyMapSubring φ' p hp).comp (polyMapSubring φ' q hq) := by
  have hpow_R : ∀ m j, (q ^ m).coeff j ∈ R' := by
    intro m; induction m with
    | zero => intro j; rw [pow_zero, Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
    | succ m ihm =>
        intro j; rw [pow_succ, Polynomial.coeff_mul]
        exact R'.sum_mem fun x _ => R'.mul_mem (ihm x.1) (hq x.2)
  have hpow_map : ∀ m (hm : ∀ j, (q ^ m).coeff j ∈ R'),
      polyMapSubring φ' (q ^ m) hm = (polyMapSubring φ' q hq) ^ m := by
    intro m; induction m with
    | zero =>
        intro hm
        rw [pow_zero (polyMapSubring φ' q hq), ← polyMapSubring_one φ']
        ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
    | succ m ihm =>
        intro hm
        have hmul := polyMapSubring_mul φ' (hpow_R m) hq
        rw [pow_succ (polyMapSubring φ' q hq) m, ← ihm (hpow_R m), ← hmul]
        ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1
  have hcomp_R : ∀ j, (p.comp q).coeff j ∈ R' := by
    intro j
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    have hlc : (∑ x ∈ p.support, Polynomial.C (p.coeff x) * q ^ x).coeff j =
        ∑ x ∈ p.support, (Polynomial.C (p.coeff x) * q ^ x).coeff j :=
      map_sum (Polynomial.lcoeff F j) _ _
    rw [hlc]
    refine R'.sum_mem fun k _ => ?_
    rw [Polynomial.coeff_C_mul]
    exact R'.mul_mem (hp k) (hpow_R k j)
  refine ⟨hcomp_R, ?_⟩
  ext j
  rw [polyMapSubring_coeff, Polynomial.comp_eq_sum_left (p := polyMapSubring φ' p hp), Polynomial.sum_def]
  have hc1 : (∑ x ∈ (polyMapSubring φ' p hp).support,
      Polynomial.C ((polyMapSubring φ' p hp).coeff x) * (polyMapSubring φ' q hq) ^ x).coeff j =
      ∑ x ∈ (polyMapSubring φ' p hp).support,
        (Polynomial.C ((polyMapSubring φ' p hp).coeff x) * (polyMapSubring φ' q hq) ^ x).coeff j :=
    map_sum (Polynomial.lcoeff K j) _ _
  rw [hc1]
  have hsub_supp : (polyMapSubring φ' p hp).support ⊆ p.support := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk ⊢
    intro h0; apply hk; rw [polyMapSubring_coeff]
    rw [show (⟨p.coeff k, hp k⟩ : R') = 0 from Subtype.ext h0, map_zero]
  rw [Finset.sum_subset hsub_supp (fun k _ hk => by
    rw [Polynomial.notMem_support_iff] at hk; simp [hk])]
  have hsum_R : (⟨(p.comp q).coeff j, hcomp_R j⟩ : R') =
      ∑ k ∈ p.support, ⟨p.coeff k, hp k⟩ * ⟨(q ^ k).coeff j, hpow_R k j⟩ := by
    apply Subtype.ext; dsimp only
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    have hlc : (∑ x ∈ p.support, Polynomial.C (p.coeff x) * q ^ x).coeff j =
        ∑ x ∈ p.support, (Polynomial.C (p.coeff x) * q ^ x).coeff j :=
      map_sum (Polynomial.lcoeff F j) _ _
    rw [hlc]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul]
  rw [hsum_R, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Polynomial.coeff_C_mul, polyMapSubring_coeff]
  congr 1
  rw [← hpow_map k (hpow_R k), polyMapSubring_coeff]

set_option maxHeartbeats 2400000 in
/-- Open-branch correctness for `.alg` strata with nontrivial cover (`¬ galElems.length ≤ 1`). -/
lemma elimExAlg_nontriv_main_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} (hB' : TowerWF M₀ B' F' M')
    {g : Poly (s'.Elem α₀)} (hg_v : M'.PolyValid g) (hg_mon : (M'.polyToF g).Monic)
    [hFactG : Fact (Irreducible (M'.polyToF g))] (hg_sep : (M'.polyToF g).Separable) (e_old : ℕ)
    (nonzeros : List (Poly (s'.Elem α₀)))
    (coverPoly : Poly (Poly (s'.Elem α₀))) (galElems : List (Poly (Poly (s'.Elem α₀))))
    (con : List Bool)
    (hwf : TowerStratumWFAt M₀
      (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con)
      (AdjoinRoot (M'.polyToF g)) (M'.extFieldModel g hg_v))
    (hcov : CoverDefinedOfNZ engM
      (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con)) :
    let st : TowerStratum α₀ (n + 1) :=
      TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con
    let K' := B'.field eng.K₀
    let discG := polyResultant K' g (polyDeriv K' g)
    let resNZ := nonzeros.map fun u => polyResultant K' g u
    let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
      resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
      nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter fun b => !K'.isZero b
    let hBad0 := max (towerStratumHeight eng.elemHeight st)
      (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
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
    TowerStratumWFAt M₀ stMain F' M' ∧
    CoverDefinedOfNZ engM stMain ∧
    (∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros) ∧
    (∀ b ∈ badExtra ++ badList0, M'.valid b ∧ M'.toF b ≠ 0) ∧
    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      hM ≤ bound → ∀ (a : Fin n → K),
        (stMain.PointOn engM hK a →
          (stMain.Holds engM hK a ↔
            ∃ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) ∧ st.Holds engM hK (Fin.cons x₀ a))) ∧
        (∀ x₀ : K, st.PointOn engM hK (Fin.cons x₀ a) →
          TowerDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) →
          ∀ {R' : Subring F'} {φ' : R' →+* K}, TowerSpec engM hK hB' a R' φ' →
            (∀ b ∈ badExtra ++ badList0, ElemDefinedAt engM hK B' a b →
              ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0) →
            stMain.PointOn engM hK a)) := by
  have hg_irred : Irreducible (M'.polyToF g) := hFactG.out
  let st : TowerStratum α₀ (n + 1) :=
    TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con
  let K' := B'.field eng.K₀
  let discG := polyResultant K' g (polyDeriv K' g)
  let resNZ := nonzeros.map fun u => polyResultant K' g u
  let badList0 := (discG :: elemDenoms eng.K₀ B' discG ++ resNZ ++
    resNZ.flatMap (elemDenoms eng.K₀ B') ++ polyDenoms eng.K₀ B' g ++
    nonzeros.flatMap (polyDenoms eng.K₀ B') ++ towerDenoms eng.K₀ B').filter fun b => !K'.isZero b
  let hBad0 := max (towerStratumHeight eng.elemHeight st)
    (max (elemHeightTower eng.elemHeight discG) (listHeightTower eng.elemHeight resNZ))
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
  let Mg := M'.extFieldModel g hg_v
  -- =========================================================================
  -- PART 1: Splitting `g` over `F'` → `L1`, `prodCovL1` Galois descent → `prodCovK'`, `compPoly`.
  -- =========================================================================
  obtain ⟨hm1_v, hm1_irred, hm1_mon, hroots1_v, hroots1_splits, _,
    hsd1_gal_v, hsd1_splits, hsd1_nodup, _⟩ :=
    engM.splitTower_spec hB' g hg_v hg_mon.ne_zero hg_sep
  haveI : Fact (Irreducible (M'.polyToF sdG.minpoly)) := ⟨hm1_irred⟩
  let ML1 := M'.extFieldModel sdG.minpoly hm1_v
  have hm1_sep : (M'.polyToF sdG.minpoly).Separable :=
    separable_of_splits_nodup hm1_mon hm1_irred hsd1_nodup
      (by simpa only [List.map_map, Function.comp_def] using hsd1_splits)
  have hroots1_splits' : (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly)) =
      (sdG.roots.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sdG.minpoly))) -
          Polynomial.C (ML1.toF r)).prod := by
    simpa [hg_mon.leadingCoeff, ML1] using hroots1_splits
  -- Helper: for any field extension `E` of `F'` with a root `rE` of `g`, `ι_r : AdjoinRoot g →ₐ[F'] E`:
  have h_evalCov_L1 : ∀ r ∈ sdG.roots,
      ∃ (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sdG.minpoly)),
        ι (AdjoinRoot.root (M'.polyToF g)) = ML1.toF r ∧
        ML1.PolyValid (evalCovAt r) ∧
        ML1.polyToF (evalCovAt r) = (Mg.polyToF coverPoly).map ι.toRingHom ∧
        (ML1.polyToF (evalCovAt r)).Monic ∧ (ML1.polyToF (evalCovAt r)).Separable := by
    intro r hr
    have hr_v := hroots1_v r hr
    have hr_root : Polynomial.eval₂ (AdjoinRoot.of (M'.polyToF sdG.minpoly)) (ML1.toF r) (M'.polyToF g) = 0 := by
      rw [Polynomial.eval₂_eq_eval_map, hroots1_splits', Polynomial.eval_list_prod]
      refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    let ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sdG.minpoly) :=
      AdjoinRoot.liftAlgHom (M'.polyToF g) (Algebra.ofId F' (AdjoinRoot (M'.polyToF sdG.minpoly))) (ML1.toF r) hr_root
    have hι_mk : ∀ (p : Poly (s'.Elem α₀)) (hp : M'.PolyValid p),
        ML1.valid (polyMod K' (polyComp K' p r) sdG.minpoly) ∧
        ML1.toF (polyMod K' (polyComp K' p r) sdG.minpoly) = ι (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF p)) := by
      intro p hp
      have hcomp_v := M'.polyValid_comp hp hr_v.1
      obtain ⟨hmod_v, hmod_eq, hmod_deg⟩ := M'.polyMod_spec hcomp_v hm1_v hm1_mon.ne_zero
      refine ⟨⟨hmod_v, hmod_deg⟩, ?_⟩
      have hmk_mod : ML1.toF (polyMod K' (polyComp K' p r) sdG.minpoly) =
          AdjoinRoot.mk (M'.polyToF sdG.minpoly) (M'.polyToF (polyComp K' p r)) := by
        change AdjoinRoot.mk _ _ = _
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        obtain ⟨q, hq⟩ := hmod_eq; exact ⟨-q, by linear_combination -hq⟩
      rw [hmk_mod, M'.polyToF_comp hp hr_v.1]
      change AdjoinRoot.mk _ _ = AdjoinRoot.liftAlgHom (M'.polyToF g) _ _ _ (AdjoinRoot.mk _ (M'.polyToF p))
      simp only [AdjoinRoot.liftAlgHom, AlgHom.coe_mk]
      erw [AdjoinRoot.lift_mk]
      refine Polynomial.induction_on' (M'.polyToF p) (fun p1 p2 h1 h2 => ?_) (fun k c => ?_)
      · simp only [Polynomial.add_comp, map_add, Polynomial.eval₂_add, h1, h2]
      · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C, Polynomial.eval₂_monomial]
        rfl
    have hev_v : ML1.PolyValid (evalCovAt r) := by
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact (hι_mk c0 (hwf.cover_valid c0 hc0).1).1
    have hev_eq : ML1.polyToF (evalCovAt r) = (Mg.polyToF coverPoly).map ι.toRingHom := by
      have hlist : ∀ (cs : List (Poly (s'.Elem α₀))), (∀ c ∈ cs, Mg.valid c) →
          ML1.polyToF (cs.map fun c => polyMod K' (polyComp K' c r) sdG.minpoly) =
            (Mg.polyToF cs).map ι.toRingHom := by
        intro cs; induction cs with
        | nil => intro _; simp [CompFieldModel.polyToF]
        | cons c rest ih =>
            intro hcs
            have hc := hcs c (List.mem_cons_self ..)
            have hrest := ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
            simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
              Polynomial.map_mul, Polynomial.map_X, hrest]
            congr 2; exact (hι_mk c hc.1).2
      exact hlist coverPoly hwf.cover_valid
    refine ⟨ι, ?_, hev_v, hev_eq, ?_, ?_⟩
    · change AdjoinRoot.liftAlgHom (M'.polyToF g) _ _ _ (AdjoinRoot.mk (M'.polyToF g) Polynomial.X) = _
      simp only [AdjoinRoot.liftAlgHom, AlgHom.coe_mk]
      erw [AdjoinRoot.lift_mk]
      exact Polynomial.eval₂_X _ _
    · rw [hev_eq]; exact hwf.cover_monic.map ι.toRingHom
    · rw [hev_eq]; exact hwf.cover_sep.map
  -- Induction over `sdG.roots` for `prodCovL1`:
  have hprodL1_fold : ∀ (rs : List (Poly (s'.Elem α₀))), (∀ r ∈ rs, r ∈ sdG.roots) →
      ∀ (acc : Poly (Poly (s'.Elem α₀))),
        ML1.PolyValid acc → (ML1.polyToF acc).Monic → (ML1.polyToF acc).Separable →
        let res := rs.foldl (fun a r => let cov := evalCovAt r; polyMul L1 a (polyDiv L1 cov (polyGcd L1 a cov))) acc
        ML1.PolyValid res ∧ (ML1.polyToF res).Monic ∧ (ML1.polyToF res).Separable ∧
        (∀ r ∈ rs, ML1.polyToF (evalCovAt r) ∣ ML1.polyToF res) ∧
        (∀ α : AlgebraicClosure (AdjoinRoot (M'.polyToF sdG.minpoly)),
          ((ML1.polyToF res).map (algebraMap _ _)).eval α = 0 ↔
            ((ML1.polyToF acc).map (algebraMap _ _)).eval α = 0 ∨
            ∃ r ∈ rs, ((ML1.polyToF (evalCovAt r)).map (algebraMap _ _)).eval α = 0) := by
    intro rs
    induction rs with
    | nil =>
        intro _ acc hacc_v hacc_mon hacc_sep
        refine ⟨hacc_v, hacc_mon, hacc_sep, fun _ h => by simp at h, fun α => by simp⟩
    | cons r rest ih =>
        intro hrs acc hacc_v hacc_mon hacc_sep
        obtain ⟨_, _, hcov_v, _, hcov_mon, hcov_sep⟩ := h_evalCov_L1 r (hrs r (List.mem_cons_self ..))
        obtain ⟨hstep_v, hstep_mon, hstep_sep, hstep_dvd1, hstep_dvd2, hstep_roots⟩ :=
          polyLcm_monic_roots ML1 hacc_v hcov_v hacc_mon hcov_mon hacc_sep hcov_sep
        obtain ⟨hres_v, hres_mon, hres_sep, hres_dvd, hres_roots⟩ :=
          ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ hstep_v hstep_mon hstep_sep
        have hstep_dvd_res : ∀ (rs2 : List (Poly (s'.Elem α₀))), (∀ r' ∈ rs2, r' ∈ sdG.roots) →
            ∀ (init : Poly (Poly (s'.Elem α₀))), ML1.PolyValid init → (ML1.polyToF init).Monic → (ML1.polyToF init).Separable →
            ML1.polyToF init ∣ ML1.polyToF (rs2.foldl (fun a r0 => let cov := evalCovAt r0; polyMul L1 a (polyDiv L1 cov (polyGcd L1 a cov))) init) := by
          intro rs2; induction rs2 with
          | nil => intro _ _ _ _ _; exact dvd_refl _
          | cons r2 rest2 ih2 =>
              intro hrs2 init hi_v hi_mon hi_sep
              obtain ⟨_, _, hc2_v, _, hc2_mon, hc2_sep⟩ := h_evalCov_L1 r2 (hrs2 r2 (List.mem_cons_self ..))
              obtain ⟨hs2_v, hs2_mon, hs2_sep, hs2_dvd1, _, _⟩ :=
                polyLcm_monic_roots ML1 hi_v hc2_v hi_mon hc2_mon hi_sep hc2_sep
              exact dvd_trans hs2_dvd1 (ih2 (fun r' hr' => hrs2 r' (List.mem_cons_of_mem _ hr')) _ hs2_v hs2_mon hs2_sep)
        refine ⟨hres_v, hres_mon, hres_sep, ?_, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact dvd_trans hstep_dvd2 (hstep_dvd_res rest (fun r0 hr0 => hrs r0 (List.mem_cons_of_mem _ hr0)) _ hstep_v hstep_mon hstep_sep)
          · exact hres_dvd r' hr''
        · intro α
          simp only [List.foldl_cons]
          rw [hres_roots α, hstep_roots α]
          constructor
          · rintro ((h1 | h2) | ⟨r', hr', h3⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨r, List.mem_cons_self .., h2⟩
            · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h3⟩
          · rintro (h1 | ⟨r', hr', h2⟩)
            · exact Or.inl (Or.inl h1)
            · rcases List.mem_cons.mp hr' with rfl | hr''
              · exact Or.inl (Or.inr h2)
              · exact Or.inr ⟨r', hr'', h2⟩
  obtain ⟨hprodL1_v, hprodL1_mon, hprodL1_sep, hprodL1_dvd, hprodL1_roots⟩ :=
    hprodL1_fold sdG.roots (fun _ h => h) (polyOne L1) ML1.polyValid_one
      (by rw [ML1.polyToF_one]; exact Polynomial.monic_one)
      (by rw [ML1.polyToF_one]; exact Polynomial.separable_one)
  -- Galois descent of `prodCovL1` to `F'`: every `σ : L1 ≃ₐ[F'] L1` fixes `ML1.polyToF prodCovL1`!
  have hprodL1_gal_inv : ∀ σ : AdjoinRoot (M'.polyToF sdG.minpoly) ≃ₐ[F'] AdjoinRoot (M'.polyToF sdG.minpoly),
      (ML1.polyToF prodCovL1).map σ.toRingHom = ML1.polyToF prodCovL1 := by
    intro σ
    symm
    apply monic_sep_eq_of_roots_subset hprodL1_mon (hprodL1_mon.map σ.toRingHom)
      hprodL1_sep hprodL1_sep.map
      (Polynomial.natDegree_map_eq_of_injective σ.toRingHom.injective _).symm
    have hσ_perm : ∀ r ∈ sdG.roots, ∃ r' ∈ sdG.roots, σ (ML1.toF r) = ML1.toF r' ∧
        (ML1.polyToF (evalCovAt r)).map σ.toRingHom = ML1.polyToF (evalCovAt r') := by
      intro r hr
      have hr0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (ML1.toF r) = 0 := by
        rw [hroots1_splits', Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      have hσr0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (σ (ML1.toF r)) = 0 := by
        have hhom : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (σ (ML1.toF r)) =
            σ (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (ML1.toF r)) := by
          rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
          change Polynomial.aeval (σ (ML1.toF r)) (M'.polyToF g) = σ (Polynomial.aeval (ML1.toF r) (M'.polyToF g))
          exact Polynomial.aeval_algHom_apply σ.toAlgHom (ML1.toF r) (M'.polyToF g)
        rw [hhom, hr0, map_zero]
      rw [hroots1_splits', Polynomial.eval_list_prod] at hσr0
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hσr0)
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      obtain ⟨ι, hι_root, _, hι_eq, _, _⟩ := h_evalCov_L1 r hr
      obtain ⟨ι', hι'_root, _, hι'_eq, _, _⟩ := h_evalCov_L1 r' hr'
      have hcomp_ι : σ.toAlgHom.comp ι = ι' := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, AlgHom.comp_apply, hι_root, hι'_root]
        exact hv0
      refine ⟨r', hr', hv0, ?_⟩
      rw [hι_eq, hι'_eq, Polynomial.map_map]
      congr 1; exact congrArg AlgHom.toRingHom hcomp_ι
    have h_all_dvd : ∀ r ∈ sdG.roots, ML1.polyToF (evalCovAt r) ∣ (ML1.polyToF prodCovL1).map σ.toRingHom := by
      intro r hr
      have hr0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (ML1.toF r) = 0 := by
        rw [hroots1_splits', Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      have hσr0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (σ.symm (ML1.toF r)) = 0 := by
        have hhom : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (σ.symm (ML1.toF r)) =
            σ.symm (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).eval (ML1.toF r)) := by
          rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
          change Polynomial.aeval (σ.symm (ML1.toF r)) (M'.polyToF g) = σ.symm (Polynomial.aeval (ML1.toF r) (M'.polyToF g))
          exact Polynomial.aeval_algHom_apply σ.symm.toAlgHom (ML1.toF r) (M'.polyToF g)
        rw [hhom, hr0, map_zero]
      rw [hroots1_splits', Polynomial.eval_list_prod] at hσr0
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hσr0)
      obtain ⟨r0, hr0_mem, rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      obtain ⟨r1, hr1_mem, hr1_eq, hcov_map⟩ := hσ_perm r0 hr0_mem
      have hr1_eq_r : ML1.toF r1 = ML1.toF r := by
        rw [← hr1_eq, ← hv0, AlgEquiv.apply_symm_apply]
      obtain ⟨ι1, hι1_root, _, hι1_eq, _, _⟩ := h_evalCov_L1 r1 hr1_mem
      obtain ⟨ιr, hιr_root, _, hιr_eq, _, _⟩ := h_evalCov_L1 r hr
      have hι_eq : ι1 = ιr := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, hι1_root, hιr_root, hr1_eq_r]
      have hcov_eq : ML1.polyToF (evalCovAt r) = (ML1.polyToF (evalCovAt r0)).map σ.toRingHom := by
        rw [hcov_map, hι1_eq, hιr_eq, hι_eq]
      rw [hcov_eq]
      exact Polynomial.map_dvd σ.toRingHom (hprodL1_dvd r0 hr0_mem)
    intro α hα
    rw [hprodL1_roots α] at hα
    rcases hα with h1 | ⟨r, hr, hrα⟩
    · rw [ML1.polyToF_one, Polynomial.map_one, Polynomial.eval_one] at h1
      exact absurd h1 one_ne_zero
    · obtain ⟨q, hq⟩ := h_all_dvd r hr
      rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hrα, zero_mul]
  have hprodK'_eq : M'.PolyValid prodCovK' ∧ (M'.polyToF prodCovK').Monic ∧
      (M'.polyToF prodCovK').Separable ∧
      (M'.polyToF prodCovK').map (AdjoinRoot.of (M'.polyToF sdG.minpoly)) = ML1.polyToF prodCovL1 := by
    have hcoeff_desc : ∀ c ∈ prodCovL1,
        AdjoinRoot.of (M'.polyToF sdG.minpoly) (M'.toF (polyCoeff K' c 0)) = ML1.toF c := by
      intro c hc
      have hc_v : ML1.valid c := hprodL1_v c hc
      have hc_fix : ∀ σ : AdjoinRoot (M'.polyToF sdG.minpoly) ≃ₐ[F'] AdjoinRoot (M'.polyToF sdG.minpoly),
          σ (ML1.toF c) = ML1.toF c := by
        intro σ
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
        have h1 := congrArg (fun p => p.coeff idx) (hprodL1_gal_inv σ)
        rw [Polynomial.coeff_map, ML1.polyToF_coeff, List.getElem?_eq_getElem hidx] at h1
        exact h1
      obtain ⟨x, hx⟩ := adjoinRoot_fixed_mem_range hm1_v hm1_mon hm1_sep hsd1_splits (ML1.toF c) hc_fix
      have h0 := extFieldModel_const_coeff0 hm1_v c hc_v x hx.symm
      rw [h0, hx]
    have hv : M'.PolyValid prodCovK' := by
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact polyCoeff_zero_valid (hprodL1_v c0 hc0).1
    have hmap : (M'.polyToF prodCovK').map (AdjoinRoot.of (M'.polyToF sdG.minpoly)) = ML1.polyToF prodCovL1 := by
      have hlist : ∀ (cs : List (Poly (s'.Elem α₀))),
          (∀ c ∈ cs, AdjoinRoot.of (M'.polyToF sdG.minpoly) (M'.toF (polyCoeff K' c 0)) = ML1.toF c) →
          (M'.polyToF (cs.map fun c => polyCoeff K' c 0)).map (AdjoinRoot.of (M'.polyToF sdG.minpoly)) =
            ML1.polyToF cs := by
        intro cs; induction cs with
        | nil => intro _; simp [CompFieldModel.polyToF]
        | cons c rest ih =>
            intro hcs
            simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
              Polynomial.map_mul, Polynomial.map_X, hcs c (List.mem_cons_self ..),
              ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]
      exact hlist prodCovL1 hcoeff_desc
    have hmon : (M'.polyToF prodCovK').Monic := by
      have hlc : AdjoinRoot.of (M'.polyToF sdG.minpoly) (M'.polyToF prodCovK').leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_map_of_injective (AdjoinRoot.of (M'.polyToF sdG.minpoly)).injective,
            hmap, hprodL1_mon.leadingCoeff]
      exact (AdjoinRoot.of (M'.polyToF sdG.minpoly)).injective (hlc.trans (map_one _).symm)
    have hsep : (M'.polyToF prodCovK').Separable := by
      rw [← Polynomial.separable_map (AdjoinRoot.of (M'.polyToF sdG.minpoly)), hmap]
      exact hprodL1_sep
    exact ⟨hv, hmon, hsep, hmap⟩
  -- Now `compPoly = g * (prodCovK' / gcd(g, prodCovK'))` is valid, monic, separable, and divisible by `g` & `prodCovK'`:
  obtain ⟨hcomp_v, hcomp_mon, hcomp_sep, hg_dvd_comp, hprodK'_dvd_comp, _⟩ :=
    polyLcm_monic_roots M' hg_v hprodK'_eq.1 hg_mon hprodK'_eq.2.1 hg_sep hprodK'_eq.2.2.1
  -- =========================================================================
  -- PART 2: Splitting `compPoly` over `F'` → `L = AdjoinRoot sd.minpoly`.
  -- =========================================================================
  obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_splits, hroots_nodup,
    hsd_gal_v, hsd_splits, hsd_nodup, hsd_len⟩ :=
    engM.splitTower_spec hB' compPoly hcomp_v hcomp_mon.ne_zero hcomp_sep
  haveI : Fact (Irreducible (M'.polyToF sd.minpoly)) := ⟨hm_irred⟩
  let ML := M'.extFieldModel sd.minpoly hm_v
  have hm_sep : (M'.polyToF sd.minpoly).Separable :=
    separable_of_splits_nodup hm_mon hm_irred hsd_nodup
      (by simpa only [List.map_map, Function.comp_def] using hsd_splits)
  have hroots_splits' : (M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) =
      (sd.roots.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod := by
    have hlc : (M'.polyToF compPoly).leadingCoeff = 1 := hcomp_mon.leadingCoeff
    simpa [hlc, ML] using hroots_splits
  -- =========================================================================
  -- PART 3: Roots of `g` (`rootsG`), `evalCovAt` in `L`, `con'` characterization, `stMain` WF & covering.
  -- =========================================================================
  have hgL_v : ML.PolyValid gL := by
    intro c hc; obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hc
    exact ⟨M'.polyValid_C (hg_v a0 ha0), by
      by_cases h0 : M'.toF a0 = 0
      · left; rw [M'.polyToF_C (hg_v a0 ha0), h0, map_zero]
      · right; rw [M'.polyToF_C (hg_v a0 ha0), Polynomial.natDegree_C]; exact hm_irred.natDegree_pos⟩
  have hgL_eq : ML.polyToF gL = (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) := by
    have hlist : ∀ (cs : List (s'.Elem α₀)), M'.PolyValid cs →
        ML.polyToF (cs.map (polyC K')) = (M'.polyToF cs).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) := by
      intro cs; induction cs with
      | nil => intro _; simp [CompFieldModel.polyToF]
      | cons c rest ih =>
          intro hcs
          have hc := hcs c (List.mem_cons_self ..)
          simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_mul, Polynomial.map_X, ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]
          congr 2; change AdjoinRoot.mk _ (M'.polyToF (polyC K' c)) = _
          rw [M'.polyToF_C hc, AdjoinRoot.mk_C]
    exact hlist g hg_v
  have hrootsG_mem : ∀ r, r ∈ rootsG ↔
      r ∈ sd.roots ∧ ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r) = 0 := by
    intro r
    simp only [rootsG, List.mem_filter]
    constructor
    · rintro ⟨hr, hz⟩
      refine ⟨hr, ?_⟩
      have hev := ML.polyToF_eval hgL_v (hroots_v r hr)
      have hz' := (ML.isZero_iff hev.2).mp hz
      rw [hev.1, hgL_eq] at hz'; exact hz'
    · rintro ⟨hr, hz⟩
      refine ⟨hr, ?_⟩
      have hev := ML.polyToF_eval hgL_v (hroots_v r hr)
      exact (ML.isZero_iff hev.2).mpr (by rw [hev.1, hgL_eq]; exact hz)
  -- Since `g ∣ compPoly` and `compPoly` splits into `sd.roots` in `L`, `g` splits into `rootsG` in `L`!
  have hg_splits_L : (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) =
      (rootsG.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod := by
    have hg_mon_L : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).Monic := hg_mon.map _
    have hg_sep_L : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).Separable := hg_sep.map
    have hprod_md := list_prod_X_sub_C_monic_deg (rootsG.map ML.toF)
    rw [List.map_map] at hprod_md
    have hprod_mon : (rootsG.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod.Monic := hprod_md.1
    have hrootsG_nodup : (rootsG.map ML.toF).Nodup :=
      hroots_nodup.sublist ((List.filter_sublist).map ML.toF)
    have hprod_sep : (rootsG.map fun r =>
        (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod.Separable := by
      have hnd : ∀ (rs : List (Poly (s'.Elem α₀))), (rs.map ML.toF).Nodup →
          (rs.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF r)).prod.Separable := by
        intro rs; induction rs with
        | nil => intro _; exact Polynomial.separable_one
        | cons r rest ih =>
            intro hnd
            rw [List.map_cons, List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons]
            refine Polynomial.Separable.mul (Polynomial.separable_X_sub_C) (ih hnd.2) ?_
            refine isCoprime_X_sub_C_of_eval_ne_zero _ _ ?_
            rw [Polynomial.eval_list_prod]
            intro h0
            obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
            obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf0_m
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
            exact hnd.1 (List.mem_map.mpr ⟨r', hr', hv0.symm⟩)
      exact hnd rootsG hrootsG_nodup
    have hdeg_le : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).natDegree =
        (rootsG.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod.natDegree := by
      have hdvd1 : (rootsG.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod ∣ (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) := by
        have haux : ∀ (rs : List (Poly (s'.Elem α₀))), (rs.map ML.toF).Nodup →
            (∀ r ∈ rs, ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r) = 0) →
            (rs.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
              Polynomial.C (ML.toF r)).prod ∣ (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) := by
          intro rs; induction rs with
          | nil => intro _ _; exact one_dvd _
          | cons r rest ih =>
              intro hnd hrt
              rw [List.map_cons, List.nodup_cons] at hnd
              rw [List.map_cons, List.prod_cons]
              have hd1 : Polynomial.X - Polynomial.C (ML.toF r) ∣
                  (M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) :=
                Polynomial.dvd_iff_isRoot.mpr (hrt r (List.mem_cons_self ..))
              have hd2 := ih hnd.2 (fun r' hr' => hrt r' (List.mem_cons_of_mem _ hr'))
              have hcop : IsCoprime (Polynomial.X - Polynomial.C (ML.toF r))
                  (rest.map fun r0 => (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
                    Polynomial.C (ML.toF r0)).prod := by
                refine isCoprime_X_sub_C_of_eval_ne_zero _ _ ?_
                rw [Polynomial.eval_list_prod]
                intro h0
                obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf0_m
                simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
                exact hnd.1 (List.mem_map.mpr ⟨r', hr', hv0.symm⟩)
              exact hcop.mul_dvd hd1 hd2
        exact haux rootsG hrootsG_nodup (fun r hr => ((hrootsG_mem r).mp hr).2)
      have hdeg_prod : (rootsG.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
          Polynomial.C (ML.toF r)).prod.natDegree = rootsG.length := by
        simpa [Function.comp_def] using hprod_md.2
      have hcard_ge : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).natDegree ≤ rootsG.length := by
        classical
        let iL := algebraMap (AdjoinRoot (M'.polyToF sd.minpoly)) (AlgebraicClosure (AdjoinRoot (M'.polyToF sd.minpoly)))
        have hg_alg_splits := IsAlgClosed.splits (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL)
        have hcard_eq : (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL).roots.toFinset.card =
            ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).natDegree := by
          rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hg_sep_L.map),
              hg_alg_splits.natDegree_eq_card_roots.symm, Polynomial.natDegree_map_eq_of_injective iL.injective]
        rw [← hcard_eq]
        have hsub : (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL).roots.toFinset ⊆
            (rootsG.map (fun r => iL (ML.toF r))).toFinset := by
          intro α hα
          have hα_g : (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL).eval α = 0 :=
            (Polynomial.mem_roots (hg_mon_L.map iL).ne_zero).mp (Multiset.mem_toFinset.mp hα)
          obtain ⟨q, hq⟩ := hg_dvd_comp
          have hα_c : (((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL).eval α = 0 := by
            rw [hq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, hα_g, zero_mul]
          rw [hroots_splits', Polynomial.map_list_prod, Polynomial.eval_list_prod] at hα_c
          obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hα_c)
          obtain ⟨f1, hf1_m, rfl⟩ := List.mem_map.mp hf0_m
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf1_m
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
          have hr_g : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r) = 0 := by
            apply iL.injective; rw [map_zero, ← Polynomial.eval_map_apply, ← hv0]; exact hα_g
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨r, (hrootsG_mem r).mpr ⟨hr, hr_g⟩, hv0.symm⟩
        exact le_trans (Finset.card_le_card hsub) (by simpa using List.toFinset_card_le (rootsG.map fun r => iL (ML.toF r)))
      exact le_antisymm (hdeg_prod ▸ hcard_ge) (Polynomial.natDegree_le_of_dvd hdvd1 hg_mon_L.ne_zero)
    apply monic_sep_eq_of_roots_subset hg_mon_L hprod_mon hg_sep_L hprod_sep hdeg_le
    intro α hα_g
    obtain ⟨q, hq⟩ := hg_dvd_comp
    have hα_c : (((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map
        (algebraMap _ _)).eval α = 0 := by
      rw [hq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, hα_g, zero_mul]
    rw [hroots_splits', Polynomial.map_list_prod, Polynomial.eval_list_prod] at hα_c
    obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hα_c)
    obtain ⟨f1, hf1_m, rfl⟩ := List.mem_map.mp hf0_m
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf1_m
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
    have hr_g : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r) = 0 := by
      apply (algebraMap (AdjoinRoot (M'.polyToF sd.minpoly)) (AlgebraicClosure (AdjoinRoot (M'.polyToF sd.minpoly)))).injective
      rw [map_zero, ← Polynomial.eval_map_apply, ← hv0]; exact hα_g
    rw [Polynomial.map_list_prod, Polynomial.eval_list_prod]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, (hrootsG_mem r).mpr ⟨hr, hr_g⟩, rfl⟩, rfl⟩, ?_⟩)
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hv0, sub_self]
  -- Helper: for any `r ∈ rootsG`, build `ι_r : AdjoinRoot g →ₐ[F'] L` sending `root g ↦ ML.toF r`,
  -- and show `covAtR` splits completely in `L` into roots in `sd.roots`!
  have h_covAtR_L : ∀ r ∈ rootsG,
      ∃ (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
        ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r ∧
        (∀ (p : Poly (s'.Elem α₀)), M'.PolyValid p →
          ML.valid (polyMod K' (polyComp K' p r) sd.minpoly) ∧
          ML.toF (polyMod K' (polyComp K' p r) sd.minpoly) = ι (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF p))) ∧
        (∀ (P : Poly (Poly (s'.Elem α₀))), Mg.PolyValid P →
          let PAtR := P.map fun c => polyMod K' (polyComp K' c r) sd.minpoly
          ML.PolyValid PAtR ∧ ML.polyToF PAtR = (Mg.polyToF P).map ι.toRingHom) ∧
        ((Mg.polyToF coverPoly).map ι.toRingHom ∣ (M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))) ∧
        (∃ θ ∈ sd.roots, ((Mg.polyToF coverPoly).map ι.toRingHom).eval (ML.toF θ) = 0) := by
    intro r hr
    obtain ⟨hr_sd, hr_g⟩ := (hrootsG_mem r).mp hr
    have hr_v := hroots_v r hr_sd
    have hr_root : Polynomial.eval₂ (AdjoinRoot.of (M'.polyToF sd.minpoly)) (ML.toF r) (M'.polyToF g) = 0 := by
      rwa [Polynomial.eval₂_eq_eval_map]
    let ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly) :=
      AdjoinRoot.liftAlgHom (M'.polyToF g) (Algebra.ofId F' (AdjoinRoot (M'.polyToF sd.minpoly))) (ML.toF r) hr_root
    have hι_mk : ∀ (p : Poly (s'.Elem α₀)), M'.PolyValid p →
        ML.valid (polyMod K' (polyComp K' p r) sd.minpoly) ∧
        ML.toF (polyMod K' (polyComp K' p r) sd.minpoly) = ι (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF p)) := by
      intro p hp
      have hcomp_v := M'.polyValid_comp hp hr_v.1
      obtain ⟨hmod_v, hmod_eq, hmod_deg⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
      refine ⟨⟨hmod_v, hmod_deg⟩, ?_⟩
      have hmk_mod : ML.toF (polyMod K' (polyComp K' p r) sd.minpoly) =
          AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' p r)) := by
        change AdjoinRoot.mk _ _ = _
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        obtain ⟨q, hq⟩ := hmod_eq; exact ⟨-q, by linear_combination -hq⟩
      rw [hmk_mod, M'.polyToF_comp hp hr_v.1]
      change AdjoinRoot.mk _ _ = AdjoinRoot.liftAlgHom (M'.polyToF g) _ _ _ (AdjoinRoot.mk _ (M'.polyToF p))
      simp only [AdjoinRoot.liftAlgHom, AlgHom.coe_mk]
      erw [AdjoinRoot.lift_mk]
      refine Polynomial.induction_on' (M'.polyToF p) (fun p1 p2 h1 h2 => ?_) (fun k c => ?_)
      · simp only [Polynomial.add_comp, map_add, Polynomial.eval₂_add, h1, h2]
      · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C, Polynomial.eval₂_monomial]
        rfl
    have hι_poly : ∀ (P : Poly (Poly (s'.Elem α₀))), Mg.PolyValid P →
        let PAtR := P.map fun c => polyMod K' (polyComp K' c r) sd.minpoly
        ML.PolyValid PAtR ∧ ML.polyToF PAtR = (Mg.polyToF P).map ι.toRingHom := by
      intro P; induction P with
      | nil => intro _; exact ⟨fun _ h => by simp at h, by simp [CompFieldModel.polyToF]⟩
      | cons c rest ih =>
          intro hP
          have hc := hP c (List.mem_cons_self ..)
          obtain ⟨hrest_v, hrest_eq⟩ := ih (fun c' hc' => hP c' (List.mem_cons_of_mem _ hc'))
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact (hι_mk c hc.1).1
            · exact hrest_v x hx'
          · simp only [List.map_cons, CompFieldModel.polyToF, Polynomial.map_add, Polynomial.map_C,
              Polynomial.map_mul, Polynomial.map_X, hrest_eq]
            congr 2; exact (hι_mk c hc.1).2
    -- Prove `(Mg.polyToF coverPoly).map ι ∣ compPoly.map (of sd.minpoly)` by embedding `L1 →ₐ[F'] AlgebraicClosure L`:
    have hdvd_comp : (Mg.polyToF coverPoly).map ι.toRingHom ∣
        (M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly)) := by
      -- Embed `L1 = AdjoinRoot sdG.minpoly` into `Ω := AlgebraicClosure L` over `F'`!
      let Ω := AlgebraicClosure (AdjoinRoot (M'.polyToF sd.minpoly))
      let iL : AdjoinRoot (M'.polyToF sd.minpoly) →ₐ[F'] Ω := IsScalarTower.toAlgHom F' _ Ω
      have hm1_deg : ((M'.polyToF sdG.minpoly).map (algebraMap F' Ω)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap F' Ω).injective]
        intro h0
        exact hm1_irred.natDegree_pos.ne' (Polynomial.natDegree_eq_of_degree_eq_some h0)
      obtain ⟨α1, hα1⟩ := IsAlgClosed.exists_root _ hm1_deg
      let j1 : AdjoinRoot (M'.polyToF sdG.minpoly) →ₐ[F'] Ω :=
        AdjoinRoot.liftAlgHom (M'.polyToF sdG.minpoly) (Algebra.ofId F' Ω) α1
          (by rwa [Polynomial.eval₂_eq_eval_map])
      -- `iL (ML.toF r)` is a root of `g` in `Ω`, so it equals `j1 (ML1.toF r1)` for some `r1 ∈ sdG.roots`!
      have hr_Ω : ((M'.polyToF g).map (algebraMap F' Ω)).eval (iL (ML.toF r)) = 0 := by
        have h1 : (M'.polyToF g).map (algebraMap F' Ω) =
            ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL.toRingHom := by
          rw [Polynomial.map_map]; rfl
        rw [h1]
        change Polynomial.eval (iL.toRingHom (ML.toF r)) _ = 0
        rw [Polynomial.eval_map_apply, hr_g, map_zero]
      have hg_j1 : (M'.polyToF g).map (algebraMap F' Ω) =
          (sdG.roots.map fun r0 => (Polynomial.X : Polynomial Ω) - Polynomial.C (j1 (ML1.toF r0))).prod := by
        have h1 : (M'.polyToF g).map (algebraMap F' Ω) =
            ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sdG.minpoly))).map j1.toRingHom := by
          rw [Polynomial.map_map]; congr 1
          exact RingHom.ext fun c => (j1.commutes c).symm
        rw [h1, hroots1_splits', Polynomial.map_list_prod]
        simp [List.map_map, Function.comp_def]
      rw [hg_j1, Polynomial.eval_list_prod] at hr_Ω
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hr_Ω)
      obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      obtain ⟨ι1, hι1_root, _, hι1_eq, _, _⟩ := h_evalCov_L1 r1 hr1
      have hcomp_eq_Ω : iL.comp ι = j1.comp ι1 := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, AlgHom.comp_apply, AlgHom.comp_apply, hι1_root]
        have hι_r : ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r := by
          change AdjoinRoot.liftAlgHom (M'.polyToF g) _ _ _ (AdjoinRoot.mk (M'.polyToF g) Polynomial.X) = _
          simp only [AdjoinRoot.liftAlgHom, AlgHom.coe_mk]
          erw [AdjoinRoot.lift_mk]
          exact Polynomial.eval₂_X _ _
        rw [hι_r]; exact hv0
      have hdvd_Ω : ((Mg.polyToF coverPoly).map ι.toRingHom).map iL.toRingHom ∣
          ((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL.toRingHom := by
        have h1 : ((Mg.polyToF coverPoly).map ι.toRingHom).map iL.toRingHom =
            (ML1.polyToF (evalCovAt r1)).map j1.toRingHom := by
          rw [hι1_eq, Polynomial.map_map, Polynomial.map_map]
          congr 1; exact congrArg AlgHom.toRingHom hcomp_eq_Ω
        have h2 : (ML1.polyToF prodCovL1).map j1.toRingHom =
            ((M'.polyToF prodCovK').map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL.toRingHom := by
          rw [← hprodK'_eq.2.2.2, Polynomial.map_map, Polynomial.map_map]
          congr 1; exact RingHom.ext fun c => by
            change j1 (AdjoinRoot.of _ c) = iL (AdjoinRoot.of _ c)
            rw [← AdjoinRoot.algebraMap_eq, ← AdjoinRoot.algebraMap_eq, j1.commutes, iL.commutes]
        rw [h1]
        have h3 := Polynomial.map_dvd j1.toRingHom (hprodL1_dvd r1 hr1)
        rw [h2] at h3
        exact dvd_trans h3 (Polynomial.map_dvd iL.toRingHom (Polynomial.map_dvd _ hprodK'_dvd_comp))
      have hmon_cov : ((Mg.polyToF coverPoly).map ι.toRingHom).Monic := hwf.cover_monic.map _
      have hmod0_Ω : (((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))) %ₘ
          ((Mg.polyToF coverPoly).map ι.toRingHom)).map iL.toRingHom = 0 := by
        rw [Polynomial.map_modByMonic iL.toRingHom hmon_cov]
        exact Polynomial.modByMonic_eq_zero_iff_dvd (hmon_cov.map iL.toRingHom) |>.mpr hdvd_Ω
      have hmod0 : ((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))) %ₘ
          ((Mg.polyToF coverPoly).map ι.toRingHom) = 0 :=
        Polynomial.map_injective iL.toRingHom iL.toRingHom.injective (hmod0_Ω.trans (Polynomial.map_zero _).symm)
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon_cov).mp hmod0
    have hex_θ : ∃ θ ∈ sd.roots, ((Mg.polyToF coverPoly).map ι.toRingHom).eval (ML.toF θ) = 0 := by
      let Ω := AlgebraicClosure (AdjoinRoot (M'.polyToF sd.minpoly))
      let iL := algebraMap (AdjoinRoot (M'.polyToF sd.minpoly)) Ω
      have hdeg_pos : (((Mg.polyToF coverPoly).map ι.toRingHom).map iL).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective iL.injective,
            Polynomial.degree_map_eq_of_injective ι.toRingHom.injective]
        intro h0
        exact hwf.cover_irred.natDegree_pos.ne' (Polynomial.natDegree_eq_of_degree_eq_some h0)
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg_pos
      obtain ⟨q, hq⟩ := hdvd_comp
      have hα_c : (((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).map iL).eval α = 0 := by
        rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hα, zero_mul]
      rw [hroots_splits', Polynomial.map_list_prod, Polynomial.eval_list_prod] at hα_c
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hα_c)
      obtain ⟨f1, hf1_m, rfl⟩ := List.mem_map.mp hf0_m
      obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hf1_m
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      refine ⟨θ, hθ, iL.injective ?_⟩
      rw [map_zero, ← Polynomial.eval_map_apply, ← hv0]; exact hα
    exact ⟨ι, by change AdjoinRoot.liftAlgHom (M'.polyToF g) _ _ _ (AdjoinRoot.mk (M'.polyToF g) Polynomial.X) = _; simp only [AdjoinRoot.liftAlgHom, AlgHom.coe_mk]; erw [AdjoinRoot.lift_mk]; exact Polynomial.eval₂_X _ _,
      hι_mk, hι_poly, hdvd_comp, hex_θ⟩
  have h_gal_trans : ∀ r ∈ rootsG, ∀ (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
      ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r →
      ∀ (θ : AdjoinRoot (M'.polyToF sd.minpoly)),
        ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ = 0 →
        ((Mg.polyToF coverPoly).map ι.toRingHom) =
          (galElems.map fun γ =>
            (Polynomial.X : Polynomial (AdjoinRoot (M'.polyToF sd.minpoly))) -
              Polynomial.C (((Mg.polyToF γ).map ι.toRingHom).eval θ)).prod := by
    intro r hr ι _ θ hθ
    haveI : Fact (Irreducible (Mg.polyToF coverPoly)) := ⟨hwf.cover_irred⟩
    have hθ' : Polynomial.eval₂ ι.toRingHom θ (Mg.polyToF coverPoly) = 0 := by rwa [Polynomial.eval₂_eq_eval_map]
    let κ : AdjoinRoot (Mg.polyToF coverPoly) →+* AdjoinRoot (M'.polyToF sd.minpoly) :=
      AdjoinRoot.lift ι.toRingHom θ hθ'
    have hκ_of : ∀ x, κ (AdjoinRoot.of (Mg.polyToF coverPoly) x) = ι x := fun x => AdjoinRoot.lift_of hθ'
    have hκ_mk : ∀ p, κ (AdjoinRoot.mk (Mg.polyToF coverPoly) p) = (p.map ι.toRingHom).eval θ := by
      intro p
      have h1 : κ (AdjoinRoot.mk (Mg.polyToF coverPoly) p) = Polynomial.eval₂ ι.toRingHom θ p :=
        AdjoinRoot.lift_mk hθ' p
      rw [h1, Polynomial.eval₂_eq_eval_map]
    have h1 : (Mg.polyToF coverPoly).map ι.toRingHom =
        ((Mg.polyToF coverPoly).map (AdjoinRoot.of (Mg.polyToF coverPoly))).map κ := by
      rw [Polynomial.map_map]; congr 1; exact RingHom.ext fun x => (hκ_of x).symm
    have hgs' : (Mg.polyToF coverPoly).map (AdjoinRoot.of (Mg.polyToF coverPoly)) =
        (galElems.map fun γ =>
          (Polynomial.X : Polynomial (AdjoinRoot (Mg.polyToF coverPoly))) -
            Polynomial.C (AdjoinRoot.mk (Mg.polyToF coverPoly) (Mg.polyToF γ))).prod := hwf.gal_splits
    rw [h1, hgs', Polynomial.map_list_prod]
    simp only [List.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 1; refine List.map_congr_left fun γ _ => ?_
    congr 2; exact hκ_mk (Mg.polyToF γ)
  -- Validity & nonvanishing of `discG`, `resNZ`, `discSD`, `discComp`, `badList0`, `badExtra`:
  have hdiscG_v : M'.valid discG ∧ M'.toF discG ≠ 0 := by
    obtain ⟨hv, _, hiff⟩ := polyResultant_deriv_sep_iff
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hg_v hg_mon hg_irred.natDegree_pos (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    have heq : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF g) (fun _ => Subring.mem_top _) = M'.polyToF g := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rwa [heq]
  have hdiscSD_v : M'.valid discSD ∧ M'.toF discSD ≠ 0 := by
    obtain ⟨hv, _, hiff⟩ := polyResultant_deriv_sep_iff
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hm_v hm_mon hm_irred.natDegree_pos (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    have heq : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF sd.minpoly) (fun _ => Subring.mem_top _) = M'.polyToF sd.minpoly := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rwa [heq]
  have hcomp_deg_pos : 0 < (M'.polyToF compPoly).natDegree := by
    exact lt_of_lt_of_le hg_irred.natDegree_pos (Polynomial.natDegree_le_of_dvd hg_dvd_comp hcomp_mon.ne_zero)
  have hdiscComp_v : M'.valid discComp ∧ M'.toF discComp ≠ 0 := by
    obtain ⟨hv, _, hiff⟩ := polyResultant_deriv_sep_iff
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hcomp_v hcomp_mon hcomp_deg_pos (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    have heq : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF compPoly) (fun _ => Subring.mem_top _) = M'.polyToF compPoly := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rwa [heq]
  have hresNZ_v : ∀ r ∈ resNZ, M'.valid r ∧ M'.toF r ≠ 0 := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have hu_v : M'.PolyValid u := (hwf.nonzeros_valid u hu).1
    obtain ⟨hv, _, hiff⟩ := polyResultant_spec_subring
      ((RingHom.id F').comp (⊤ : Subring F').subtype) hg_v hu_v hg_mon hg_irred.natDegree_pos
      (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    refine ⟨hv, hiff.mpr ?_⟩
    intro β hβ_g hβ_u
    have heq_g : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF g) (fun _ => Subring.mem_top _) = M'.polyToF g := by
      ext j; rw [polyMapSubring_coeff]; rfl
    have heq_u : polyMapSubring ((RingHom.id F').comp (⊤ : Subring F').subtype)
        (M'.polyToF u) (fun _ => Subring.mem_top _) = M'.polyToF u := by
      ext j; rw [polyMapSubring_coeff]; rfl
    rw [heq_g] at hβ_g; rw [heq_u] at hβ_u
    have hβ_g' : Polynomial.aeval β (M'.polyToF g) = 0 := by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hβ_u' : Polynomial.aeval β (M'.polyToF u) = 0 := by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hmin : minpoly F' β = M'.polyToF g := (minpoly.eq_of_irreducible_of_monic hg_irred hβ_g' hg_mon).symm
    have hdvd : M'.polyToF g ∣ M'.polyToF u := hmin ▸ minpoly.dvd F' β hβ_u'
    exact hwf.nonzeros_ne_zero u hu ((AdjoinRoot.mk_eq_zero).mpr hdvd)
  have hbad0_v : ∀ b ∈ badList0, M'.valid b ∧ M'.toF b ≠ 0 := by
    intro b hb
    have hb1 := (List.mem_filter.mp hb).1
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, polyDenoms] at hb1
    rcases hb1 with (((((rfl | h1) | h2) | ⟨r, hr, h3⟩) | ⟨c, hc, h4⟩) | ⟨u, hu, c, hc, h5⟩) | h6
    · exact hdiscG_v
    · exact elemDenoms_valid hB' discG hdiscG_v.1 b h1
    · exact hresNZ_v b h2
    · exact elemDenoms_valid hB' r (hresNZ_v r hr).1 b h3
    · exact elemDenoms_valid hB' c (hg_v c hc) b h4
    · exact elemDenoms_valid hB' c ((hwf.nonzeros_valid u hu).1 c hc) b h5
    · exact towerDenoms_valid hB' b h6
  have hbadE_v : ∀ b ∈ badExtra, M'.valid b ∧ M'.toF b ≠ 0 := by
    intro b hb
    have hb1 := (List.mem_filter.mp hb).1
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, sdDens, polyDenoms] at hb1
    rcases hb1 with ((rfl | (rfl | h1)) | h2) | (((((⟨c, hc, h3⟩ | ⟨g0, hg0, c, hc, h4⟩) | ⟨r, hr, c, hc, h5⟩) |
        ⟨c, hc, h6⟩) | ⟨p, hp, c, hc, h7⟩) | ⟨γ, hγ, p, hp, c, hc, h8⟩)
    · exact hdiscSD_v
    · exact hdiscComp_v
    · exact elemDenoms_valid hB' discSD hdiscSD_v.1 b h1
    · exact elemDenoms_valid hB' discComp hdiscComp_v.1 b h2
    · exact elemDenoms_valid hB' c (hm_v c hc) b h3
    · exact elemDenoms_valid hB' c ((hsd_gal_v g0 hg0).1 c hc) b h4
    · exact elemDenoms_valid hB' c ((hroots_v r hr).1 c hc) b h5
    · exact elemDenoms_valid hB' c (hcomp_v c hc) b h6
    · exact elemDenoms_valid hB' c ((hwf.cover_valid p hp).1 c hc) b h7
    · exact elemDenoms_valid hB' c (((hwf.gal_valid γ hγ).1 p hp).1 c hc) b h8
  have hnz_all_v : ∀ b ∈ badExtra ++ badList0, M'.valid b ∧ M'.toF b ≠ 0 := fun b hb =>
    (List.mem_append.mp hb).elim (hbadE_v b) (hbad0_v b)
  -- Helper: semantic characterization of `con'` entry at `σ ∈ sd.galElems`!
  -- Build `mkEnd` for `L = AdjoinRoot sd.minpoly`:
  have mkEnd : ∀ idx : Fin sd.galElems.length,
      ∃ φ : AdjoinRoot (M'.polyToF sd.minpoly) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly),
        (∀ p : Poly (s'.Elem α₀), ML.valid p →
          ML.valid (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) ∧
          ML.toF (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) = φ (ML.toF p)) ∧
        φ (AdjoinRoot.root (M'.polyToF sd.minpoly)) = ML.toF sd.galElems[idx] := by
    intro idx
    have hσ_mem : sd.galElems[idx] ∈ sd.galElems := List.getElem_mem idx.isLt
    have hσ_v := hsd_gal_v _ hσ_mem
    have hσ_root : Polynomial.eval₂ (AdjoinRoot.of (M'.polyToF sd.minpoly)) (ML.toF sd.galElems[idx])
        (M'.polyToF sd.minpoly) = 0 := by
      rw [Polynomial.eval₂_eq_eval_map, hsd_splits, Polynomial.eval_list_prod]
      refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨sd.galElems[idx], hσ_mem, rfl⟩, ?_⟩)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _
    refine ⟨adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF sd.galElems[idx]) hσ_root, fun p hp => ?_, ?_⟩
    · have hcomp_v := M'.polyValid_comp hp.1 hσ_v.1
      obtain ⟨hmod_v, hmod_eq, hmod_deg⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
      refine ⟨⟨hmod_v, hmod_deg⟩, ?_⟩
      have hmk_mod : ML.toF (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) =
          AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' p sd.galElems[idx])) := by
        change AdjoinRoot.mk _ _ = _
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        obtain ⟨q, hq⟩ := hmod_eq; exact ⟨-q, by linear_combination -hq⟩
      rw [hmk_mod, M'.polyToF_comp hp.1 hσ_v.1]
      change AdjoinRoot.mk _ _ = (adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF sd.galElems[idx]) hσ_root)
        (AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF p))
      rw [adjoinRootEnd_mk]
      refine Polynomial.induction_on' (M'.polyToF p) (fun p1 p2 h1 h2 => ?_) (fun d c => ?_)
      · simp only [Polynomial.add_comp, map_add, h1, h2]
      · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C,
          Polynomial.aeval_monomial, AdjoinRoot.algebraMap_eq]; rfl
    · change (adjoinRootEnd (M'.polyToF sd.minpoly) (ML.toF sd.galElems[idx]) hσ_root)
        (AdjoinRoot.mk (M'.polyToF sd.minpoly) Polynomial.X) = _
      rw [adjoinRootEnd_mk, Polynomial.aeval_X]
  -- Semantic characterization of `con'.getD idx false = true`:
  -- `con'[idx] = true` ↔ `∃ r ∈ rootsG, φ_idx (ML.toF r) = ML.toF r ∧ ∃ θ ∈ sd.roots, (covAtR).eval θ = 0 ∧ ∃ i : Fin galElems.length, γ_i(r, θ) = φ_idx(θ) ∧ con.getD i false = true`!
  -- Crucially, this is INDEPENDENT of which root `θ` of `covAtR` is picked, thanks to `hwf.con_closed`!
  have hcon'_iff : ∀ (idx : Fin sd.galElems.length)
      (φ : AdjoinRoot (M'.polyToF sd.minpoly) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
      (∀ p : Poly (s'.Elem α₀), ML.valid p →
        ML.valid (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) ∧
        ML.toF (polyMod K' (polyComp K' p sd.galElems[idx]) sd.minpoly) = φ (ML.toF p)) →
      (con'.getD idx.val false = true ↔
        ∃ (r : Poly (s'.Elem α₀)) (hr : r ∈ rootsG)
          (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
          ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r ∧
          φ (ML.toF r) = ML.toF r ∧
          ∀ (θ : AdjoinRoot (M'.polyToF sd.minpoly)),
            ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ = 0 →
            ∃ (i : Fin galElems.length),
              ((Mg.polyToF galElems[i]).map ι.toRingHom).eval θ = φ θ ∧
              con.getD i.val false = true) := by
    intro idx φ hφ_act
    have hlt_idx : idx.val < con'.length := by simp only [con', List.length_map]; exact idx.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_idx]
    simp only [Option.getD_some, con', List.getElem_map, List.any_eq_true]
    -- Helper: if `θ₁, θ₂` are BOTH roots of `coverPoly.map ι` and `γ_{i₁}(θ₁) = φ θ₁`, `γ_{i₂}(θ₂) = φ θ₂`,
    -- then `con.getD i₁ false = con.getD i₂ false` (by `hwf.con_closed`)!
    have hcon_indep : ∀ (r : Poly (s'.Elem α₀)) (hr : r ∈ rootsG)
        (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
        ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r →
        φ (ML.toF r) = ML.toF r →
        ∀ (θ₁ θ₂ : AdjoinRoot (M'.polyToF sd.minpoly)),
          ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ₁ = 0 →
          ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ₂ = 0 →
          ∀ (i₁ i₂ : Fin galElems.length),
            ((Mg.polyToF galElems[i₁]).map ι.toRingHom).eval θ₁ = φ θ₁ →
            ((Mg.polyToF galElems[i₂]).map ι.toRingHom).eval θ₂ = φ θ₂ →
            con.getD i₁.val false = con.getD i₂.val false := by
      intro r hr ι hι_root hφ_r θ₁ θ₂ hθ₁ hθ₂ i₁ i₂ hi₁ hi₂
      have hφ_ι : φ.comp ι = ι := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, AlgHom.comp_apply, hι_root, hφ_r]
      -- Since `θ₂` is a root of `coverPoly.map ι = ∏ γ, (X - γ(θ₁))`, `∃ j, γ_j(θ₁) = θ₂`:
      have hsp1 := h_gal_trans r hr ι hι_root θ₁ hθ₁
      rw [hsp1, Polynomial.eval_list_prod] at hθ₂
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hθ₂)
      obtain ⟨γj, hγj_mem, rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      obtain ⟨j_nat, hj_lt, hγj_eq⟩ := List.getElem_of_mem hγj_mem
      let j : Fin galElems.length := ⟨j_nat, hj_lt⟩
      have hθ₂_eq : ((Mg.polyToF galElems[j]).map ι.toRingHom).eval θ₁ = θ₂ := by
        simpa [j, hγj_eq] using hv0.symm
      -- Show `AdjoinRoot.mk cov (γ_j.comp γ_{i₁}) = AdjoinRoot.mk cov (γ_{i₂}.comp γ_j)` by evaluating at `θ₁`:
      haveI : Fact (Irreducible (Mg.polyToF coverPoly)) := ⟨hwf.cover_irred⟩
      have hθ₁' : Polynomial.eval₂ ι.toRingHom θ₁ (Mg.polyToF coverPoly) = 0 := by rwa [Polynomial.eval₂_eq_eval_map]
      let κ : AdjoinRoot (Mg.polyToF coverPoly) →+* AdjoinRoot (M'.polyToF sd.minpoly) :=
        AdjoinRoot.lift ι.toRingHom θ₁ hθ₁'
      have hκ_mk : ∀ p, κ (AdjoinRoot.mk (Mg.polyToF coverPoly) p) = (p.map ι.toRingHom).eval θ₁ := fun p => by
        rw [AdjoinRoot.lift_mk hθ₁' p, Polynomial.eval₂_eq_eval_map]
      have hκ_inj : Function.Injective κ := RingHom.injective κ
      apply hwf.con_closed i₁ j i₂
      apply hκ_inj
      change κ (AdjoinRoot.mk (Mg.polyToF coverPoly) ((Mg.polyToF galElems[j]).comp (Mg.polyToF galElems[i₁]))) =
        κ (AdjoinRoot.mk (Mg.polyToF coverPoly) ((Mg.polyToF galElems[i₂]).comp (Mg.polyToF galElems[j])))
      rw [hκ_mk, hκ_mk, Polynomial.map_comp, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.eval_comp,
          hi₁, hθ₂_eq, hi₂]
      -- Need `((γ_j).map ι).eval (φ θ₁) = φ (((γ_j).map ι).eval θ₁)` — true because `φ ∘ ι = ι`!
      have hcomm : ∀ p : Polynomial (AdjoinRoot (M'.polyToF g)),
          (p.map ι.toRingHom).eval (φ θ₁) = φ ((p.map ι.toRingHom).eval θ₁) := by
        intro p
        have hhom := Polynomial.hom_eval₂ p ι.toRingHom φ.toRingHom θ₁
        rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map] at hhom
        have hcomp_ring : φ.toRingHom.comp ι.toRingHom = ι.toRingHom := congrArg AlgHom.toRingHom hφ_ι
        rw [hcomp_ring] at hhom; exact hhom.symm
      rw [hcomm (Mg.polyToF galElems[j]), hθ₂_eq]
    -- Helper: for any `r ∈ rootsG` fixed by `φ`, and any root `θ` of `coverPoly.map ι`, `∃ i, γ_i(θ) = φ θ`!
    have hex_i : ∀ (r : Poly (s'.Elem α₀)) (hr : r ∈ rootsG)
        (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
        ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r →
        φ (ML.toF r) = ML.toF r →
        ∀ (θ : AdjoinRoot (M'.polyToF sd.minpoly)),
          ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ = 0 →
          ∃ (i : Fin galElems.length), ((Mg.polyToF galElems[i]).map ι.toRingHom).eval θ = φ θ := by
      intro r hr ι hι_root hφ_r θ hθ
      have hφ_ι : φ.comp ι = ι := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, AlgHom.comp_apply, hι_root, hφ_r]
      have hφθ_root : ((Mg.polyToF coverPoly).map ι.toRingHom).eval (φ θ) = 0 := by
        have hhom := Polynomial.hom_eval₂ (Mg.polyToF coverPoly) ι.toRingHom φ.toRingHom θ
        rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map,
            show φ.toRingHom.comp ι.toRingHom = ι.toRingHom from congrArg AlgHom.toRingHom hφ_ι] at hhom
        change Polynomial.eval (φ.toRingHom θ) _ = 0
        rw [← hhom, hθ, map_zero]
      rw [h_gal_trans r hr ι hι_root θ hθ, Polynomial.eval_list_prod] at hφθ_root
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hφθ_root)
      obtain ⟨γ, hγ_mem, rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      obtain ⟨i_nat, hi_lt, hγ_eq⟩ := List.getElem_of_mem hγ_mem
      exact ⟨⟨i_nat, hi_lt⟩, by simpa [hγ_eq] using hv0.symm⟩
    constructor
    · rintro ⟨r, hr, hbody⟩
      by_cases hfix : L.eq (polyMod K' (polyComp K' r sd.galElems[idx.val]) sd.minpoly) r = true
      · simp only [hfix, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
        obtain ⟨ι, hι_root, _, hι_poly, _, _⟩ := h_covAtR_L r hr
        have hφ_r : φ (ML.toF r) = ML.toF r := by
          obtain ⟨hmv, hmeq⟩ := hφ_act r (hroots_v r (hrootsG_mem r |>.mp hr).1)
          exact hmeq.symm.trans ((ML.eq_iff hmv (hroots_v r (hrootsG_mem r |>.mp hr).1)).mp hfix)
        cases hfind : sd.roots.find? (fun θ => L.isZero (polyEval L (coverPoly.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ)) with
        | none => simp [hfind] at hbody
        | some θ0 =>
            rw [hfind] at hbody
            dsimp only at hbody
            have hθ0_mem : θ0 ∈ sd.roots := List.mem_of_find?_eq_some hfind
            have hθ0_pred := List.find?_some hfind
            obtain ⟨hcovR_v, hcovR_eq⟩ := hι_poly coverPoly hwf.cover_valid
            have hθ0_root : ((Mg.polyToF coverPoly).map ι.toRingHom).eval (ML.toF θ0) = 0 := by
              have hev := ML.polyToF_eval hcovR_v (hroots_v θ0 hθ0_mem)
              have hz := (ML.isZero_iff hev.2).mp hθ0_pred
              rwa [hev.1, hcovR_eq] at hz
            cases hidx : (galElems.zipIdx).findSome? (fun (γ, i) =>
                if L.eq (polyEval L (γ.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ0)
                    (polyMod K' (polyComp K' θ0 sd.galElems[idx.val]) sd.minpoly) then some i else none) with
            | none => simp [hidx] at hbody
            | some i0 =>
                rw [hidx] at hbody
                obtain ⟨⟨γ0, i0'⟩, hmem_zip, hsome⟩ := List.exists_of_findSome?_eq_some hidx
                have hi0_lt : i0' < galElems.length ∧ galElems[i0']? = some γ0 := by
                  have h1 := List.mem_zipIdx_iff_getElem?.mp hmem_zip
                  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and] at h1
                  refine ⟨?_, h1⟩
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
                  cases h1
                have hi0_eq : i0' = i0 := by
                  dsimp only at hsome; split_ifs at hsome with heq_b
                  exact Option.some.inj hsome
                subst hi0_eq
                have heq_b : L.eq (polyEval L (γ0.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ0)
                    (polyMod K' (polyComp K' θ0 sd.galElems[idx.val]) sd.minpoly) = true := by
                  dsimp only at hsome; split_ifs at hsome with h1
                  exact h1
                have hγ0_eq : galElems[i0']'hi0_lt.1 = γ0 := by
                  have := hi0_lt.2; rw [List.getElem?_eq_getElem hi0_lt.1] at this; exact Option.some.inj this
                have hγ0_mem : γ0 ∈ galElems := hγ0_eq ▸ List.getElem_mem hi0_lt.1
                obtain ⟨hγR_v, hγR_eq⟩ := hι_poly γ0 (hwf.gal_valid γ0 hγ0_mem).1
                have hev_γ := ML.polyToF_eval hγR_v (hroots_v θ0 hθ0_mem)
                obtain ⟨himg_v, himg_eq⟩ := hφ_act θ0 (hroots_v θ0 hθ0_mem)
                have hγ0_θ0 : ((Mg.polyToF (galElems[i0']'hi0_lt.1)).map ι.toRingHom).eval (ML.toF θ0) = φ (ML.toF θ0) := by
                  have h1 := (ML.eq_iff hev_γ.2 himg_v).mp heq_b
                  rw [hev_γ.1, hγR_eq, himg_eq] at h1
                  simpa [hγ0_eq] using h1
                refine ⟨r, hr, ι, hι_root, hφ_r, fun θ hθ => ?_⟩
                obtain ⟨i2, hi2⟩ := hex_i r hr ι hι_root hφ_r θ hθ
                refine ⟨i2, hi2, ?_⟩
                rw [← hcon_indep r hr ι hι_root hφ_r (ML.toF θ0) θ hθ0_root hθ ⟨i0', hi0_lt.1⟩ i2 hγ0_θ0 hi2]
                exact hbody
      · simp only [Bool.eq_false_iff.mpr hfix, Bool.not_false, ↓reduceIte] at hbody
        exact absurd hbody (by decide)
    · rintro ⟨r, hr, ι, hι_root, hφ_r, hforall_θ⟩
      refine ⟨r, hr, ?_⟩
      obtain ⟨hmod_v, hmod_eq⟩ := hφ_act r (hroots_v r (hrootsG_mem r |>.mp hr).1)
      have hfix : L.eq (polyMod K' (polyComp K' r sd.galElems[idx.val]) sd.minpoly) r = true :=
        (ML.eq_iff hmod_v (hroots_v r (hrootsG_mem r |>.mp hr).1)).mpr (hmod_eq.trans hφ_r)
      simp only [hfix, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ι', hι'_root, _, hι'_poly, _, ⟨θ_ex, hθ_ex_mem, hθ_ex_root⟩⟩ := h_covAtR_L r hr
      have hι_eq : ι' = ι := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, hι'_root, hι_root]
      subst hι_eq
      obtain ⟨hcovR_v, hcovR_eq⟩ := hι'_poly coverPoly hwf.cover_valid
      have hfind_some : ∃ θ0, sd.roots.find? (fun θ => L.isZero (polyEval L (coverPoly.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ)) = some θ0 := by
        cases hf : sd.roots.find? (fun θ => L.isZero (polyEval L (coverPoly.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ)) with
        | some θ0 => exact ⟨θ0, rfl⟩
        | none =>
            have hfalse := List.find?_eq_none.mp hf θ_ex hθ_ex_mem
            have hev := ML.polyToF_eval hcovR_v (hroots_v θ_ex hθ_ex_mem)
            have htrue : L.isZero (polyEval L (coverPoly.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ_ex) = true :=
              (ML.isZero_iff hev.2).mpr (by rw [hev.1, hcovR_eq]; exact hθ_ex_root)
            exact absurd htrue hfalse
      obtain ⟨θ0, hfind⟩ := hfind_some
      rw [hfind]
      dsimp only
      have hθ0_mem : θ0 ∈ sd.roots := List.mem_of_find?_eq_some hfind
      have hθ0_pred := List.find?_some hfind
      have hθ0_root : ((Mg.polyToF coverPoly).map ι'.toRingHom).eval (ML.toF θ0) = 0 := by
        have hev := ML.polyToF_eval hcovR_v (hroots_v θ0 hθ0_mem)
        have hz := (ML.isZero_iff hev.2).mp hθ0_pred
        rwa [hev.1, hcovR_eq] at hz
      obtain ⟨i_w, hi_w_eq, hi_w_con⟩ := hforall_θ (ML.toF θ0) hθ0_root
      have hidx_some : ∃ i0, (galElems.zipIdx).findSome? (fun (γ, i) =>
          if L.eq (polyEval L (γ.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ0)
              (polyMod K' (polyComp K' θ0 sd.galElems[idx.val]) sd.minpoly) then some i else none) = some i0 := by
        cases hf : (galElems.zipIdx).findSome? (fun (γ, i) =>
            if L.eq (polyEval L (γ.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ0)
                (polyMod K' (polyComp K' θ0 sd.galElems[idx.val]) sd.minpoly) then some i else none) with
        | some i0 => exact ⟨i0, rfl⟩
        | none =>
            have hmem_z : (galElems[i_w], i_w.val) ∈ galElems.zipIdx := by
              rw [List.mem_zipIdx_iff_getElem?]
              simp [List.getElem?_eq_getElem i_w.isLt]
            have hnone := List.findSome?_eq_none_iff.mp hf (galElems[i_w], i_w.val) hmem_z
            obtain ⟨hγR_v, hγR_eq⟩ := hι'_poly galElems[i_w] (hwf.gal_valid _ (List.getElem_mem i_w.isLt)).1
            have hev_γ := ML.polyToF_eval hγR_v (hroots_v θ0 hθ0_mem)
            obtain ⟨himg_v, himg_eq⟩ := hφ_act θ0 (hroots_v θ0 hθ0_mem)
            have heq_t : L.eq (polyEval L (galElems[i_w].map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ0)
                (polyMod K' (polyComp K' θ0 sd.galElems[idx.val]) sd.minpoly) = true :=
              (ML.eq_iff hev_γ.2 himg_v).mpr (by rw [hev_γ.1, hγR_eq, himg_eq]; exact hi_w_eq)
            dsimp only at hnone; rw [if_pos heq_t] at hnone; cases hnone
      obtain ⟨i0, hidx⟩ := hidx_some
      rw [hidx]
      obtain ⟨⟨γ0, i0'⟩, hmem_zip, hsome⟩ := List.exists_of_findSome?_eq_some hidx
      have hi0_lt : i0' < galElems.length ∧ galElems[i0']? = some γ0 := by
        have h1 := List.mem_zipIdx_iff_getElem?.mp hmem_zip
        simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and] at h1
        refine ⟨?_, h1⟩
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
        cases h1
      have hi0_eq : i0' = i0 := by
        dsimp only at hsome; split_ifs at hsome with heq_b
        exact Option.some.inj hsome
      subst hi0_eq
      have heq_b : L.eq (polyEval L (γ0.map fun c => polyMod K' (polyComp K' c r) sd.minpoly) θ0)
          (polyMod K' (polyComp K' θ0 sd.galElems[idx.val]) sd.minpoly) = true := by
        dsimp only at hsome; split_ifs at hsome with h1
        exact h1
      have hγ0_eq : galElems[i0']'hi0_lt.1 = γ0 := by
        have := hi0_lt.2; rw [List.getElem?_eq_getElem hi0_lt.1] at this; exact Option.some.inj this
      have hγ0_mem : γ0 ∈ galElems := hγ0_eq ▸ List.getElem_mem hi0_lt.1
      obtain ⟨hγR_v, hγR_eq⟩ := hι'_poly γ0 (hwf.gal_valid γ0 hγ0_mem).1
      have hev_γ := ML.polyToF_eval hγR_v (hroots_v θ0 hθ0_mem)
      obtain ⟨himg_v, himg_eq⟩ := hφ_act θ0 (hroots_v θ0 hθ0_mem)
      have hγ0_θ0 : ((Mg.polyToF (galElems[i0']'hi0_lt.1)).map ι'.toRingHom).eval (ML.toF θ0) = φ (ML.toF θ0) := by
        have h1 := (ML.eq_iff hev_γ.2 himg_v).mp heq_b
        rw [hev_γ.1, hγR_eq, himg_eq] at h1
        simpa [hγ0_eq] using h1
      dsimp only
      rw [hcon_indep r hr ι' hι'_root hφ_r (ML.toF θ0) (ML.toF θ0) hθ0_root hθ0_root ⟨i0', hi0_lt.1⟩ i_w hγ0_θ0 hi_w_eq]
      exact hi_w_con
  -- `stMain` is WF (including `con_closed` via `hcon'_iff`!), `CoverDefinedOfNZ`, and contains `towerDenoms`:
  have hstMain_wf : TowerStratumWFAt M₀ stMain F' M' := by
    refine ⟨hB', fun u hu => (hnz_all_v u hu).1, fun u hu => (hnz_all_v u hu).2,
      hm_v, hm_mon, hm_irred, hm_sep, hsd_gal_v, hsd_splits, hsd_nodup, hsd_len,
      by simp only [stMain, con', List.length_map], ?_⟩
    intro i j k; dsimp only; intro hconj
    obtain ⟨φi, hφi_act, hφi_root⟩ := mkEnd i
    obtain ⟨φj, hφj_act, hφj_root⟩ := mkEnd j
    obtain ⟨φk, hφk_act, hφk_root⟩ := mkEnd k
    have hcomp_eq : φi.comp φj = φj.comp φk := by
      haveI : FiniteDimensional F' (AdjoinRoot (M'.polyToF sd.minpoly)) := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
      have hgen : (φi.comp φj) (AdjoinRoot.root (M'.polyToF sd.minpoly)) =
          (φj.comp φk) (AdjoinRoot.root (M'.polyToF sd.minpoly)) := by
        simp only [AlgHom.comp_apply, hφj_root, hφk_root]
        have h1 : φi (ML.toF sd.galElems[j]) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF sd.galElems[j]).comp (M'.polyToF sd.galElems[i])) := by
          rw [← (hφi_act sd.galElems[j] (hsd_gal_v _ (List.getElem_mem j.isLt))).2]
          have hcv := M'.polyValid_comp (hsd_gal_v _ (List.getElem_mem j.isLt)).1 (hsd_gal_v _ (List.getElem_mem i.isLt)).1
          obtain ⟨_, hme, _⟩ := M'.polyMod_spec hcv hm_v hm_mon.ne_zero
          have hmk_c : ML.toF (polyMod K' (polyComp K' sd.galElems[j] sd.galElems[i]) sd.minpoly) =
              AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' sd.galElems[j] sd.galElems[i])) := by
            change AdjoinRoot.mk _ _ = _; rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
            obtain ⟨q, hq⟩ := hme; exact ⟨-q, by linear_combination -hq⟩
          rw [hmk_c]; congr 1
          exact M'.polyToF_comp (hsd_gal_v _ (List.getElem_mem j.isLt)).1 (hsd_gal_v _ (List.getElem_mem i.isLt)).1
        have h2 : φj (ML.toF sd.galElems[k]) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF sd.galElems[k]).comp (M'.polyToF sd.galElems[j])) := by
          rw [← (hφj_act sd.galElems[k] (hsd_gal_v _ (List.getElem_mem k.isLt))).2]
          have hcv := M'.polyValid_comp (hsd_gal_v _ (List.getElem_mem k.isLt)).1 (hsd_gal_v _ (List.getElem_mem j.isLt)).1
          obtain ⟨_, hme, _⟩ := M'.polyMod_spec hcv hm_v hm_mon.ne_zero
          have hmk_c : ML.toF (polyMod K' (polyComp K' sd.galElems[k] sd.galElems[j]) sd.minpoly) =
              AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' sd.galElems[k] sd.galElems[j])) := by
            change AdjoinRoot.mk _ _ = _; rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
            obtain ⟨q, hq⟩ := hme; exact ⟨-q, by linear_combination -hq⟩
          rw [hmk_c]; congr 1
          exact M'.polyToF_comp (hsd_gal_v _ (List.getElem_mem k.isLt)).1 (hsd_gal_v _ (List.getElem_mem j.isLt)).1
        rw [h1, h2]; exact hconj
      exact (AdjoinRoot.powerBasis hm_mon.ne_zero).algHom_ext (by rwa [AdjoinRoot.powerBasis_gen hm_mon.ne_zero])
    have hφj_bij : Function.Bijective φj := by
      haveI : FiniteDimensional F' (AdjoinRoot (M'.polyToF sd.minpoly)) := (AdjoinRoot.powerBasis hm_mon.ne_zero).finite
      exact ⟨φj.injective, LinearMap.surjective_of_injective (f := φj.toLinearMap) φj.injective⟩
    let e_j : AdjoinRoot (M'.polyToF sd.minpoly) ≃ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly) :=
      AlgEquiv.ofBijective φj hφj_bij
    rw [Bool.eq_iff_iff, hcon'_iff i φi hφi_act, hcon'_iff k φk hφk_act]
    -- Helper: `e : L ≃ₐ[F'] L` conjugates the witness `(r, ι, θ ↦ i)` between `φ₁` and `φ₂` when `φ₁ ∘ e = e ∘ φ₂`!
    have hconj_dir : ∀ (φ₁ φ₂ : AdjoinRoot (M'.polyToF sd.minpoly) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly))
        (e : AdjoinRoot (M'.polyToF sd.minpoly) ≃ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
        (∀ x, φ₁ (e x) = e (φ₂ x)) →
        (∃ (r : Poly (s'.Elem α₀)) (hr : r ∈ rootsG)
          (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
          ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r ∧
          φ₂ (ML.toF r) = ML.toF r ∧
          ∀ (θ : AdjoinRoot (M'.polyToF sd.minpoly)),
            ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ = 0 →
            ∃ (i : Fin galElems.length),
              ((Mg.polyToF galElems[i]).map ι.toRingHom).eval θ = φ₂ θ ∧ con.getD i.val false = true) →
        (∃ (r : Poly (s'.Elem α₀)) (hr : r ∈ rootsG)
          (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly)),
          ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r ∧
          φ₁ (ML.toF r) = ML.toF r ∧
          ∀ (θ : AdjoinRoot (M'.polyToF sd.minpoly)),
            ((Mg.polyToF coverPoly).map ι.toRingHom).eval θ = 0 →
            ∃ (i : Fin galElems.length),
              ((Mg.polyToF galElems[i]).map ι.toRingHom).eval θ = φ₁ θ ∧ con.getD i.val false = true) := by
      intro φ₁ φ₂ e he ⟨r, hr, ι, hι_root, hφ₂_r, hθ_all⟩
      have her0 : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (e (ML.toF r)) = 0 := by
        have hhom : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (e (ML.toF r)) =
            e (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r)) := by
          rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
          change Polynomial.aeval (e (ML.toF r)) (M'.polyToF g) = e (Polynomial.aeval (ML.toF r) (M'.polyToF g))
          exact Polynomial.aeval_algHom_apply e.toAlgHom (ML.toF r) (M'.polyToF g)
        rw [hhom, (hrootsG_mem r).mp hr |>.2, map_zero]
      rw [hg_splits_L, Polynomial.eval_list_prod] at her0
      obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp her0)
      obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hf0_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
      refine ⟨r1, hr1, e.toAlgHom.comp ι, by rw [AlgHom.comp_apply, hι_root]; exact hv0,
        by rw [← hv0, he, hφ₂_r], fun θ hθ => ?_⟩
      have hθ0 : ((Mg.polyToF coverPoly).map ι.toRingHom).eval (e.symm θ) = 0 := by
        apply e.injective; rw [map_zero]
        have hhom := Polynomial.hom_eval₂ (Mg.polyToF coverPoly) ι.toRingHom e.toRingHom (e.symm θ)
        rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map] at hhom
        change e.toRingHom (((Mg.polyToF coverPoly).map ι.toRingHom).eval (e.symm θ)) = 0
        rw [hhom]
        have he_eq : e.toRingHom (e.symm θ) = θ := e.apply_symm_apply θ
        rw [he_eq]; exact hθ
      obtain ⟨iw, hiw_eq, hiw_con⟩ := hθ_all (e.symm θ) hθ0
      refine ⟨iw, ?_, hiw_con⟩
      have hhom := Polynomial.hom_eval₂ (Mg.polyToF galElems[iw]) ι.toRingHom e.toRingHom (e.symm θ)
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map] at hhom
      change ((Mg.polyToF galElems[iw]).map (e.toRingHom.comp ι.toRingHom)).eval θ = φ₁ θ
      have he_eq : e.toRingHom (e.symm θ) = θ := e.apply_symm_apply θ
      rw [← he_eq, ← hhom, hiw_eq]
      change e (φ₂ (e.symm θ)) = φ₁ (e (e.symm θ))
      rw [← he]
    constructor
    · exact hconj_dir φk φi e_j.symm (fun x => by
        apply e_j.injective
        have h1 := AlgHom.congr_fun hcomp_eq (e_j.symm x)
        simp only [AlgHom.comp_apply] at h1
        change φj (φk (e_j.symm x)) = φj (e_j.symm (φi x))
        rw [← h1]
        have h2 : φj (e_j.symm x) = x := e_j.apply_symm_apply x
        have h3 : φj (e_j.symm (φi x)) = φi x := e_j.apply_symm_apply (φi x)
        rw [h2, h3])
    · exact hconj_dir φi φk e_j (fun x => AlgHom.congr_fun hcomp_eq x)
  have hstMain_cov : CoverDefinedOfNZ engM stMain :=
    coverDefinedOfNZ_of_denoms hstMain_wf
      (fun c hc d hd => List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))))))), by
        have hdv := elemDenoms_valid hB' c (hm_v c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        rw [hz]; rfl⟩))
      (fun g0 hg0 c hc d hd => List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g0, hg0, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)))))))), by
        have hdv := elemDenoms_valid hB' c ((hsd_gal_v g0 hg0).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        rw [hz]; rfl⟩))
  have htd_sub : ∀ d ∈ towerDenoms eng.K₀ B', d ∈ stMain.nonzeros := fun d hd => by
    have hdv := towerDenoms_valid hB' d hd
    have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hd),
      by rw [hz]; rfl⟩)
  refine ⟨hstMain_wf, hstMain_cov, htd_sub, hnz_all_v, ?_⟩
  -- =========================================================================
  -- PART 4 & 5: Pointwise equivalence & covering on `stMain`.
  -- =========================================================================
  intro K _ _ bound hK hb a
  have hBad0_le : hBad0 ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
  have hst_h : towerStratumHeight eng.elemHeight st ≤ bound := le_trans (le_max_left _ _) hBad0_le
  have hdiscG_h : elemHeightTower eng.elemHeight discG ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hBad0_le)
  have hresNZ_h : listHeightTower eng.elemHeight resNZ ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hBad0_le)
  have hdiscSD_h : elemHeightTower eng.elemHeight discSD ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb))
  have hdiscComp_h : elemHeightTower eng.elemHeight discComp ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)))
  have hcomp_h : polyHeightTower eng.elemHeight compPoly ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)))
  have hroots_h : polyListHeightTower eng.elemHeight sd.roots ≤ bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
  have hstM_h : towerStratumHeight eng.elemHeight stMain ≤ bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
  have hg_h : ∀ c ∈ g, elemHeightTower eng.elemHeight c ≤ bound := fun c hc => by
    have hst_h' : towerStratumHeight eng.elemHeight
        (TowerStratum.mk (.alg s') (.alg B' g e_old) nonzeros coverPoly galElems con) ≤ bound := hst_h
    dsimp only [towerStratumHeight, towerHeight] at hst_h'
    have h1 : elemHeightTower eng.elemHeight c ≤ polyHeightTower eng.elemHeight g := (foldl_max_le _ g 1).2 c hc
    have h2 : polyHeightTower eng.elemHeight g ≤ max (towerHeight eng.elemHeight B') (polyHeightTower eng.elemHeight g) :=
      le_max_right _ _
    exact le_trans h1 (le_trans h2 (le_trans (foldl_max_le _ nonzeros _).1
      (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ galElems _).1 hst_h'))))
  have hnz_c_h : ∀ u ∈ nonzeros, ∀ c ∈ u, elemHeightTower eng.elemHeight c ≤ bound := fun u hu c hc => by
    dsimp only [towerStratumHeight, st] at hst_h
    exact le_trans ((foldl_max_le _ u 1).2 c hc)
      (le_trans ((foldl_max_le _ nonzeros _).2 u hu)
        (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ galElems _).1 hst_h)))
  have hcov_c_h : ∀ p ∈ coverPoly, ∀ c ∈ p, elemHeightTower eng.elemHeight c ≤ bound := fun p hp c hc => by
    dsimp only [towerStratumHeight, st] at hst_h
    exact le_trans ((foldl_max_le _ p 1).2 c hc)
      (le_trans ((foldl_max_le _ coverPoly 1).2 p hp)
        (le_trans (le_max_right _ _) (le_trans (foldl_max_le _ galElems _).1 hst_h)))
  have hgal_c_h : ∀ γ ∈ galElems, ∀ p ∈ γ, ∀ c ∈ p, elemHeightTower eng.elemHeight c ≤ bound := fun γ hγ p hp c hc => by
    dsimp only [towerStratumHeight, st] at hst_h
    exact le_trans ((foldl_max_le _ p 1).2 c hc)
      (le_trans ((foldl_max_le _ γ 1).2 p hp) ((foldl_max_le _ galElems _).2 γ hγ |>.trans hst_h))
  constructor
  · -- Soundness on `stMain`:
    intro hptM
    obtain ⟨F2, _, M2, hB2, R', φ', hsp', hnz', hcov', hgal', hm_R', hm_sep'⟩ := hptM
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB2; cases hinst; cases hM
    have hg_def : ∀ c ∈ g, ElemDefinedAt engM hK B' a c := fun c hc => by
      apply elemDefinedAt_of_elemDenoms hsp' c (hg_v c hc) (hg_h c hc)
      intro d hd
      have hdv := elemDenoms_valid hB' c (hg_v c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))),
        by rw [hz]; rfl⟩))).2
    have hg_R' := poly_mem_subring_of_defined hsp' hg_def
    have hcomp_def : ∀ c ∈ compPoly, ElemDefinedAt engM hK B' a c := fun c hc => by
      apply elemDefinedAt_of_elemDenoms hsp' c (hcomp_v c hc)
        (le_trans ((foldl_max_le _ compPoly 1).2 c hc) hcomp_h)
      intro d hd
      have hdv := elemDenoms_valid hB' c (hcomp_v c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))))), by rw [hz]; rfl⟩))).2
    have hcomp_R' := poly_mem_subring_of_defined hsp' hcomp_def
    have hcomp_K_sep : (polyMapSubring φ' (M'.polyToF compPoly) hcomp_R').Separable := by
      obtain ⟨_, _, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ' hcomp_v hcomp_mon hcomp_deg_pos hcomp_R'
      apply hdisc_iff.mp
      have hz : (B'.field eng.K₀).isZero discComp = false :=
        Bool.eq_false_iff.mpr ((M'.isZero_iff hdiscComp_v.1).not.mpr hdiscComp_v.2)
      exact (hnz' discComp (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..),
        by rw [hz]; rfl⟩))).2.choose_spec
    have hroots_def : ∀ r ∈ sd.roots, ∀ c ∈ r, ElemDefinedAt engM hK B' a c := fun r hr c hc => by
      apply elemDefinedAt_of_elemDenoms hsp' c ((hroots_v r hr).1 c hc)
        (le_trans ((foldl_max_le _ r 1).2 c hc) (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h))
      intro d hd
      have hdv := elemDenoms_valid hB' c ((hroots_v r hr).1 c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))))))),
        by rw [hz]; rfl⟩))).2
    have hroots_R' : ∀ r ∈ sd.roots, ∀ j, (M'.polyToF r).coeff j ∈ R' := fun r hr =>
      poly_mem_subring_of_defined hsp' (hroots_def r hr)
    have hcov_def_B' : ∀ p ∈ coverPoly, ∀ c ∈ p, ElemDefinedAt engM hK B' a c := fun p hp c hc => by
      apply elemDefinedAt_of_elemDenoms hsp' c ((hwf.cover_valid p hp).1 c hc) (hcov_c_h p hp c hc)
      intro d hd
      have hdv := elemDenoms_valid hB' c ((hwf.cover_valid p hp).1 c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))))), by rw [hz]; rfl⟩))).2
    have hgal_def_B' : ∀ γ ∈ galElems, ∀ p ∈ γ, ∀ c ∈ p, ElemDefinedAt engM hK B' a c := fun γ hγ p hp c hc => by
      apply elemDefinedAt_of_elemDenoms hsp' c (((hwf.gal_valid γ hγ).1 p hp).1 c hc) (hgal_c_h γ hγ p hp c hc)
      intro d hd
      have hdv := elemDenoms_valid hB' c (((hwf.gal_valid γ hγ).1 p hp).1 c hc) d hd
      have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
      exact (hnz' d (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨γ, hγ, List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩⟩)))),
        by rw [hz]; rfl⟩))).2
    -- Frobenius root `β` of `sd.minpoly_K`:
    obtain ⟨β, hβ_root, i_sd, hsd_gal_R, hβ_frob', hmain_iff⟩ :=
      exists_frob_root_alg hstMain_wf hsp' hnz' hcov' hgal' hm_R' hm_sep'
    obtain ⟨φ_sd, hφ_sd_act, _⟩ := mkEnd i_sd
    let Kbar := AlgebraicClosure K
    let iK : K →+* Kbar := algebraMap K Kbar
    have hβ_root' : (polyMapSubring (iK.comp φ') (M'.polyToF sd.minpoly) hm_R').eval β = 0 := by
      rw [polyMapSubring_comp_map]; exact hβ_root
    let ψ := adjoinRootSpecHom (iK.comp φ') hm_mon hm_R' hβ_root'
    have hcomp_splits_Kbar : (polyMapSubring φ' (M'.polyToF compPoly) hcomp_R').map iK =
        (sd.roots.attach.map fun ⟨r, hr⟩ =>
          (Polynomial.X : Polynomial Kbar) -
            Polynomial.C (((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr)).map iK).eval β)).prod :=
      splits_evalβ hm_v hm_mon hm_irred φ' hβ_root hcomp_R' hroots_R' hroots_splits'
    have hg_splits_Kbar : (polyMapSubring φ' (M'.polyToF g) hg_R').map iK =
        (rootsG.attach.map fun ⟨r, hr⟩ =>
          (Polynomial.X : Polynomial Kbar) -
            Polynomial.C (((polyMapSubring φ' (M'.polyToF r) (hroots_R' r (hrootsG_mem r |>.mp hr).1)).map iK).eval β)).prod :=
      splits_evalβ hm_v hm_mon hm_irred φ' hβ_root hg_R' (fun r hr => hroots_R' r (hrootsG_mem r |>.mp hr).1) hg_splits_L
    -- Injectivity of `r ↦ r_K(β)` on `sd.roots` (from `hcomp_K_sep`!):
    have hroots_Kbar_nodup : (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
        ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β).Nodup := by
      have hnodup_roots := Polynomial.nodup_roots (hcomp_K_sep.map (f := iK))
      have hne : ∀ x ∈ sd.roots.attach.map (fun ⟨r0, hr0⟩ =>
          (Polynomial.X : Polynomial Kbar) -
            Polynomial.C (((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β)), x ≠ 0 := by
        intro x hx; obtain ⟨⟨r0, hr0⟩, _, rfl⟩ := List.mem_map.mp hx; exact Polynomial.X_sub_C_ne_zero _
      have hroots_eq : ((polyMapSubring φ' (M'.polyToF compPoly) hcomp_R').map iK).roots =
          ↑(sd.roots.attach.map fun ⟨r0, hr0⟩ =>
            ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β) := by
        rw [hcomp_splits_Kbar, Polynomial.roots_list_prod _ (fun h0 => hne 0 h0 rfl)]
        simp only [← Multiset.map_coe, Multiset.bind_map, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rw [hroots_eq] at hnodup_roots
      exact Multiset.coe_nodup.mp hnodup_roots
    have hroots_inj : ∀ {r1 r2 : Poly (s'.Elem α₀)} (hr1 : r1 ∈ sd.roots) (hr2 : r2 ∈ sd.roots),
        ((polyMapSubring φ' (M'.polyToF r1) (hroots_R' r1 hr1)).map iK).eval β =
        ((polyMapSubring φ' (M'.polyToF r2) (hroots_R' r2 hr2)).map iK).eval β →
        ML.toF r1 = ML.toF r2 := by
      intro r1 r2 hr1 hr2 heq_ev
      obtain ⟨i1, hi1, hr1_eq⟩ := List.getElem_of_mem hr1
      obtain ⟨i2, hi2, hr2_eq⟩ := List.getElem_of_mem hr2
      have hi_eq : i1 = i2 := by
        by_contra hne
        have hnd := List.nodup_iff_injective_getElem.mp hroots_Kbar_nodup
        have hi1' : i1 < (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
            ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β).length := by simp [hi1]
        have hi2' : i2 < (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
            ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β).length := by simp [hi2]
        have hval_eq : (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
            ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β)[i1]'hi1' =
            (sd.roots.attach.map fun ⟨r0, hr0⟩ =>
            ((polyMapSubring φ' (M'.polyToF r0) (hroots_R' r0 hr0)).map iK).eval β)[i2]'hi2' := by
          simp only [List.getElem_map, List.getElem_attach]
          have h1 : polyMapSubring φ' (M'.polyToF sd.roots[i1]) (hroots_R' sd.roots[i1] (List.getElem_mem hi1)) =
              polyMapSubring φ' (M'.polyToF r1) (hroots_R' r1 hr1) := by congr 1; exact congrArg M'.polyToF hr1_eq
          have h2 : polyMapSubring φ' (M'.polyToF sd.roots[i2]) (hroots_R' sd.roots[i2] (List.getElem_mem hi2)) =
              polyMapSubring φ' (M'.polyToF r2) (hroots_R' r2 hr2) := by congr 1; exact congrArg M'.polyToF hr2_eq
          rw [h1, h2]; exact heq_ev
        exact hne (congrArg Fin.val (hnd (a₁ := ⟨i1, hi1'⟩) (a₂ := ⟨i2, hi2'⟩) hval_eq))
      subst hi_eq; rw [← hr1_eq, hr2_eq]
    -- Key: for any `p ∈ sd.roots`, `ψ(φ_sd(ML.toF p)) = (p_K(β)) ^ |K|`!
    have hφ_sd_ψ : ∀ (p : Poly (s'.Elem α₀)) (hp : p ∈ sd.roots),
        ∃ hmem : φ_sd (ML.toF p) ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly),
          ψ ⟨φ_sd (ML.toF p), hmem⟩ =
            (((polyMapSubring φ' (M'.polyToF p) (hroots_R' p hp)).map iK).eval β) ^ Fintype.card K := by
      intro p hp
      obtain ⟨hmod_v, hmod_eq⟩ := hφ_sd_act p (hroots_v p hp)
      have hcomp_v := M'.polyValid_comp (hroots_v p hp).1 (hsd_gal_v _ (List.getElem_mem i_sd.isLt)).1
      obtain ⟨_, hme, _⟩ := M'.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
      have hmk_eq : φ_sd (ML.toF p) = AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF p).comp (M'.polyToF sd.galElems[i_sd])) := by
        rw [← hmod_eq]
        have hmk_c : ML.toF (polyMod K' (polyComp K' p sd.galElems[i_sd]) sd.minpoly) =
            AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' p sd.galElems[i_sd])) := by
          change AdjoinRoot.mk _ _ = _; rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
          obtain ⟨q, hq⟩ := hme; exact ⟨-q, by linear_combination -hq⟩
        rw [hmk_c]; congr 1
        exact M'.polyToF_comp (hroots_v p hp).1 (hsd_gal_v _ (List.getElem_mem i_sd.isLt)).1
      obtain ⟨hc_R, hc_map⟩ := polyMapSubring_comp_aux φ' (M'.polyToF p) (M'.polyToF sd.galElems[i_sd])
        (hroots_R' p hp) (hsd_gal_R i_sd)
      obtain ⟨hmem_c, heq_c⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' hc_R
      refine ⟨hmk_eq.symm ▸ hmem_c, ?_⟩
      have hsub : (⟨φ_sd (ML.toF p), hmk_eq.symm ▸ hmem_c⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
          ⟨AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF p).comp (M'.polyToF sd.galElems[i_sd])), hmem_c⟩ :=
        Subtype.ext hmk_eq
      rw [hsub]
      change (adjoinRootSpecHom (iK.comp φ') hm_mon hm_R' hβ_root') _ = _
      rw [heq_c, polyMapSubring_comp_map, hc_map, Polynomial.map_comp, Polynomial.eval_comp,
          ← hβ_frob', eval_map_frob_pow]
    -- Key bridge: for any `y : K` with `g_K.eval y = 0`, `x₀ : K` with `frobPowK e_old x₀ = y`,
    -- and `r ∈ rootsG` with `r_K(β) = iK y` (`ι_r : AdjoinRoot g →ₐ[F'] L` sending `root g ↦ ML.toF r`):
    -- (a) `st.PointOn (Fin.cons x₀ a)` holds;
    -- (b) for any `P : Poly (Poly (s'.Elem α₀))` with coeffs defined on `B'`,
    --     `polyMapSubring ψ ((Mg.polyToF P).map ι_r) = (polyMapSubring (specLocHom ψ_alg) (Mg.polyToF P)).map iK`!
    have hbridge : ∀ (y x₀ : K)
        (hy : (polyMapSubring φ' (M'.polyToF g) hg_R').eval y = 0)
        (hx₀ : (if eng.charP = 0 then x₀ else x₀ ^ (eng.charP ^ e_old)) = y)
        (r : Poly (s'.Elem α₀)) (hr : r ∈ rootsG)
        (ι : AdjoinRoot (M'.polyToF g) →ₐ[F'] AdjoinRoot (M'.polyToF sd.minpoly))
        (hι_root : ι (AdjoinRoot.root (M'.polyToF g)) = ML.toF r)
        (hr_y : ((polyMapSubring φ' (M'.polyToF r) (hroots_R' r (hrootsG_mem r |>.mp hr).1)).map iK).eval β = iK y),
        ∃ (hroot_x₀ : (polyMapSubring φ' (M'.polyToF g) hg_R').eval
            (if eng.charP = 0 then x₀ else x₀ ^ (eng.charP ^ e_old)) = 0),
          let ψ_alg := adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀
          ∃ (hsp_alg : TowerSpec engM hK (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old)
              (Fin.cons x₀ a) (specLocSubring ψ_alg) (specLocHom ψ_alg))
            (hnz_alg : ∀ u ∈ nonzeros, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) u ∧
              ∃ hu : Mg.toF u ∈ specLocSubring ψ_alg, specLocHom ψ_alg ⟨Mg.toF u, hu⟩ ≠ 0)
            (hcov_alg : ∀ c ∈ coverPoly, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) c)
            (hgal_alg : ∀ γ ∈ galElems, ∀ c ∈ γ, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) c)
            (hcov_R_alg : ∀ j, (Mg.polyToF coverPoly).coeff j ∈ specLocSubring ψ_alg)
            (hcov_sep_alg : (polyMapSubring (specLocHom ψ_alg) (Mg.polyToF coverPoly) hcov_R_alg).Separable),
          st.PointOn engM hK (Fin.cons x₀ a) ∧
          (∀ (P : Poly (Poly (s'.Elem α₀))) (hP_v : Mg.PolyValid P)
              (hP_def : ∀ p ∈ P, ∀ c ∈ p, ElemDefinedAt engM hK B' a c)
              (hP_R : ∀ j, (Mg.polyToF P).coeff j ∈ specLocSubring ψ_alg),
              ∃ hP_RL : ∀ j, ((Mg.polyToF P).map ι.toRingHom).coeff j ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly),
                polyMapSubring ψ ((Mg.polyToF P).map ι.toRingHom) hP_RL =
                  (polyMapSubring (specLocHom ψ_alg) (Mg.polyToF P) hP_R).map iK) := by
      intro y x₀ hy hx₀ r hr ι hι_root hr_y
      have hroot_x₀ : (polyMapSubring φ' (M'.polyToF g) hg_R').eval
          (if eng.charP = 0 then x₀ else x₀ ^ (eng.charP ^ e_old)) = 0 := by rw [hx₀]; exact hy
      let ψ_alg := adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀
      have hsp_alg : TowerSpec engM hK (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old)
          (Fin.cons x₀ a) (specLocSubring ψ_alg) (specLocHom ψ_alg) := by
        have h1 : (Fin.cons x₀ a : Fin (n + 1) → K) ∘ Fin.succ = a := by funext i; rfl
        have h2 : (Fin.cons x₀ a : Fin (n + 1) → K) 0 = x₀ := rfl
        have hsp_a : TowerSpec engM hK hB' ((Fin.cons x₀ a : Fin (n + 1) → K) ∘ Fin.succ) R' φ' := by
          rw [h1]; exact hsp'
        have hroot_a : (polyMapSubring φ' (M'.polyToF g) hg_R').eval
            (frobPowK eng.charP e_old ((Fin.cons x₀ a : Fin (n + 1) → K) 0)) = 0 := by
          rw [h2]; exact hroot_x₀
        exact TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp_a hg_R' hroot_a
      have hnz_alg : ∀ u ∈ nonzeros, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) u ∧
          ∃ hu : Mg.toF u ∈ specLocSubring ψ_alg, specLocHom ψ_alg ⟨Mg.toF u, hu⟩ ≠ 0 := by
        intro u hu
        have hu_def : ∀ c ∈ u, ElemDefinedAt engM hK B' a c := fun c hc => by
          apply elemDefinedAt_of_elemDenoms hsp' c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_c_h u hu c hc)
          intro d hd
          have hdv := elemDenoms_valid hB' c ((hwf.nonzeros_valid u hu).1 c hc) d hd
          have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          exact (hnz' d (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))),
            by rw [hz]; rfl⟩))).2
        have hu_R' := poly_mem_subring_of_defined hsp' hu_def
        have hres_ne : ∀ β0 : AlgebraicClosure K,
            ((polyMapSubring φ' (M'.polyToF g) hg_R').map (algebraMap K (AlgebraicClosure K))).eval β0 = 0 →
            ((polyMapSubring φ' (M'.polyToF u) hu_R').map (algebraMap K (AlgebraicClosure K))).eval β0 ≠ 0 := by
          obtain ⟨_, _, hres_iff⟩ := polyResultant_spec_subring φ' hg_v (hwf.nonzeros_valid u hu).1
            hg_mon hg_irred.natDegree_pos hg_R' hu_R'
          apply hres_iff.mp
          have hr_mem : polyResultant K' g u ∈ resNZ := List.mem_map.mpr ⟨u, hu, rfl⟩
          have hrv := hresNZ_v _ hr_mem
          have hz : (B'.field eng.K₀).isZero (polyResultant K' g u) = false :=
            Bool.eq_false_iff.mpr ((M'.isZero_iff hrv.1).not.mpr hrv.2)
          exact (hnz' _ (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr_mem))))),
            by rw [hz]; rfl⟩))).2.choose_spec
        have hu_eval_ne : (polyMapSubring φ' (M'.polyToF u) hu_R').eval y ≠ 0 := by
          intro h0
          have h1 : ((polyMapSubring φ' (M'.polyToF g) hg_R').map iK).eval (iK y) = 0 := by
            rw [Polynomial.eval_map_apply, hy, map_zero]
          have h2 := hres_ne (iK y) h1
          rw [Polynomial.eval_map_apply, h0, map_zero] at h2
          exact h2 rfl
        obtain ⟨hmk_mem, hmk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R' hroot_x₀ hu_R'
        obtain ⟨hloc_mem, hloc_eq⟩ := specLocHom_mem ψ_alg hmk_mem
        refine ⟨hu_def, hloc_mem, ?_⟩
        change (specLocHom ψ_alg) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF u), hloc_mem⟩ ≠ 0
        rw [hloc_eq]
        change (adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF u), hmk_mem⟩ ≠ 0
        rw [hmk_eq, hx₀]; exact hu_eval_ne
      have hcov_alg : ∀ c ∈ coverPoly, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) c := hcov_def_B'
      have hgal_alg : ∀ γ ∈ galElems, ∀ c ∈ γ, ElemDefinedAt engM hK (.alg B' g e_old) (Fin.cons x₀ a) c := hgal_def_B'
      have hcov_R_alg := poly_mem_subring_of_defined hsp_alg hcov_alg
      -- Key coeff-level bridge: for any `p : Poly (s'.Elem α₀)` defined on `B'`,
      -- `ι (Mg.toF p) ∈ R_L` and `ψ (ι (Mg.toF p)) = iK (specLocHom ψ_alg (Mg.toF p))`!
      have hP_bridge : ∀ (P : Poly (Poly (s'.Elem α₀))) (hP_v : Mg.PolyValid P)
          (hP_def : ∀ p ∈ P, ∀ c ∈ p, ElemDefinedAt engM hK B' a c)
          (hP_R : ∀ j, (Mg.polyToF P).coeff j ∈ specLocSubring ψ_alg),
          ∃ hP_RL : ∀ j, ((Mg.polyToF P).map ι.toRingHom).coeff j ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly),
            polyMapSubring ψ ((Mg.polyToF P).map ι.toRingHom) hP_RL =
              (polyMapSubring (specLocHom ψ_alg) (Mg.polyToF P) hP_R).map iK := by
        intro P hP_v hP_def hP_R
        obtain ⟨ι', hι'_root, hι'_mk, _, _, _⟩ := h_covAtR_L r hr
        have hι_eq : ι' = ι := by
          apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
          rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, hι'_root, hι_root]
        subst hι_eq
        have hcoeff_b : ∀ (j : ℕ),
            ∃ hmem : ((Mg.polyToF P).map ι'.toRingHom).coeff j ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly),
              ψ ⟨((Mg.polyToF P).map ι'.toRingHom).coeff j, hmem⟩ =
                iK ((specLocHom ψ_alg) ⟨(Mg.polyToF P).coeff j, hP_R j⟩) := by
          intro j
          by_cases hj : j < P.length
          · let p := P[j]
            have hp_mem : p ∈ P := List.getElem_mem hj
            have hp_R' : ∀ k, (M'.polyToF p).coeff k ∈ R' := poly_mem_subring_of_defined hsp' (hP_def p hp_mem)
            have hcoeff_eq : (Mg.polyToF P).coeff j = Mg.toF p := by
              rw [Mg.polyToF_coeff, List.getElem?_eq_getElem hj]
            have hιp_eq : ι' (Mg.toF p) =
                AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF p).comp (M'.polyToF r)) := by
              change ι' (AdjoinRoot.mk (M'.polyToF g) (M'.polyToF p)) = _
              rw [← (hι'_mk p (hP_v p hp_mem).1).2]
              have hcv := M'.polyValid_comp (hP_v p hp_mem).1 (hroots_v r (hrootsG_mem r |>.mp hr).1).1
              obtain ⟨_, hme, _⟩ := M'.polyMod_spec hcv hm_v hm_mon.ne_zero
              have hmk_c : ML.toF (polyMod K' (polyComp K' p r) sd.minpoly) =
                  AdjoinRoot.mk (M'.polyToF sd.minpoly) (M'.polyToF (polyComp K' p r)) := by
                change AdjoinRoot.mk _ _ = _; rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
                obtain ⟨q, hq⟩ := hme; exact ⟨-q, by linear_combination -hq⟩
              rw [hmk_c]; congr 1
              exact M'.polyToF_comp (hP_v p hp_mem).1 (hroots_v r (hrootsG_mem r |>.mp hr).1).1
            obtain ⟨hc_R, hc_map⟩ := polyMapSubring_comp_aux φ' (M'.polyToF p) (M'.polyToF r)
              hp_R' (hroots_R' r (hrootsG_mem r |>.mp hr).1)
            obtain ⟨hmem_c, heq_c⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' hc_R
            have hval_eq : ((Mg.polyToF P).map ι'.toRingHom).coeff j =
                AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF p).comp (M'.polyToF r)) := by
              rw [Polynomial.coeff_map, hcoeff_eq]; exact hιp_eq
            refine ⟨hval_eq.symm ▸ hmem_c, ?_⟩
            have hsub1 : (⟨((Mg.polyToF P).map ι'.toRingHom).coeff j, hval_eq.symm ▸ hmem_c⟩ :
                adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
                ⟨AdjoinRoot.mk (M'.polyToF sd.minpoly) ((M'.polyToF p).comp (M'.polyToF r)), hmem_c⟩ :=
              Subtype.ext hval_eq
            rw [hsub1]
            change (adjoinRootSpecHom (iK.comp φ') hm_mon hm_R' hβ_root') _ = _
            rw [heq_c, polyMapSubring_comp_map, hc_map, Polynomial.map_comp, Polynomial.eval_comp, hr_y,
                Polynomial.eval_map_apply]
            obtain ⟨hmk_m, hmk_e⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R' hroot_x₀ hp_R'
            obtain ⟨hloc_m, hloc_e⟩ := specLocHom_mem ψ_alg hmk_m
            have hsub2 : (⟨(Mg.polyToF P).coeff j, hP_R j⟩ : specLocSubring ψ_alg) =
                ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF p), hloc_m⟩ := Subtype.ext hcoeff_eq
            rw [hsub2, hloc_e]
            change iK ((polyMapSubring φ' (M'.polyToF p) hp_R').eval y) =
              iK ((adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀) ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF p), hmk_m⟩)
            rw [hmk_e, hx₀]
          · have h0 : (Mg.polyToF P).coeff j = 0 := by
              rw [Mg.polyToF_coeff, List.getElem?_eq_none (not_lt.mp hj)]
            have h0m : ((Mg.polyToF P).map ι'.toRingHom).coeff j = 0 := by
              rw [Polynomial.coeff_map, h0, map_zero]
            have h0m_mem : ((Mg.polyToF P).map ι'.toRingHom).coeff j ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly) :=
              h0m.symm ▸ (adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)).zero_mem
            refine ⟨h0m_mem, ?_⟩
            have hsub_z1 : (⟨((Mg.polyToF P).map ι'.toRingHom).coeff j, h0m_mem⟩ :
                adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) = 0 := Subtype.ext h0m
            have hsub_z2 : (⟨(Mg.polyToF P).coeff j, hP_R j⟩ : specLocSubring ψ_alg) = 0 := Subtype.ext h0
            rw [hsub_z1, map_zero, hsub_z2, map_zero, map_zero]
        refine ⟨fun j => (hcoeff_b j).1, ?_⟩
        ext j; rw [polyMapSubring_coeff]
        exact (hcoeff_b j).2.trans (by rw [Polynomial.coeff_map, polyMapSubring_coeff])
      -- Prove `hcov_sep_alg` because `coverPoly_K.map iK ∣ compPoly_K.map iK` (which is separable!):
      have hcov_sep_alg : (polyMapSubring (specLocHom ψ_alg) (Mg.polyToF coverPoly) hcov_R_alg).Separable := by
        obtain ⟨hcov_RL, hcov_map⟩ := hP_bridge coverPoly hwf.cover_valid hcov_def_B' hcov_R_alg
        obtain ⟨ι', hι'_root, _, _, hdvd_comp, _⟩ := h_covAtR_L r hr
        have hι_eq : ι' = ι := by
          apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
          rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, hι'_root, hι_root]
        subst hι_eq
        obtain ⟨q_L, hq_L⟩ := hdvd_comp
        have hcomp_map_RL : ∀ j, ((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).coeff j ∈
            adjoinRootSpecSubring R' (M'.polyToF sd.minpoly) := fun j => by
          rw [Polynomial.coeff_map]; exact (adjoinRootSpecHom_of (iK.comp φ') hm_mon hm_R' hβ_root' (hcomp_R' j)).1
        have hq_RL : ∀ j, q_L.coeff j ∈ adjoinRootSpecSubring R' (M'.polyToF sd.minpoly) :=
          div_by_monic_mem_subring (hwf.cover_monic.map ι'.toRingHom) hcov_RL hcomp_map_RL hq_L
        have hmul_eq := polyMapSubring_mul ψ hcov_RL hq_RL
        have hlhs_comp : polyMapSubring ψ ((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))) hcomp_map_RL =
            (polyMapSubring φ' (M'.polyToF compPoly) hcomp_R').map iK := by
          ext j; rw [polyMapSubring_coeff]
          obtain ⟨hof_m, hof_e⟩ := adjoinRootSpecHom_of (iK.comp φ') hm_mon hm_R' hβ_root' (hcomp_R' j)
          have hsub : (⟨((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).coeff j, hcomp_map_RL j⟩ :
              adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
              ⟨AdjoinRoot.of (M'.polyToF sd.minpoly) ((M'.polyToF compPoly).coeff j), hof_m⟩ :=
            Subtype.ext (Polynomial.coeff_map _ _)
          rw [hsub]; exact hof_e.trans (by rw [Polynomial.coeff_map, polyMapSubring_coeff]; rfl)
        have hdvd_Kbar : (polyMapSubring (specLocHom ψ_alg) (Mg.polyToF coverPoly) hcov_R_alg).map iK ∣
            (polyMapSubring φ' (M'.polyToF compPoly) hcomp_R').map iK := by
          refine ⟨polyMapSubring ψ q_L hq_RL, ?_⟩
          rw [← hcov_map, ← hmul_eq, ← hlhs_comp]
          ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]
          congr 1; apply Subtype.ext; dsimp only; rw [hq_L]
        have hsep_Kbar : ((polyMapSubring (specLocHom ψ_alg) (Mg.polyToF coverPoly) hcov_R_alg).map iK).Separable :=
          Polynomial.Separable.of_dvd (hcomp_K_sep.map (f := iK)) hdvd_Kbar
        exact (Polynomial.separable_map iK).mp hsep_Kbar
      have hpt_st : st.PointOn engM hK (Fin.cons x₀ a) :=
        ⟨AdjoinRoot (M'.polyToF g), inferInstance, Mg, TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old,
         specLocSubring ψ_alg, specLocHom ψ_alg, hsp_alg, hnz_alg, hcov_alg, hgal_alg, hcov_R_alg, hcov_sep_alg⟩
      exact ⟨hroot_x₀, hsp_alg, hnz_alg, hcov_alg, hgal_alg, hcov_R_alg, hcov_sep_alg, hpt_st, hP_bridge⟩
    -- Now prove the main equivalence: `stMain.Holds engM hK a ↔ ∃ x₀, st.PointOn (Fin.cons x₀ a) ∧ st.Holds (Fin.cons x₀ a)`!
    rw [hmain_iff, hcon'_iff i_sd φ_sd hφ_sd_act]
    constructor
    · rintro ⟨r, hr, ι, hι_root, hφ_r, hforall_θ⟩
      have hr_sd := (hrootsG_mem r).mp hr |>.1
      obtain ⟨hmem_φr, hψ_φr⟩ := hφ_sd_ψ r hr_sd
      obtain ⟨hmem_r, hψ_r⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' r hr_sd)
      have hfrob_r : (((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr_sd)).map iK).eval β) ^ Fintype.card K =
          ((polyMapSubring φ' (M'.polyToF r) (hroots_R' r hr_sd)).map iK).eval β := by
        rw [← hψ_φr]
        have hsub : (⟨φ_sd (ML.toF r), hmem_φr⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
            ⟨ML.toF r, hmem_r⟩ := Subtype.ext hφ_r
        rw [hsub]; exact hψ_r.trans (by rw [polyMapSubring_comp_map])
      obtain ⟨y, hy_eq⟩ := (mem_range_algebraMap_iff_frob _).mpr hfrob_r
      have hy_root : (polyMapSubring φ' (M'.polyToF g) hg_R').eval y = 0 := by
        apply iK.injective; rw [map_zero, ← Polynomial.eval_map_apply, hg_splits_Kbar, hy_eq, Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      obtain ⟨x₀, hx₀⟩ := frobPow_surj_finField (engM.charP_K hK) e_old y
      dsimp only at hx₀
      obtain ⟨hroot_x₀, hsp_alg, hnz_alg, hcov_alg, hgal_alg, hcov_R_alg, hcov_sep_alg, hpt_st, hP_bridge⟩ :=
        hbridge y x₀ hy_root hx₀ r hr ι hι_root hy_eq.symm
      obtain ⟨ι', hι'_root, _, _, _, ⟨θ, hθ_sd, hθ_root⟩⟩ := h_covAtR_L r hr
      have hι_eq : ι' = ι := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, hι'_root, hι_root]
      subst hι_eq
      obtain ⟨i_w, hi_w_eq, hi_w_con⟩ := hforall_θ (ML.toF θ) hθ_root
      -- Map `θ` to `α := θ_K(β) ∈ Kbar` and apply `TowerStratum.holds_iff_at_root`!
      let α : Kbar := ((polyMapSubring φ' (M'.polyToF θ) (hroots_R' θ hθ_sd)).map iK).eval β
      obtain ⟨hcov_RL, hcov_map⟩ := hP_bridge coverPoly hwf.cover_valid hcov_def_B' hcov_R_alg
      obtain ⟨hmem_θ, hψ_θ⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' θ hθ_sd)
      have hψ_θ' : ψ ⟨ML.toF θ, hmem_θ⟩ = α := hψ_θ.trans (by rw [polyMapSubring_comp_map])
      have hα_root : ((polyMapSubring (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀))
          (Mg.polyToF coverPoly) hcov_R_alg).map iK).eval α = 0 := by
        rw [← hcov_map]
        obtain ⟨hmem_ev, hev_ψ⟩ := polyMapSubring_eval_eq ψ ((Mg.polyToF coverPoly).map ι'.toRingHom) hcov_RL hmem_θ hψ_θ'
        rw [hev_ψ, show (⟨_, hmem_ev⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) = 0 from Subtype.ext hθ_root, map_zero]
      obtain ⟨i_st, hi_R_st, hα_frob_st, hα_uniq_st, hholds_st⟩ :=
        TowerStratum.holds_iff_at_root hwf hsp_alg hnz_alg hcov_alg hgal_alg hcov_R_alg hcov_sep_alg α hα_root
      -- Show `i_st = i_w` because `((galElems[i_w])_K).eval α = α ^ |K|`!
      have hi_w_R := poly_mem_subring_of_defined hsp_alg (hgal_alg _ (List.getElem_mem i_w.isLt))
      obtain ⟨hγ_RL, hγ_map⟩ := hP_bridge galElems[i_w] (hwf.gal_valid _ (List.getElem_mem i_w.isLt)).1
        (hgal_def_B' _ (List.getElem_mem i_w.isLt)) hi_w_R
      have hα_frob_w : ((polyMapSubring (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀))
          (Mg.polyToF galElems[i_w]) hi_w_R).map iK).eval α = α ^ Fintype.card K := by
        rw [← hγ_map]
        obtain ⟨hmem_ev, hev_ψ⟩ := polyMapSubring_eval_eq ψ ((Mg.polyToF galElems[i_w]).map ι'.toRingHom) hγ_RL hmem_θ hψ_θ'
        obtain ⟨hmem_φθ, hψ_φθ⟩ := hφ_sd_ψ θ hθ_sd
        rw [hev_ψ, show (⟨_, hmem_ev⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
          ⟨φ_sd (ML.toF θ), hmem_φθ⟩ from Subtype.ext hi_w_eq, hψ_φθ]
      have hi_eq : i_w = i_st := hα_uniq_st i_w hi_w_R hα_frob_w.symm
      exact ⟨x₀, hpt_st, hholds_st.mpr (hi_eq ▸ hi_w_con)⟩
    · rintro ⟨x₀, hpt_st, hholds_st⟩
      obtain ⟨F3, _, M3, hB3, R3, φ3, hsp3, _⟩ := hpt_st
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e_old) hB3
      cases hinst; cases hM
      obtain ⟨R3', φ3', hsp3', hg_R3', hg_root3'⟩ :=
        towerSpec_alg_inv (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp3
      have h1 : (Fin.cons x₀ a : Fin (n + 1) → K) ∘ Fin.succ = a := by funext i; rfl
      rw [h1] at hsp3'
      have hpoly_eq : ∀ {R1 R2 : Subring F'} (φ1 : R1 →+* K) (φ2 : R2 →+* K)
          (hR : R1 = R2) (hφ : HEq φ1 φ2) (p : Polynomial F')
          (hp1 : ∀ j, p.coeff j ∈ R1) (hp2 : ∀ j, p.coeff j ∈ R2),
          polyMapSubring φ1 p hp1 = polyMapSubring φ2 p hp2 := by
        rintro R1 _ φ1 _ rfl rfl p hp1 hp2; exact polyMapSubring_proof_irrel φ1 p hp1 hp2
      obtain ⟨hR_eq, hφ_eq⟩ := TowerSpec.det hsp' hsp3'
      let y := if eng.charP = 0 then x₀ else x₀ ^ (eng.charP ^ e_old)
      have hy_root : (polyMapSubring φ' (M'.polyToF g) hg_R').eval y = 0 := by
        rw [hpoly_eq φ' φ3' hR_eq hφ_eq (M'.polyToF g) hg_R' hg_R3']
        simpa [y, frobPowK] using hg_root3'
      -- Since `iK y` is a root of `gKbar`, `∃ r ∈ rootsG, r_K(β) = iK y`!
      have hroot_iK : ((polyMapSubring φ' (M'.polyToF g) hg_R').map iK).eval (iK y) = 0 := by
        rw [Polynomial.eval_map_apply, hy_root, map_zero]
      rw [hg_splits_Kbar, Polynomial.eval_list_prod] at hroot_iK
      obtain ⟨fac, hfac_mem, hval0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hroot_iK)
      obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hfac_mem
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hval0
      have hr_sd := (hrootsG_mem r).mp hr |>.1
      -- Show `φ_sd (ML.toF r) = ML.toF r` (by `hroots_inj` since `(r_K(β))^|K| = (iK y)^|K| = iK y = r_K(β)`):
      have hφ_r : φ_sd (ML.toF r) = ML.toF r := by
        have hφr_root : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φ_sd (ML.toF r)) = 0 := by
          have hhom : ((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (φ_sd (ML.toF r)) =
              φ_sd (((M'.polyToF g).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval (ML.toF r)) := by
            rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_eq_eval_map]
            change Polynomial.aeval (φ_sd (ML.toF r)) (M'.polyToF g) = φ_sd (Polynomial.aeval (ML.toF r) (M'.polyToF g))
            exact Polynomial.aeval_algHom_apply φ_sd (ML.toF r) (M'.polyToF g)
          rw [hhom, (hrootsG_mem r).mp hr |>.2, map_zero]
        rw [hg_splits_L, Polynomial.eval_list_prod] at hφr_root
        obtain ⟨f2, hf2_m, hv2⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hφr_root)
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hf2_m
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv2
        rw [hv2]
        apply hroots_inj ((hrootsG_mem r').mp hr').1 hr_sd
        obtain ⟨hmem_φr, hψ_φr⟩ := hφ_sd_ψ r hr_sd
        obtain ⟨hmem_r', hψ_r'⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' r' ((hrootsG_mem r').mp hr').1)
        rw [← polyMapSubring_comp_map, ← hψ_r']
        have hsub : (⟨ML.toF r', hmem_r'⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
            ⟨φ_sd (ML.toF r), hmem_φr⟩ := Subtype.ext hv2.symm
        change ψ ⟨ML.toF r', hmem_r'⟩ = _
        rw [hsub, hψ_φr, ← hval0, ← map_pow, FiniteField.pow_card y]
      obtain ⟨ι, hι_root, _, _, hdvd_comp, _⟩ := h_covAtR_L r hr
      obtain ⟨hroot_x₀, hsp_alg, hnz_alg, hcov_alg, hgal_alg, hcov_R_alg, hcov_sep_alg, _, hP_bridge⟩ :=
        hbridge y x₀ hy_root rfl r hr ι hι_root hval0.symm
      refine ⟨r, hr, ι, hι_root, hφ_r, fun θ hθ => ?_⟩
      -- Since `coverPoly.map ι ∣ compPoly.map of`, `θ = ML.toF θ_p` for some `θ_p ∈ sd.roots`!
      obtain ⟨q_c, hq_c⟩ := hdvd_comp
      have hθ_comp : ((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval θ = 0 := by
        rw [hq_c, Polynomial.eval_mul, hθ, zero_mul]
      rw [hroots_splits', Polynomial.eval_list_prod] at hθ_comp
      obtain ⟨f3, hf3_m, hv3⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hθ_comp)
      obtain ⟨θ_p, hθ_p_sd, rfl⟩ := List.mem_map.mp hf3_m
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv3
      subst hv3
      -- Map `θ_p` to `α := θ_p_K(β)` and use `TowerStratum.holds_iff_at_root` to get `i_st` with `con[i_st] = true`!
      let α : Kbar := ((polyMapSubring φ' (M'.polyToF θ_p) (hroots_R' θ_p hθ_p_sd)).map iK).eval β
      obtain ⟨hcov_RL, hcov_map⟩ := hP_bridge coverPoly hwf.cover_valid hcov_def_B' hcov_R_alg
      obtain ⟨hmem_θ, hψ_θ⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' θ_p hθ_p_sd)
      have hψ_θ' : ψ ⟨ML.toF θ_p, hmem_θ⟩ = α := hψ_θ.trans (by rw [polyMapSubring_comp_map])
      have hα_root : ((polyMapSubring (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R' hroot_x₀))
          (Mg.polyToF coverPoly) hcov_R_alg).map iK).eval α = 0 := by
        rw [← hcov_map]
        obtain ⟨hmem_ev, hev_ψ⟩ := polyMapSubring_eval_eq ψ ((Mg.polyToF coverPoly).map ι.toRingHom) hcov_RL hmem_θ hψ_θ'
        rw [hev_ψ, show (⟨_, hmem_ev⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) = 0 from Subtype.ext hθ, map_zero]
      obtain ⟨i_st, hi_R_st, hα_frob_st, _, hholds_iff_st⟩ :=
        TowerStratum.holds_iff_at_root hwf hsp_alg hnz_alg hcov_alg hgal_alg hcov_R_alg hcov_sep_alg α hα_root
      refine ⟨⟨i_st.val, i_st.isLt⟩, ?_, hholds_iff_st.mp hholds_st⟩
      -- Show `((galElems[i_st]).map ι).eval (ML.toF θ_p) = φ_sd (ML.toF θ_p)` using `hroots_inj`!
      have hφ_ι : φ_sd.comp ι = ι := by
        apply (AdjoinRoot.powerBasis hg_mon.ne_zero).algHom_ext
        rw [AdjoinRoot.powerBasis_gen hg_mon.ne_zero, AlgHom.comp_apply, hι_root, hφ_r]
      have hφθ_root : ((Mg.polyToF coverPoly).map ι.toRingHom).eval (φ_sd (ML.toF θ_p)) = 0 := by
        have hhom := Polynomial.hom_eval₂ (Mg.polyToF coverPoly) ι.toRingHom φ_sd.toRingHom (ML.toF θ_p)
        rw [Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map,
            show φ_sd.toRingHom.comp ι.toRingHom = ι.toRingHom from congrArg AlgHom.toRingHom hφ_ι] at hhom
        change Polynomial.eval (φ_sd.toRingHom (ML.toF θ_p)) _ = 0
        rw [← hhom, hθ, map_zero]
      have hγ_root : ((Mg.polyToF coverPoly).map ι.toRingHom).eval
          (((Mg.polyToF (galElems[i_st.val]'(i_st.isLt))).map ι.toRingHom).eval (ML.toF θ_p)) = 0 := by
        rw [h_gal_trans r hr ι hι_root (ML.toF θ_p) hθ, Polynomial.eval_list_prod]
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨galElems[i_st.val]'(i_st.isLt), List.getElem_mem i_st.isLt, rfl⟩, ?_⟩)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      have hroot_in_sd : ∀ z : AdjoinRoot (M'.polyToF sd.minpoly),
          ((Mg.polyToF coverPoly).map ι.toRingHom).eval z = 0 → ∃ p ∈ sd.roots, ML.toF p = z := by
        intro z hz
        have hzc : ((M'.polyToF compPoly).map (AdjoinRoot.of (M'.polyToF sd.minpoly))).eval z = 0 := by
          rw [hq_c, Polynomial.eval_mul, hz, zero_mul]
        rw [hroots_splits', Polynomial.eval_list_prod] at hzc
        obtain ⟨f0, hf0_m, hv0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hzc)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf0_m
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv0
        exact ⟨p, hp, hv0.symm⟩
      obtain ⟨p1, hp1, hp1_eq⟩ := hroot_in_sd _ hγ_root
      obtain ⟨p2, hp2, hp2_eq⟩ := hroot_in_sd _ hφθ_root
      change Polynomial.eval (ML.toF θ_p) (Polynomial.map ι.toRingHom (Mg.polyToF (galElems[i_st.val]'(i_st.isLt)))) = φ_sd (ML.toF θ_p)
      rw [← hp1_eq, ← hp2_eq]
      apply hroots_inj hp1 hp2
      obtain ⟨hγ_RL, hγ_map⟩ := hP_bridge (galElems[i_st.val]'(i_st.isLt)) (hwf.gal_valid _ (List.getElem_mem i_st.isLt)).1
        (hgal_def_B' _ (List.getElem_mem i_st.isLt)) hi_R_st
      obtain ⟨hmem_ev, hev_ψ⟩ := polyMapSubring_eval_eq ψ ((Mg.polyToF (galElems[i_st.val]'(i_st.isLt))).map ι.toRingHom) hγ_RL hmem_θ hψ_θ'
      obtain ⟨hmem_p1, hψ_p1⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' p1 hp1)
      obtain ⟨hmem_p2, hψ_p2⟩ := adjoinRootSpecHom_mk (iK.comp φ') hm_mon hm_R' hβ_root' (hroots_R' p2 hp2)
      obtain ⟨hmem_φθ, hψ_φθ⟩ := hφ_sd_ψ θ_p hθ_p_sd
      have hp1_val : ((polyMapSubring φ' (M'.polyToF p1) (hroots_R' p1 hp1)).map iK).eval β = α ^ Fintype.card K := by
        rw [← polyMapSubring_comp_map, ← hψ_p1]
        change ψ ⟨ML.toF p1, hmem_p1⟩ = _
        rw [show (⟨ML.toF p1, hmem_p1⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
          ⟨_, hmem_ev⟩ from Subtype.ext hp1_eq, ← hev_ψ, hγ_map]
        exact hα_frob_st.symm
      have hp2_val : ((polyMapSubring φ' (M'.polyToF p2) (hroots_R' p2 hp2)).map iK).eval β = α ^ Fintype.card K := by
        rw [← polyMapSubring_comp_map, ← hψ_p2]
        change ψ ⟨ML.toF p2, hmem_p2⟩ = _
        rw [show (⟨ML.toF p2, hmem_p2⟩ : adjoinRootSpecSubring R' (M'.polyToF sd.minpoly)) =
          ⟨φ_sd (ML.toF θ_p), hmem_φθ⟩ from Subtype.ext hp2_eq, hψ_φθ]
      exact hp1_val.trans hp2_val.symm
  · -- Covering on `stMain` when all `b ∈ badExtra ++ badList0` are nonzero:
    intro x₀ _ hdef_alg R' φ' hsp' hbad_nz
    have hdef_of_denoms : ∀ (e : s'.Elem α₀), M'.valid e → elemHeightTower eng.elemHeight e ≤ bound →
        (∀ d ∈ elemDenoms eng.K₀ B' e, d ∈ badExtra ++ badList0) →
        ElemDefinedAt engM hK B' a e := by
      intro e he_v he_h hden_in
      rcases elemDefinedAt_or_exists_denom_zero hsp' e he_v he_h with hdef | ⟨d, hd, hd_def, hd_R, hd_0⟩
      · exact hdef
      · obtain ⟨_, hd_ne⟩ := hbad_nz d (hden_in d hd) hd_def
        exact absurd hd_0 hd_ne
    have hdef_B' : TowerDefinedAt engM hK B' a := hdef_alg.1
    have hg_def_B' : ∀ c ∈ g, ElemDefinedAt engM hK B' a c := hdef_alg.2
    have hdiscSD_def : ElemDefinedAt engM hK B' a discSD :=
      hdef_of_denoms discSD hdiscSD_v.1 hdiscSD_h fun d hd => by
        have hdv := elemDenoms_valid hB' discSD hdiscSD_v.1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hd))), by rw [hz]; rfl⟩)
    have hdiscComp_def : ElemDefinedAt engM hK B' a discComp :=
      hdef_of_denoms discComp hdiscComp_v.1 hdiscComp_h fun d hd => by
        have hdv := elemDenoms_valid hB' discComp hdiscComp_v.1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hd))), by rw [hz]; rfl⟩)
    have hdiscG_def : ElemDefinedAt engM hK B' a discG :=
      hdef_of_denoms discG hdiscG_v.1 hdiscG_h fun d hd => by
        have hdv := elemDenoms_valid hB' discG hdiscG_v.1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))))),
          by rw [hz]; rfl⟩)
    have hresNZ_def : ∀ r ∈ resNZ, ElemDefinedAt engM hK B' a r := fun r hr =>
      hdef_of_denoms r (hresNZ_v r hr).1 (le_trans ((foldl_max_le _ resNZ 1).2 r hr) hresNZ_h) fun d hd => by
        have hdv := elemDenoms_valid hB' r (hresNZ_v r hr).1 d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hd⟩))))),
          by rw [hz]; rfl⟩)
    have hm_def : ∀ c ∈ sd.minpoly, ElemDefinedAt engM hK B' a c := fun c hc => by
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound := by
        dsimp only [towerStratumHeight, stMain] at hstM_h
        exact le_trans ((foldl_max_le _ sd.minpoly 1).2 c hc)
          (le_trans (le_max_right _ _) (le_trans (foldl_max_le _ sd.galElems _).1 hstM_h))
      exact hdef_of_denoms c (hm_v c hc) hc_h fun d hd => by
        have hdv := elemDenoms_valid hB' c (hm_v c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))))))), by rw [hz]; rfl⟩)
    have hgal_def : ∀ g0 ∈ sd.galElems, ∀ c ∈ g0, ElemDefinedAt engM hK B' a c := fun g0 hg0 c hc => by
      have hc_h : elemHeightTower eng.elemHeight c ≤ bound := by
        dsimp only [towerStratumHeight, stMain] at hstM_h
        exact le_trans ((foldl_max_le _ g0 1).2 c hc) (le_trans ((foldl_max_le _ sd.galElems _).2 g0 hg0) hstM_h)
      exact hdef_of_denoms c ((hsd_gal_v g0 hg0).1 c hc) hc_h fun d hd => by
        have hdv := elemDenoms_valid hB' c ((hsd_gal_v g0 hg0).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g0, hg0, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)))))))),
          by rw [hz]; rfl⟩)
    have hroots_def' : ∀ r ∈ sd.roots, ∀ c ∈ r, ElemDefinedAt engM hK B' a c := fun r hr c hc =>
      hdef_of_denoms c ((hroots_v r hr).1 c hc)
        (le_trans ((foldl_max_le _ r 1).2 c hc) (le_trans ((foldl_max_le _ sd.roots 1).2 r hr) hroots_h)) fun d hd => by
          have hdv := elemDenoms_valid hB' c ((hroots_v r hr).1 c hc) d hd
          have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
          exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))))))),
            by rw [hz]; rfl⟩)
    have hcomp_def' : ∀ c ∈ compPoly, ElemDefinedAt engM hK B' a c := fun c hc =>
      hdef_of_denoms c (hcomp_v c hc) (le_trans ((foldl_max_le _ compPoly 1).2 c hc) hcomp_h) fun d hd => by
        have hdv := elemDenoms_valid hB' c (hcomp_v c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))))), by rw [hz]; rfl⟩)
    have hcov_def' : ∀ p ∈ coverPoly, ∀ c ∈ p, ElemDefinedAt engM hK B' a c := fun p hp c hc =>
      hdef_of_denoms c ((hwf.cover_valid p hp).1 c hc) (hcov_c_h p hp c hc) fun d hd => by
        have hdv := elemDenoms_valid hB' c ((hwf.cover_valid p hp).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))))), by rw [hz]; rfl⟩)
    have hgal_def' : ∀ γ ∈ galElems, ∀ p ∈ γ, ∀ c ∈ p, ElemDefinedAt engM hK B' a c := fun γ hγ p hp c hc =>
      hdef_of_denoms c (((hwf.gal_valid γ hγ).1 p hp).1 c hc) (hgal_c_h γ hγ p hp c hc) fun d hd => by
        have hdv := elemDenoms_valid hB' c (((hwf.gal_valid γ hγ).1 p hp).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨γ, hγ, List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩⟩)))),
          by rw [hz]; rfl⟩)
    have hnz_u_def : ∀ u ∈ nonzeros, ∀ c ∈ u, ElemDefinedAt engM hK B' a c := fun u hu c hc =>
      hdef_of_denoms c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_c_h u hu c hc) fun d hd => by
        have hdv := elemDenoms_valid hB' c ((hwf.nonzeros_valid u hu).1 c hc) d hd
        have hz : (B'.field eng.K₀).isZero d = false := Bool.eq_false_iff.mpr ((M'.isZero_iff hdv.1).not.mpr hdv.2)
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩))),
          by rw [hz]; rfl⟩)
    have hnz_pt : ∀ b ∈ badExtra ++ badList0,
        ElemDefinedAt engM hK B' a b ∧ ∃ hb : M'.toF b ∈ R', φ' ⟨M'.toF b, hb⟩ ≠ 0 := by
      intro b hb
      have hb_def : ElemDefinedAt engM hK B' a b := by
        rcases List.mem_append.mp hb with hbE | hb0
        · have hb1 := (List.mem_filter.mp hbE).1
          simp only [List.mem_cons, List.mem_append, List.mem_flatMap, sdDens, polyDenoms] at hb1
          rcases hb1 with ((rfl | (rfl | h1)) | h2) | (((((⟨c, hc, h3⟩ | ⟨g0, hg0, c, hc, h4⟩) | ⟨r, hr, c, hc, h5⟩) |
              ⟨c, hc, h6⟩) | ⟨p, hp, c, hc, h7⟩) | ⟨γ, hγ, p, hp, c, hc, h8⟩)
          · exact hdiscSD_def
          · exact hdiscComp_def
          · exact (elemDenoms_of_elemDefinedAt hsp' discSD hdiscSD_v.1 hdiscSD_def b h1).1
          · exact (elemDenoms_of_elemDefinedAt hsp' discComp hdiscComp_v.1 hdiscComp_def b h2).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hm_v c hc) (hm_def c hc) b h3).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hsd_gal_v g0 hg0).1 c hc) (hgal_def g0 hg0 c hc) b h4).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hroots_v r hr).1 c hc) (hroots_def' r hr c hc) b h5).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hcomp_v c hc) (hcomp_def' c hc) b h6).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hwf.cover_valid p hp).1 c hc) (hcov_def' p hp c hc) b h7).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (((hwf.gal_valid γ hγ).1 p hp).1 c hc) (hgal_def' γ hγ p hp c hc) b h8).1
        · have hb1 := (List.mem_filter.mp hb0).1
          simp only [List.mem_cons, List.mem_append, List.mem_flatMap, polyDenoms] at hb1
          rcases hb1 with (((((rfl | h1) | h2) | ⟨r, hr, h3⟩) | ⟨c, hc, h4⟩) | ⟨u, hu, c, hc, h5⟩) | h6
          · exact hdiscG_def
          · exact (elemDenoms_of_elemDefinedAt hsp' discG hdiscG_v.1 hdiscG_def b h1).1
          · exact hresNZ_def b h2
          · exact (elemDenoms_of_elemDefinedAt hsp' r (hresNZ_v r hr).1 (hresNZ_def r hr) b h3).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c (hg_v c hc) (hg_def_B' c hc) b h4).1
          · exact (elemDenoms_of_elemDefinedAt hsp' c ((hwf.nonzeros_valid u hu).1 c hc) (hnz_u_def u hu c hc) b h5).1
          · exact towerDenoms_defined_of_towerDefinedAt hsp' hdef_B' b h6
      exact ⟨hb_def, hbad_nz b hb hb_def⟩
    obtain ⟨hcov_pt, hgal_pt⟩ := hstMain_cov K bound hK hstM_h a hsp' hnz_pt
    have hm_R' := poly_mem_subring_of_defined hsp' hcov_pt
    have hm_sep' : (polyMapSubring φ' (M'.polyToF sd.minpoly) hm_R').Separable := by
      obtain ⟨_, _, hdisc_iff⟩ := polyResultant_deriv_sep_iff φ' hm_v hm_mon hm_irred.natDegree_pos hm_R'
      apply hdisc_iff.mp
      have hz : (B'.field eng.K₀).isZero discSD = false :=
        Bool.eq_false_iff.mpr ((M'.isZero_iff hdiscSD_v.1).not.mpr hdiscSD_v.2)
      exact (hnz_pt discSD (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_self ..,
        by rw [hz]; rfl⟩))).2.choose_spec
    exact ⟨F', inferInstance, M', hB', R', φ', hsp', hnz_pt, hcov_pt, hgal_pt, hm_R', hm_sep'⟩

end FODecide.FinFields
