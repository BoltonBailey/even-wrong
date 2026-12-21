/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsEngineModel
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Characteristic-0 Instantiation: `engineQ_model : TowerEngineModel engineQ ℚ ratFieldModel`

Instantiates `TowerEngineModel` for `engineQ` (over `ℚ`) using:
- `ratSubring` / `ratSubringHom` for specialization to finite fields of characteristic `p > bound`.
- `TowerWF.factor_spec` and `splittingFieldGen_spec` from `FinFieldsTowerProof.lean`.
- `exists_prime_frobenius_pow_eq` from `FinFieldsFrobeniusMain.lean` for `base_chebotarev`.
-/

@[expose] public section

namespace FODecide.FinFields

open NumberField

/-- Build the specialized polynomial in `Polynomial K` from a `Poly RatQ` whose coefficients lie
in `ratSubring bound`. -/
private noncomputable def buildPolySpecQ {K : Type} [Field K] (bound : ℕ)
    (φK : ratSubring bound →+* K) :
    ∀ (l : Poly RatQ), (∀ c ∈ l, ratFieldModel.toF c ∈ ratSubring bound) → Polynomial K
  | [], _ => 0
  | c :: cs, hl =>
      Polynomial.C (φK ⟨ratFieldModel.toF c, hl c (by simp)⟩) +
        Polynomial.X * buildPolySpecQ bound φK cs (fun x hx => hl x (by simp [hx]))

set_option maxHeartbeats 1200000 in
/-- `engineQ` satisfies `TowerEngineModel` over `ℚ` with `ratFieldModel`. -/
noncomputable def engineQ_model : TowerEngineModel engineQ ℚ ratFieldModel where
  validFinField K _ _ bound := ringChar K > bound ∧ Fintype.card K > bound
  baseSubring := ratSubring
  mem_baseSubring := by
    intro bound c hc hh p hp hdvd
    change c.den ≠ 0 at hc
    have hden_pos : 0 < c.den := Nat.pos_of_ne_zero hc
    have hq : (ratFieldModel.toF c).den ≤ c.den := by
      change (RatQ.toRat c).den ≤ c.den
      simp only [RatQ.toRat, hc, ↓reduceIte]
      have hdiv : ((c.num : ℚ) / (c.den : ℚ)).den ∣ c.den := by
        rw [← Int.cast_natCast c.den, ← Rat.divInt_eq_div]
        exact_mod_cast Rat.den_dvd c.num (c.den : ℤ)
      exact Nat.le_of_dvd hden_pos hdiv
    have hle : p ≤ (ratFieldModel.toF c).den :=
      Nat.le_of_dvd (Rat.den_pos _) hdvd
    have hcd : c.den ≤ engineQ.elemHeight c := le_max_right _ _
    omega
  specHom K _ _ bound hK := ratSubringHom K bound hK.1
  specHom_ne_zero := by
    intro K _ _ bound hK c hc hh hne
    change c.den ≠ 0 at hc
    change ((ratFieldModel.toF c).num : K) / ((ratFieldModel.toF c).den : K) ≠ 0
    have hchar_prime : (ringChar K).Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with h | h
      · exact h
      · have := hK.1; omega
    have hden_ne : ((ratFieldModel.toF c).den : K) ≠ 0 := by
      intro h0
      have hdvd : ringChar K ∣ (ratFieldModel.toF c).den := (ringChar.spec K _).mp h0
      have hden_pos : 0 < c.den := Nat.pos_of_ne_zero hc
      have hmem : ratFieldModel.toF c ∈ ratSubring bound := by
        intro p hp hd
        have hq : (ratFieldModel.toF c).den ≤ c.den := by
          change (RatQ.toRat c).den ≤ c.den
          simp only [RatQ.toRat, hc, ↓reduceIte]
          rw [← Int.cast_natCast c.den, ← Rat.divInt_eq_div]
          exact Nat.le_of_dvd hden_pos (by exact_mod_cast Rat.den_dvd c.num (c.den : ℤ))
        have := Nat.le_of_dvd (Rat.den_pos _) hd
        have hcd : c.den ≤ engineQ.elemHeight c := le_max_right _ _
        omega
      have := hmem (ringChar K) hchar_prime hdvd
      have := hK.1; omega
    have hnum_ne : ((ratFieldModel.toF c).num : K) ≠ 0 := by
      intro h0
      have hnum0 : (ratFieldModel.toF c).num ≠ 0 := Rat.num_ne_zero.mpr hne
      have habs_pos : 0 < (ratFieldModel.toF c).num.natAbs := Int.natAbs_pos.mpr hnum0
      have hden_pos : 0 < c.den := Nat.pos_of_ne_zero hc
      have habs_le : (ratFieldModel.toF c).num.natAbs ≤ c.num.natAbs := by
        change (RatQ.toRat c).num.natAbs ≤ c.num.natAbs
        simp only [RatQ.toRat, hc, ↓reduceIte]
        have h1 : ((c.num : ℚ) / (c.den : ℚ)) = Rat.divInt c.num (c.den : ℤ) := by
          rw [← Int.cast_natCast c.den, ← Rat.divInt_eq_div]
        rw [h1]
        have hnum_eq : (Rat.divInt c.num (c.den : ℤ)).num * (c.den : ℤ) =
            c.num * ((Rat.divInt c.num (c.den : ℤ)).den : ℤ) := by
          have hq : ((Rat.divInt c.num (c.den : ℤ)).num : ℚ) /
              ((Rat.divInt c.num (c.den : ℤ)).den : ℚ) = (c.num : ℚ) / (c.den : ℚ) := by
            rw [Rat.num_div_den, Rat.divInt_eq_div, Int.cast_natCast]
          have hden1 : ((Rat.divInt c.num (c.den : ℤ)).den : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
          have hden2 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
          rw [div_eq_div_iff hden1 hden2] at hq
          exact_mod_cast hq
        have habs_eq : (Rat.divInt c.num (c.den : ℤ)).num.natAbs * c.den =
            c.num.natAbs * (Rat.divInt c.num (c.den : ℤ)).den := by
          have := congr_arg Int.natAbs hnum_eq
          simpa [Int.natAbs_mul] using this
        have hden_le : (Rat.divInt c.num (c.den : ℤ)).den ≤ c.den :=
          Nat.le_of_dvd hden_pos (by exact_mod_cast Rat.den_dvd c.num (c.den : ℤ))
        have hmul : (Rat.divInt c.num (c.den : ℤ)).num.natAbs * c.den ≤ c.num.natAbs * c.den :=
          habs_eq ▸ Nat.mul_le_mul_left _ hden_le
        exact Nat.le_of_mul_le_mul_right hmul hden_pos
      have hdvd : ringChar K ∣ (ratFieldModel.toF c).num.natAbs := by
        have h0' : (((ratFieldModel.toF c).num.natAbs : ℕ) : K) = 0 := by
          rcases Int.natAbs_eq (ratFieldModel.toF c).num with h | h
          · have h' := congr_arg (Int.cast (R := K)) h
            rw [Int.cast_natCast] at h'
            rw [← h', h0]
          · have h' := congr_arg (Int.cast (R := K)) h
            rw [Int.cast_neg, Int.cast_natCast] at h'
            have : -(((ratFieldModel.toF c).num.natAbs : ℕ) : K) = 0 := by rw [← h', h0]
            exact neg_eq_zero.mp this
        exact (ringChar.spec K _).mp h0'
      have hle := Nat.le_of_dvd habs_pos hdvd
      have hcn : c.num.natAbs ≤ engineQ.elemHeight c := le_max_left _ _
      have := hK.1; omega
    exact div_ne_zero hnum_ne hden_ne
  validFinField_mono := fun hle hK => ⟨lt_of_le_of_lt hle hK.1, lt_of_le_of_lt hle hK.2⟩
  baseSubring_mono := fun hle _ hx p hp hdvd => le_trans (hx p hp hdvd) hle
  specHom_mono := fun _ _ _ _ _ _ _ _ _ => rfl
  card_gt_bound := fun hK => hK.2
  charP_spec := Or.inl ⟨rfl, inferInstance⟩
  specHom_frob := fun _ _ _ _ _ _ h => absurd rfl h
  factorTower_spec := by
    intro n s B F _ M hB f hf hf_nz hf_sep
    haveI : CharZero F := hB.charZero
    have hfac := hB.factor_spec isFactorizer_factorPolyQ f hf
    refine ⟨hfac.1, ?_⟩
    refine (hfac.2 hf_nz).trans ?_
    have hsq := CompFieldModel.polySqfreePart_spec (K := B.field ratField) M hf hf_nz
    have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
    have hmon_f : (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc_ne]
    have hcop_f : (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f).Separable := by
      change IsCoprime _ _
      rw [Polynomial.derivative_C_mul]
      obtain ⟨u, v, huv⟩ := hf_sep
      refine ⟨Polynomial.C (M.polyToF f).leadingCoeff * u,
        Polynomial.C (M.polyToF f).leadingCoeff * v, ?_⟩
      calc Polynomial.C _ * u * (Polynomial.C _ * M.polyToF f) +
            Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (M.polyToF f))
          = (Polynomial.C (M.polyToF f).leadingCoeff *
              Polynomial.C (M.polyToF f).leadingCoeff⁻¹) *
              (u * M.polyToF f + v * Polynomial.derivative (M.polyToF f)) := by ring
        _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
    exact eq_of_monic_of_separable_of_irred_dvd hsq.2.1 hmon_f hsq.2.2.2.2 hcop_f fun u hu => by
      rw [hsq.2.2.2.1 u hu]
      have hunit : IsUnit (Polynomial.C (M.polyToF f).leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
      exact hunit.dvd_mul_left.symm
  splitTower_spec := by
    intro n s B F _ M hB f hf hf_nz hf_sep
    haveI : CharZero F := hB.charZero
    have hfac := hB.factor_spec isFactorizer_factorPolyQ
    obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split, hroots_nd,
      hgal_v, hgal_split, hgal_nd, hgal_len, _⟩ :=
      M.splittingFieldGen_spec hfac hf hf_nz (sd := engineQ.splitTower B f) rfl
    haveI : Fact (Irreducible (M.polyToF (engineQ.splitTower B f).minpoly)) := ⟨hm_irred⟩
    have hsq_eq : M.polyToF (polySqfreePart (B.field engineQ.K₀) f) =
        Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f := by
      have hsq := M.polySqfreePart_spec hf hf_nz
      have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
      have hmon_f : (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc_ne]
      have hcop_f : (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f).Separable := by
        change IsCoprime _ _
        rw [Polynomial.derivative_C_mul]
        obtain ⟨u, v, huv⟩ := hf_sep
        refine ⟨Polynomial.C (M.polyToF f).leadingCoeff * u,
          Polynomial.C (M.polyToF f).leadingCoeff * v, ?_⟩
        calc Polynomial.C _ * u * (Polynomial.C _ * M.polyToF f) +
              Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (M.polyToF f))
            = (Polynomial.C (M.polyToF f).leadingCoeff *
                Polynomial.C (M.polyToF f).leadingCoeff⁻¹) *
                (u * M.polyToF f + v * Polynomial.derivative (M.polyToF f)) := by ring
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
      exact eq_of_monic_of_separable_of_irred_dvd hsq.2.1 hmon_f hsq.2.2.2.2 hcop_f fun u hu => by
        rw [hsq.2.2.2.1 u hu]
        have hunit : IsUnit (Polynomial.C (M.polyToF f).leadingCoeff⁻¹) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
        exact hunit.dvd_mul_left.symm
    have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
    have hι_lc_ne : AdjoinRoot.of (M.polyToF (engineQ.splitTower B f).minpoly)
        (M.polyToF f).leadingCoeff ≠ 0 := by
      intro h0
      exact hlc_ne ((AdjoinRoot.of _).injective (h0.trans (map_zero _).symm))
    have hsplit_f : (M.polyToF f).map (AdjoinRoot.of (M.polyToF (engineQ.splitTower B f).minpoly)) =
        Polynomial.C (AdjoinRoot.of (M.polyToF (engineQ.splitTower B f).minpoly) (M.polyToF f).leadingCoeff) *
          ((engineQ.splitTower B f).roots.map fun r =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF (engineQ.splitTower B f).minpoly))) -
              Polynomial.C ((M.extFieldModel (engineQ.splitTower B f).minpoly hm_v).toF r)).prod := by
      rw [hsq_eq, Polynomial.map_mul, Polynomial.map_C, map_inv₀] at hroots_split
      rw [← hroots_split, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hι_lc_ne, map_one, one_mul]
    exact ⟨hm_v, hm_irred, hm_mon, hroots_v, hsplit_f, hroots_nd,
      hgal_v, hgal_split, hgal_nd, hgal_len⟩
  geomSplit_spec := by
    intro n s B F _ M hB coverPoly hcov_v hcov_mon hcov_irred hcov_sep hcov_deg2
    haveI : CharZero F := hB.charZero
    have hfac := hB.factor_spec isFactorizer_factorPolyQ
    let K := B.field engineQ.K₀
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
      rw [hsf_eq]
      have hd : polyDeg RF coverPoly = (MF.polyToF coverPoly).natDegree :=
        (MF.polyToF_natDegree hcov_v).symm
      unfold polyDeg at hd
      have ht_ne : sf ≠ [] := by
        intro h0
        have h1 := MF.polyToF_trim hcov_v
        rw [show polyTrim RF coverPoly = sf from rfl, h0] at h1
        exact hcov_mon.ne_zero (h1.symm.trans (by simp [CompFieldModel.polyToF]))
      cases h : sf with
      | nil => exact absurd h ht_ne
      | cons a rest =>
          rw [show polyTrim RF coverPoly = sf from rfl, h] at hd
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            Nat.add_sub_cancel] at hd ⊢
          omega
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
    have hfuel_ok : (2 * df - 1) * maxDegX + maxDegX + 1 ≤ 2 * df * (maxDegX + 1) + 4 := by
      have h1 : (2 * df - 1) * maxDegX + maxDegX = 2 * df * maxDegX := by
        have h2 : 2 * df - 1 + 1 = 2 * df := by omega
        calc (2 * df - 1) * maxDegX + maxDegX = (2 * df - 1 + 1) * maxDegX := by ring
          _ = 2 * df * maxDegX := by rw [h2]
      rw [h1]; nlinarith
    set a₀Nat := rfFindGoodBasePtAux K Fbiv df (2 * df * (maxDegX + 1) + 4) 0
    set a₀ := K.ofNat a₀Nat
    have ha₀_v : M.valid a₀ := M.valid_ofNat a₀Nat
    set fa := rfEvalBase K Fbiv a₀
    obtain ⟨hfa_v, hfa_eq⟩ := rfEvalBase_spec M hFbiv_v ha₀_v
    obtain ⟨hfa_deg, hfa_nz, hfa_cop⟩ :=
      rfFindGoodBasePtAux_spec M hFbiv_v hdf2 hFbiv_deg hFbiv_sep hfuel_ok
    set sd := BaseTowerQ.split B fa
    obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split, hroots_nd,
      hgal_v, hgal_split, hgal_nd, hgal_len, _⟩ :=
      M.splittingFieldGen_spec hfac hfa_v hfa_nz (sd := sd) rfl
    set m := sd.minpoly
    have : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
    let L := extField K m
    let ML := M.extFieldModel m hm_v
    have hfa_sq_eq : M.polyToF (polySqfreePart K fa) =
        Polynomial.C (M.polyToF fa).leadingCoeff⁻¹ * M.polyToF fa := by
      have hsq := M.polySqfreePart_spec hfa_v hfa_nz
      have hlc_ne : (M.polyToF fa).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfa_nz
      have hmon_fa : (Polynomial.C (M.polyToF fa).leadingCoeff⁻¹ * M.polyToF fa).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc_ne]
      have hcop_fa : (Polynomial.C (M.polyToF fa).leadingCoeff⁻¹ * M.polyToF fa).Separable := by
        change IsCoprime _ _
        rw [Polynomial.derivative_C_mul]
        obtain ⟨u, v, huv⟩ := hfa_cop
        refine ⟨Polynomial.C (M.polyToF fa).leadingCoeff * u,
          Polynomial.C (M.polyToF fa).leadingCoeff * v, ?_⟩
        calc Polynomial.C _ * u * (Polynomial.C _ * M.polyToF fa) +
              Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (M.polyToF fa))
            = (Polynomial.C (M.polyToF fa).leadingCoeff *
                Polynomial.C (M.polyToF fa).leadingCoeff⁻¹) *
                (u * M.polyToF fa + v * Polynomial.derivative (M.polyToF fa)) := by ring
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
      exact eq_of_monic_of_separable_of_irred_dvd hsq.2.1 hmon_fa hsq.2.2.2.2 hcop_fa fun u hu => by
        rw [hsq.2.2.2.1 u hu]
        have hunit : IsUnit (Polynomial.C (M.polyToF fa).leadingCoeff⁻¹) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
        exact hunit.dvd_mul_left.symm
    set D := Fbiv.getLastD (polyOne K)
    have hD_mem : D ∈ Fbiv := by
      change Fbiv.getLastD (polyOne K) ∈ Fbiv
      rw [getLastD_eq_getLast hFbiv_ne]; exact List.getLast_mem hFbiv_ne
    have hD_v : M.PolyValid D := hFbiv_v D hD_mem
    have hD_eq_lc : M.polyToF D = (M.bivToF Fbiv).leadingCoeff := by
      have hbiv_get : ∀ (l : Poly (Poly (s.Elem RatQ))) (j : ℕ) (hj : j < l.length),
          (M.bivToF l).coeff j = M.polyToF l[j] := by
        intro l
        induction l with
        | nil => intro j hj; simp at hj
        | cons a rest ih =>
            intro j hj
            cases j with
            | zero => simp [CompFieldModel.bivToF_cons]
            | succ j => simp [CompFieldModel.bivToF_cons, ih j (by simpa using hj)]
      rw [Polynomial.leadingCoeff, hFbiv_deg]
      have hlt : df < Fbiv.length := by omega
      rw [hbiv_get Fbiv df hlt]
      have hgl : D = Fbiv[df]'hlt := by
        change Fbiv.getLastD (polyOne K) = Fbiv[df]'hlt
        rw [getLastD_eq_getLast hFbiv_ne, List.getLast_eq_getElem]
        congr 1; omega
      rw [hgl]
    have hD_a₀_ne : (M.polyToF D).eval (M.toF a₀) ≠ 0 := by
      intro h0
      have hdeg_lt : ((M.bivToF Fbiv).map (Polynomial.evalRingHom (M.toF a₀))).natDegree < df := by
        by_cases hmap0 : (M.bivToF Fbiv).map (Polynomial.evalRingHom (M.toF a₀)) = 0
        · rw [hmap0, Polynomial.natDegree_zero]; omega
        · refine lt_of_le_of_ne (Polynomial.natDegree_map_le.trans hFbiv_deg.le) ?_
          intro heq_d
          have hlc_ne : ((M.bivToF Fbiv).map (Polynomial.evalRingHom (M.toF a₀))).coeff df ≠ 0 := by
            rw [← heq_d]; exact Polynomial.leadingCoeff_ne_zero.mpr hmap0
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← hFbiv_deg,
            ← Polynomial.leadingCoeff, ← hD_eq_lc] at hlc_ne
          exact hlc_ne h0
      rw [← hfa_eq] at hdeg_lt
      change (M.polyToF fa).natDegree < df at hdeg_lt
      change (M.polyToF fa).natDegree = df at hfa_deg
      omega
    set FmonK : Poly (Poly (s.Elem RatQ)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K
        else polyMul K c (polyPow K D (df - 1 - j))
    obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_coeff⟩ :=
      buildFmonK_rf_spec M hFbiv_v (by omega) hFbiv_len rfl
    let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
    have hι_inj : Function.Injective ι := ι.injective
    set FmonL := FmonK.map fun cX => cX.map (polyC K)
    obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M hm_v hm_mon FmonK hFmonK_v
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
    have hDa₀_v : M.valid D_a₀ := hDa₀_spec.2
    have hDa₀_eq : M.toF D_a₀ = (M.polyToF D).eval (M.toF a₀) := hDa₀_spec.1
    have hDa₀_L_v : ML.valid (polyC K D_a₀) :=
      ⟨M.polyValid_C hDa₀_v,
        Or.inr (by rw [M.polyToF_C hDa₀_v, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
    have hDa₀_L_eq : ML.toF (polyC K D_a₀) = ι ((M.polyToF D).eval (M.toF a₀)) := by
      change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K D_a₀)) = AdjoinRoot.of _ _
      rw [M.polyToF_C hDa₀_v, hDa₀_eq, AdjoinRoot.mk_C]
    have hDa₀_L_ne : ML.toF (polyC K D_a₀) ≠ 0 := by
      rw [hDa₀_L_eq]; exact mt (fun h => hι_inj (by rwa [map_zero])) hD_a₀_ne
    set rootsW := sd.roots.map fun r => L.mul (polyC K D_a₀) r
    have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      exact ML.valid_mul hDa₀_L_v (hroots_v r0 hr0)
    have hrootsW_nodup : (rootsW.map ML.toF).Nodup := by
      have hmapW : rootsW.map ML.toF =
          (sd.roots.map ML.toF).map (fun x => ML.toF (polyC K D_a₀) * x) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun r hr => ML.toF_mul hDa₀_L_v (hroots_v r hr)
      rw [hmapW]
      exact hroots_nd.map (mul_right_injective₀ hDa₀_L_ne)
    have hfa_split : (M.polyToF fa).map ι =
        Polynomial.C (ι (M.polyToF fa).leadingCoeff) *
          (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
      have hlc_ne : (M.polyToF fa).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfa_nz
      have h1 : (M.polyToF (polySqfreePart K fa)).map ι =
          (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := hroots_split
      rw [hfa_sq_eq, Polynomial.map_mul, Polynomial.map_C, map_inv₀] at h1
      rw [← h1, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (mt (fun h => hι_inj (by rwa [map_zero])) hlc_ne), map_one, one_mul]
    have hfa_lc : (M.polyToF fa).leadingCoeff = (M.polyToF D).eval (M.toF a₀) := by
      rw [Polynomial.leadingCoeff, hfa_deg, hfa_eq, Polynomial.coeff_map,
        Polynomial.coe_evalRingHom, ← hFbiv_deg, ← Polynomial.leadingCoeff, ← hD_eq_lc]
    have hroots_len : sd.roots.length = df := by
      have h1 : ((M.polyToF fa).map ι).natDegree = df := by
        rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hfa_deg]
      rw [hfa_split, Polynomial.natDegree_C_mul (by rw [hfa_lc, ← hDa₀_L_eq]; exact hDa₀_L_ne)] at h1
      have hdeg_p : (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod.natDegree =
          sd.roots.length := by
        have hmeq : (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)) =
            (sd.roots.map ML.toF).map (fun x => Polynomial.X - Polynomial.C x) := by
          rw [List.map_map]; rfl
        rw [hmeq, natDegree_prod_X_sub_C, List.length_map]
      omega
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
      have hsc_rhs : scaleZEquiv hdL_ne (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod =
          Polynomial.C (dL ^ df) * (sd.roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
        have hprod : ∀ l : List (Poly (s.Elem RatQ)), (∀ r ∈ l, ML.valid r) →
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
        rw [hsc_lhs, hsc_rhs, hfa_split, hfa_lc, ← hDa₀_L_eq]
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
    have hgs_eq : engineQ.geomSplit B coverPoly = {
        basePt := polyC K a₀
        minpoly := sd.minpoly
        galElems := sd.galElems
        rootsW := rootsW
        geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
        witnesses := match (geomFactor L FmonL (polyC K a₀) rootsW).head? with
          | some G1 => ostrowskiWitnesses L G1 (polyC K a₀) rootsW
          | none => [] } := rfl
    dsimp only
    rw [hgs_eq]
    dsimp only
    have hrootsW_len : rootsW.length = df := by rw [List.length_map, hroots_len]
    exact ⟨hm_v, hm_irred, hm_mon, hm_irred.separable, hgal_v, hgal_split, hgal_nd, hgal_len,
      ha₀L_v, hrootsW_v, hrootsW_nodup, hrootsW_len,
      hD_eval_ne, hFmonL_eval, rfl, by cases (geomFactor L FmonL (polyC K a₀) rootsW).head? <;> rfl⟩
  base_chebotarev := by
    classical
    intro bound m hm_v hm_mon hm_irred hm_sep
    dsimp only
    intro galElems hgal_v hgal_split hgal_nd hgal_len g₀ hg₀
    haveI : Fact (Irreducible (ratFieldModel.polyToF m)) := ⟨hm_irred⟩
    let L := AdjoinRoot (ratFieldModel.polyToF m)
    let ML := ratFieldModel.extFieldModel m hm_v
    let ι : ℚ →+* L := AdjoinRoot.of (ratFieldModel.polyToF m)
    haveI : Module.Finite ℚ L := PowerBasis.finite (AdjoinRoot.powerBasis hm_irred.ne_zero)
    haveI : NumberField L := { to_charZero := charZero_of_injective_algebraMap ι.injective }
    -- `L / ℚ` is Normal (since `m` splits in `L` into `galElems`) and Separable (`CharZero ℚ`), hence `IsGalois ℚ L`!
    have hm_splits_L : ((ratFieldModel.polyToF m).map ι).Splits := by
      dsimp only [ι]
      erw [hgal_split]
      have hlist : ∀ l : List (Poly RatQ),
          (l.map fun g => (Polynomial.X : Polynomial L) - Polynomial.C (ML.toF g)).prod.Splits := by
        intro l; induction l with
        | nil => exact Polynomial.Splits.one
        | cons a as ih => rw [List.map_cons, List.prod_cons]; exact (Polynomial.Splits.X_sub_C _).mul ih
      exact hlist galElems
    haveI : Normal ℚ L := by
      refine Normal.of_isSplittingField (ratFieldModel.polyToF m) (hFEp := ⟨hm_splits_L, ?_⟩)
      rw [eq_top_iff]
      intro x _
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      refine Polynomial.induction_on' P (fun a b ha hb => ?_) (fun n c => ?_)
      · rw [map_add]; exact add_mem ha hb
      · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
        have hroot_mem : AdjoinRoot.root (ratFieldModel.polyToF m) ∈
            Algebra.adjoin ℚ ((ratFieldModel.polyToF m).rootSet L) := by
          refine Algebra.subset_adjoin ?_
          erw [Polynomial.mem_rootSet_of_ne hm_irred.ne_zero, Polynomial.aeval_def]
          exact AdjoinRoot.eval₂_root (ratFieldModel.polyToF m)
        exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem hroot_mem n)
    haveI : IsGalois ℚ L := ⟨⟩
    -- Build the `ℚ`-algebra automorphism `σ : L ≃ₐ[ℚ] L` sending `root m ↦ ML.toF g₀`:
    have hg₀_root : (ratFieldModel.polyToF m).eval₂ ι (ML.toF g₀) = 0 := by
      rw [← Polynomial.eval_map]
      dsimp only [ι]
      erw [hgal_split]
      obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hg₀
        (f := fun g => (Polynomial.X : Polynomial L) - Polynomial.C (ML.toF g)))
      erw [hw]
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    let σHom : L →ₐ[ℚ] L := adjoinRootEnd (ratFieldModel.polyToF m) (ML.toF g₀) hg₀_root
    let σ : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective σHom
      ⟨σHom.toRingHom.injective, LinearMap.surjective_of_injective (f := σHom.toLinearMap)
        σHom.toRingHom.injective⟩
    -- Choose a positive natural number `D` such that `D * root m` is integral over `ℤ`:
    have hD_ex : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : L) * AdjoinRoot.root (ratFieldModel.polyToF m)) := by
      obtain ⟨⟨d, hd_ne⟩, P, hP_monic, hP_eval⟩ :=
        IsIntegral.exists_multiple_integral_of_isLocalization
          (M := nonZeroDivisors ℤ) (R := ℤ) (Rₘ := ℚ) (S := L)
          (x := AdjoinRoot.root (ratFieldModel.polyToF m))
          (Algebra.IsIntegral.isIntegral (R := ℚ) (AdjoinRoot.root (ratFieldModel.polyToF m)))
      have hd_int : IsIntegral ℤ ((d : L) * AdjoinRoot.root (ratFieldModel.polyToF m)) :=
        ⟨P, hP_monic, by simpa [Algebra.smul_def] using hP_eval⟩
      have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd_ne)
      refine ⟨d.natAbs, hd_pos, ?_⟩
      rcases Int.natAbs_eq d with h | h
      · have h1 : ((d.natAbs : ℕ) : L) = (d : L) := by
          rw [← Int.cast_natCast, ← h]
        rw [h1]; exact hd_int
      · have h1 : ((d.natAbs : ℕ) : L) = -(d : L) := by
          rw [← Int.cast_natCast, ← neg_eq_iff_eq_neg.mpr h, Int.cast_neg]
        rw [h1, neg_mul]
        exact hd_int.neg
    obtain ⟨D, hD_pos, hD_int⟩ := hD_ex
    let x_int : 𝓞 L := ⟨(D : L) * AdjoinRoot.root (ratFieldModel.polyToF m), hD_int⟩
    -- Choose `N = max bound D`, and apply `exists_prime_frobenius_pow_eq L σ N`!
    obtain ⟨p, k, P, hp_prime, hp_gt, hk_pos, hP_max, hP_over, hfrob⟩ :=
      exists_prime_frobenius_pow_eq L σ (max bound D)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    haveI : NeZero k := ⟨by omega⟩
    haveI : P.IsMaximal := hP_max
    -- Take `K := GaloisField p k` (finite field of size `p^k > p > bound` and `ringChar K = p > bound`):
    let K := GaloisField p k
    letI : Fintype K := Fintype.ofFinite K
    have hK_card : Fintype.card K = p ^ k := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p k (by omega)
    have hK_char : ringChar K = p := ringChar.eq K p
    have hp_gt_bound : bound < p := lt_of_le_of_lt (le_max_left bound D) hp_gt
    have hpk_gt_bound : bound < p ^ k := by
      calc bound < p := hp_gt_bound
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos hk_pos
    have hK_valid : ringChar K > bound ∧ Fintype.card K > bound := by
      rw [hK_char, hK_card]; exact ⟨hp_gt_bound, hpk_gt_bound⟩
    -- Take `L_ext := AlgebraicClosure (𝓞 L ⧸ P)`, which has char `p`, and embed `K ↪ L_ext`!
    let L_res := 𝓞 L ⧸ P
    letI : Field L_res := Ideal.Quotient.field P
    have hres_char : CharP L_res p := by
      have hp0 : ((p : ℤ) : 𝓞 L) ∈ P := by
        have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
        have hcomap := hP_over.over
        rw [hcomap] at hmem
        exact hmem
      have hp0_res : (p : L_res) = 0 := by
        change Ideal.Quotient.mk P ((p : ℤ) : 𝓞 L) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp0
      have hchar0 := CharP.exists L_res
      obtain ⟨q, hq⟩ := hchar0
      haveI : CharP L_res q := hq
      have hqdvd : q ∣ p := (CharP.cast_eq_zero_iff L_res q p).mp hp0_res
      rcases CharP.char_is_prime_or_zero L_res q with hq_prime | rfl
      · have hqp : q = p := (hp_prime.eq_one_or_self_of_dvd q hqdvd).resolve_left hq_prime.ne_one
        rwa [← hqp]
      · simp at hqdvd; exact absurd hqdvd hp_prime.ne_zero
    let L_ext := AlgebraicClosure L_res
    haveI : CharP L_res p := hres_char
    haveI : CharP L_ext p := charP_of_injective_algebraMap (algebraMap L_res L_ext).injective p
    -- Embed `ZMod p →+* L_ext` and lift `K = GaloisField p k` into `L_ext`:
    letI : Algebra (ZMod p) L_ext := ZMod.algebra L_ext p
    haveI : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
    let embK : K →ₐ[ZMod p] L_ext := IsAlgClosed.lift (R := ZMod p) (S := K) (M := L_ext)
    letI : Algebra K L_ext := embK.toRingHom.toAlgebra
    -- Define `α_root := algebraMap L_res L_ext (mk P x_int) / (D : L_ext)`:
    let mkP : 𝓞 L →+* L_ext := (algebraMap L_res L_ext).comp (Ideal.Quotient.mk P)
    have hD_ne_ext : (D : L_ext) ≠ 0 := by
      intro h0
      have hdvd : p ∣ D := (CharP.cast_eq_zero_iff L_ext p D).mp h0
      have hle := Nat.le_of_dvd hD_pos hdvd
      have : D < p := lt_of_le_of_lt (le_max_right bound D) hp_gt
      omega
    let α_root : L_ext := mkP x_int / (D : L_ext)
    refine ⟨K, inferInstance, inferInstance, hK_valid, L_ext, inferInstance, inferInstance, α_root, ?_⟩
    rintro ⟨hm_sub, hg₀_sub⟩
    -- Build `hm_K` and `hg_K` by specializing `m` and `g₀` via `ratSubringHom K bound hK_valid.1`:
    let φK : ratSubring bound →+* K := ratSubringHom K bound hK_valid.1
    have hcoeff_mem : ∀ (l : Poly RatQ), (∀ c ∈ l, ratFieldModel.toF c ∈ ratSubring bound) →
        ∀ j, (ratFieldModel.polyToF l).coeff j ∈ ratSubring bound := by
      intro l hl j
      induction l generalizing j with
      | nil => simp [CompFieldModel.polyToF, zero_mem]
      | cons a as ih =>
          cases j with
          | zero =>
              simp only [CompFieldModel.polyToF_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
                Polynomial.coeff_X_mul_zero, add_zero]
              exact hl a (by simp)
          | succ j =>
              simp only [CompFieldModel.polyToF_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                Polynomial.coeff_X_mul, zero_add]
              exact ih (fun c hc => hl c (by simp [hc])) j
    have hbuild_coeff : ∀ (l : Poly RatQ) (hl : ∀ c ∈ l, ratFieldModel.toF c ∈ ratSubring bound)
        (j : ℕ) (hj : (ratFieldModel.polyToF l).coeff j ∈ ratSubring bound),
        (buildPolySpecQ bound φK l hl).coeff j = φK ⟨(ratFieldModel.polyToF l).coeff j, hj⟩ := by
      intro l
      induction l with
      | nil =>
          intro _ j _
          simp only [buildPolySpecQ, Polynomial.coeff_zero, CompFieldModel.polyToF]
          exact (map_zero φK).symm
      | cons a as ih =>
          intro hl j hj
          cases j with
          | zero =>
              simp only [buildPolySpecQ, Polynomial.coeff_add, Polynomial.coeff_C_zero,
                Polynomial.coeff_X_mul_zero, add_zero]
              congr 1; ext
              simp [CompFieldModel.polyToF_cons]
          | succ j =>
              simp only [buildPolySpecQ, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                Polynomial.coeff_X_mul, zero_add]
              have hj' : (ratFieldModel.polyToF as).coeff j ∈ ratSubring bound := by
                simpa [CompFieldModel.polyToF_cons] using hj
              rw [ih (fun x hx => hl x (by simp [hx])) j hj']
              congr 1; ext
              simp [CompFieldModel.polyToF_cons]
    -- Key compatibility: for any `q ∈ ratSubring bound`, `algebraMap K L_ext (φK q) = (q.num : L_ext) / (q.den : L_ext)`:
    have hφK_ext : ∀ q : ratSubring bound,
        algebraMap K L_ext (φK q) = (q.1.num : L_ext) / (q.1.den : L_ext) := by
      intro q
      change embK ((q.1.num : K) / (q.1.den : K)) = (q.1.num : L_ext) / (q.1.den : L_ext)
      rw [map_div₀, map_intCast, map_natCast]
    -- Helper: for any polynomial `l` with coeffs in `ratSubring bound`, multiplying `(buildPolySpecQ l).eval α_root`
    -- by a prime-bounded `B` equals `mkP` of the integer-cleared evaluation of `l` at `root m`!
    have heval_compat : ∀ (l : Poly RatQ) (hl : ∀ c ∈ l, ratFieldModel.toF c ∈ ratSubring bound),
        ∃ (B : ℕ), 0 < B ∧ (∀ q : ℕ, q.Prime → q ∣ B → q ≤ max bound D) ∧
          ∃ (y : 𝓞 L), (y : L) = (B : L) * (ratFieldModel.polyToF l).eval₂ ι (AdjoinRoot.root (ratFieldModel.polyToF m)) ∧
            mkP y = (B : L_ext) * ((buildPolySpecQ bound φK l hl).map (algebraMap K L_ext)).eval α_root := by
      intro l
      induction l with
      | nil =>
          intro _
          refine ⟨1, one_pos, fun q hq hd => absurd (Nat.dvd_one.mp hd) hq.ne_one, 0,
            by simp [CompFieldModel.polyToF], by simp [buildPolySpecQ]⟩
      | cons a as ih =>
          intro hl
          obtain ⟨B', hB'_pos, hB'_primes, y', hy'_val, hy'_mk⟩ :=
            ih (fun x hx => hl x (by simp [hx]))
          have ha_mem : ratFieldModel.toF a ∈ ratSubring bound := hl a (by simp)
          set da := (ratFieldModel.toF a).den
          have hda_pos : 0 < da := Rat.den_pos _
          have hda_ne_ext : (da : L_ext) ≠ 0 := by
            intro h0
            have hdvd : p ∣ da := (CharP.cast_eq_zero_iff L_ext p da).mp h0
            have := ha_mem p hp_prime hdvd
            omega
          -- `B := da * D * B'`, `y := (a.num * D * B') + da * x_int * y'` in `𝓞 L`:
          refine ⟨da * D * B', by positivity, ?_,
            ((ratFieldModel.toF a).num * (D : ℤ) * (B' : ℤ) : 𝓞 L) + (da : 𝓞 L) * x_int * y', ?_, ?_⟩
          · intro q hq hd
            rcases hq.dvd_mul.mp hd with h1 | h2
            · rcases hq.dvd_mul.mp h1 with h1a | h1b
              · exact (ha_mem q hq h1a).trans (le_max_left bound D)
              · exact (Nat.le_of_dvd hD_pos h1b).trans (le_max_right bound D)
            · exact hB'_primes q hq h2
          · have hcoe : ((((ratFieldModel.toF a).num * (D : ℤ) * (B' : ℤ) : 𝓞 L) +
                (da : 𝓞 L) * x_int * y' : 𝓞 L) : L) =
                ((ratFieldModel.toF a).num : L) * (D : L) * (B' : L) +
                  (da : L) * ((D : L) * AdjoinRoot.root (ratFieldModel.polyToF m)) * (y' : L) := by
              push_cast [x_int]; rfl
            rw [hcoe, hy'_val]
            simp only [CompFieldModel.polyToF_cons, Polynomial.eval₂_add, Polynomial.eval₂_C,
              Polynomial.eval₂_mul, Polynomial.eval₂_X]
            have ha_eq : ι (ratFieldModel.toF a) * (da : L) = ((ratFieldModel.toF a).num : L) := by
              have hq : ratFieldModel.toF a * (da : ℚ) = (ratFieldModel.toF a).num :=
                Rat.mul_den_eq_num _
              have h := congr_arg ι hq
              simpa [map_mul, map_natCast, map_intCast] using h
            push_cast
            linear_combination (D : L) * (B' : L) * ha_eq.symm
          · simp only [map_add, map_mul, map_intCast, map_natCast, hy'_mk, buildPolySpecQ,
              Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
              Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
              hφK_ext]
            have hα_mul : (D : L_ext) * α_root = mkP x_int := mul_div_cancel₀ _ hD_ne_ext
            have hda_mul : (da : L_ext) * (((ratFieldModel.toF a).num : L_ext) / (da : L_ext)) =
                ((ratFieldModel.toF a).num : L_ext) := mul_div_cancel₀ _ hda_ne_ext
            push_cast
            linear_combination -(D : L_ext) * (B' : L_ext) * hda_mul -
              (da : L_ext) * (B' : L_ext) *
                ((buildPolySpecQ bound φK as (fun x hx => hl x (by simp [hx]))).map (algebraMap K L_ext)).eval α_root * hα_mul
    -- Apply `heval_compat` to `m` and `g₀`!
    refine ⟨buildPolySpecQ bound φK m hm_sub, buildPolySpecQ bound φK g₀ hg₀_sub,
      hbuild_coeff m hm_sub, hbuild_coeff g₀ hg₀_sub, ?_, ?_⟩
    · -- `(hm_K.map ...).eval α_root = 0`:
      obtain ⟨Bm, hBm_pos, hBm_primes, ym, hym_val, hym_mk⟩ := heval_compat m hm_sub
      have hym0 : ym = 0 := by
        apply RingOfIntegers.ext
        rw [hym_val, AdjoinRoot.eval₂_root, mul_zero]; rfl
      rw [hym0, map_zero] at hym_mk
      have hBm_ne : (Bm : L_ext) ≠ 0 := by
        intro h0
        have hdvd : p ∣ Bm := (CharP.cast_eq_zero_iff L_ext p Bm).mp h0
        have := hBm_primes p hp_prime hdvd
        omega
      exact (mul_eq_zero.mp hym_mk.symm).resolve_left hBm_ne
    · -- `α_root ^ Fintype.card K = (hg_K.map ...).eval α_root`:
      obtain ⟨Bg, hBg_pos, hBg_primes, yg, hyg_val, hyg_mk⟩ := heval_compat g₀ hg₀_sub
      have hBg_ne : (Bg : L_ext) ≠ 0 := by
        intro h0
        have hdvd : p ∣ Bg := (CharP.cast_eq_zero_iff L_ext p Bg).mp h0
        have := hBg_primes p hp_prime hdvd
        omega
      -- In `𝓞 L`, `(Bg : 𝓞 L) * (σ • x_int) = (D : 𝓞 L) * yg`!
      have hσ_eq : (Bg : 𝓞 L) * (σ • x_int) = (D : 𝓞 L) * yg := by
        apply RingOfIntegers.ext
        have h1 : (((Bg : 𝓞 L) * (σ • x_int) : 𝓞 L) : L) = (Bg : L) * σ (x_int : L) := by
          push_cast; rfl
        have h2 : (((D : 𝓞 L) * yg : 𝓞 L) : L) = (D : L) * (yg : L) := by
          push_cast; rfl
        rw [h1, h2, hyg_val]
        have hx_val : (x_int : L) = (D : L) * AdjoinRoot.root (ratFieldModel.polyToF m) := rfl
        rw [hx_val, map_mul, map_natCast]
        have hσ_root : σ (AdjoinRoot.root (ratFieldModel.polyToF m)) = ML.toF g₀ :=
          adjoinRootEnd_root (ratFieldModel.polyToF m) (ML.toF g₀) hg₀_root
        have hg₀_val : (ratFieldModel.polyToF g₀).eval₂ ι (AdjoinRoot.root (ratFieldModel.polyToF m)) =
            ML.toF g₀ := by
          change Polynomial.aeval (AdjoinRoot.root (ratFieldModel.polyToF m)) (ratFieldModel.polyToF g₀) =
            AdjoinRoot.mk (ratFieldModel.polyToF m) (ratFieldModel.polyToF g₀)
          exact AdjoinRoot.aeval_eq (ratFieldModel.polyToF g₀)
        rw [hσ_root, hg₀_val]; ring
      -- Apply `mkP` to `hσ_eq` and use `hfrob x_int`:
      have hmk_σ : mkP (σ • x_int) = (mkP x_int) ^ (p ^ k) := by
        dsimp only [mkP, RingHom.comp_apply]
        rw [← map_pow]
        convert congr_arg (algebraMap L_res L_ext) (hfrob x_int) using 2
        congr 1
        apply RingOfIntegers.ext
        exact (algebraMap_galRestrict_apply ℤ σ x_int).symm
      have hmk_eq := congr_arg mkP hσ_eq
      simp only [map_mul, map_natCast, hmk_σ, hyg_mk] at hmk_eq
      -- `(D : L_ext) ^ (p^k) = (D : L_ext)` since `D ∈ ℕ` and `CharP L_ext p`!
      have hD_pow : ∀ r : ℕ, (D : L_ext) ^ (p ^ r) = (D : L_ext) := by
        have h1 : ∀ n : ℕ, (n : L_ext) ^ p = (n : L_ext) := by
          intro n; induction n with
          | zero => simp [zero_pow hp_prime.ne_zero]
          | succ n ihn => rw [Nat.cast_succ, add_pow_char, one_pow, ihn]
        intro r; induction r with
        | zero => simp
        | succ r' ihr => rw [pow_succ, pow_mul, ihr, h1]
      rw [hK_card]
      have h1 : (Bg : L_ext) * (D : L_ext) * α_root ^ (p ^ k) =
          (Bg : L_ext) * (D : L_ext) * ((buildPolySpecQ bound φK g₀ hg₀_sub).map (algebraMap K L_ext)).eval α_root := by
        calc (Bg : L_ext) * (D : L_ext) * α_root ^ (p ^ k)
            = (Bg : L_ext) * ((D : L_ext) ^ (p ^ k) * (mkP x_int / (D : L_ext)) ^ (p ^ k)) := by
              rw [hD_pow k]; ring
          _ = (Bg : L_ext) * (mkP x_int) ^ (p ^ k) := by
              rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hD_ne_ext)]
          _ = (D : L_ext) * ((Bg : L_ext) * ((buildPolySpecQ bound φK g₀ hg₀_sub).map (algebraMap K L_ext)).eval α_root) :=
              hmk_eq
          _ = (Bg : L_ext) * (D : L_ext) * ((buildPolySpecQ bound φK g₀ hg₀_sub).map (algebraMap K L_ext)).eval α_root := by
              ring
      exact mul_left_cancel₀ (mul_ne_zero hBg_ne hD_ne_ext) h1

end FODecide.FinFields
