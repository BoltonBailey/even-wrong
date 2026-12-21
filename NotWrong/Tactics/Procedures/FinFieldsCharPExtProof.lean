/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsCharP
public import NotWrong.Tactics.Procedures.FinFieldsFuncFieldAuxProof

/-!
# Characteristic-`p` List-Based Extension Factorizer & Splitting Field Proofs

Verifies the list-based (arbitrary-characteristic, infinite-field) Trager factorizer and splitting
field algorithms from `FinFieldsCharP.lean`:
1. `polySepPartCharP_spec`: agrees with `polyMonic` and `polySqfreePart` on separable polynomials.
2. `shiftByAlphaElem_spec` and `tragerNormWithPts_spec`.
3. `findGoodShiftList_spec` (Pigeonhole over any `Nodup` list of `> (deg m)^2 * (deg f)^2` shifts).
4. `factorPolyExtList_spec`: Trager factorization over `K[α]/(m)` in arbitrary characteristic.
5. `adjoinRootPrimList_spec` and `splittingFieldList_spec`: primitive-element splitting field &
   Galois automorphisms over any infinite field with an injective sequence of shifts.
-/

@[expose] public section

namespace FODecide.FinFields

open CompFieldModel

/-! ## Section 1: `IsSepFactorizer` and `polySepPartCharP_spec` -/

private lemma irred_natDegree_pos {F : Type*} [Field F] {m : Polynomial F}
    (hm : Irreducible m) : 0 < m.natDegree := by
  by_contra h0
  have hd0 : m.natDegree = 0 := by omega
  exact hm.not_isUnit (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact (isUnit_iff_ne_zero.mpr fun hc => hm.ne_zero
      (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero])).map Polynomial.C)

private lemma extValid_polyC {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] {a : α} (ha : M.valid a) :
    (M.extFieldModel m hm_v).valid (polyC K a) := by
  refine ⟨M.polyValid_C ha, Or.inr ?_⟩
  rw [M.polyToF_C ha, Polynomial.natDegree_C]
  exact irred_natDegree_pos hm_fact.out

private lemma extValid_polyMod {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] {p : Poly α} (hp : M.PolyValid p) :
    (M.extFieldModel m hm_v).valid (polyMod K p m) := by
  have h := M.polyMod_spec hp hm_v hm_fact.out.ne_zero
  exact ⟨h.1, h.2.2⟩

private lemma extPolyToF_map_polyC {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] {p : Poly α} (hp : M.PolyValid p) :
    (M.extFieldModel m hm_v).polyToF (p.map (polyC K)) =
      (M.polyToF p).map (AdjoinRoot.of (M.polyToF m)) := by
  induction p with
  | nil => simp [CompFieldModel.polyToF]
  | cons a as ih =>
      simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
        Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
      rw [ih (fun x hx => hp x (List.mem_cons_of_mem a hx))]
      congr 2
      change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K a)) = _
      rw [M.polyToF_C (hp a List.mem_cons_self), AdjoinRoot.mk_C]

private lemma extValid_polyX {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hdeg : 1 < (M.polyToF m).natDegree) :
    (M.extFieldModel m hm_v).valid (polyX K) := by
  refine ⟨M.polyValid_X, Or.inr ?_⟩
  rw [M.polyToF_X, Polynomial.natDegree_X]
  exact hdeg

private lemma adjoinRoot_mk_polyMod {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {a m : Poly α} (ha : M.PolyValid a) (hm : M.PolyValid m)
    (hm_nz : M.polyToF m ≠ 0) :
    AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyMod K a m)) =
      AdjoinRoot.mk (M.polyToF m) (M.polyToF a) := by
  obtain ⟨_, ⟨q, hdiv⟩, _⟩ := M.polyMod_spec ha hm hm_nz
  have h1 := congr_arg (AdjoinRoot.mk (M.polyToF m)) hdiv
  rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add] at h1
  exact h1.symm

private lemma isCoprime_of_separable_mul {F : Type*} [Field F] {a b : Polynomial F}
    (h : (a * b).Separable) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := h
  rw [Polynomial.derivative_mul] at huv
  exact ⟨u * b + v * Polynomial.derivative b, v * Polynomial.derivative a, by linear_combination huv⟩

private lemma polyToF_coeff_val {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {p : Poly α} (k : ℕ) :
    M.toF (polyCoeff K p k) = (M.polyToF p).coeff k := by
  rw [M.polyToF_coeff p k]
  unfold polyCoeff
  cases h : p.drop k with
  | nil =>
      have hle : p.length ≤ k := List.drop_eq_nil_iff.mp h
      rw [List.getElem?_eq_none hle]; exact M.toF_zero
  | cons a rest =>
      have hlt : k < p.length := by
        by_contra hge
        have : p.drop k = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
        rw [this] at h; simp at h
      have ha : p[k] = a := by
        have h1 : (p.drop k)[0]'(by rw [h]; exact Nat.zero_lt_succ _) = p[k + 0] :=
          List.getElem_drop
        simp only [h, add_zero, List.getElem_cons_zero] at h1
        exact h1.symm
      rw [List.getElem?_eq_getElem hlt, ha]

private lemma polyValid_polyCoeff {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) (k : ℕ) :
    M.valid (polyCoeff K p k) := by
  unfold polyCoeff
  cases h : p.drop k with
  | nil => exact M.valid_zero
  | cons a rest =>
      have hmem : a ∈ p.drop k := by rw [h]; exact List.mem_cons_self
      exact hp a (List.mem_of_mem_drop hmem)

/-- A separable factorizer for `M : CompFieldModel K F`: always returns valid monic irreducible
factors, and for any nonzero separable polynomial `f` their product equals `polySqfreePart K f`. -/
def IsSepFactorizer {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (factorK : Poly α → List (Poly α)) : Prop :=
  ∀ f : Poly α, M.PolyValid f → M.polyToF f ≠ 0 → (M.polyToF f).Separable →
    (∀ g ∈ factorK f, M.PolyValid g ∧ (M.polyToF g).Monic ∧ Irreducible (M.polyToF g)) ∧
    ((factorK f).map M.polyToF).prod = M.polyToF (polySqfreePart K f)

lemma polySqfreePart_eq_monic_of_separable {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {f : Poly α} (hf : M.PolyValid f)
    (hf_nz : M.polyToF f ≠ 0) (hf_sep : (M.polyToF f).Separable) :
    M.PolyValid (polySqfreePart K f) ∧
    M.polyToF (polySqfreePart K f) = Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f := by
  have htv : M.PolyValid (polyTrim K f) := M.polyValid_trim hf
  have hteq : M.polyToF (polyTrim K f) = M.polyToF f := M.polyToF_trim hf
  have hne_empty : (polyTrim K f).isEmpty = false := by
    by_contra h
    have hempty : (polyTrim K f).isEmpty = true := by cases hc : (polyTrim K f).isEmpty <;> simp_all
    have hnil : polyTrim K f = [] := List.isEmpty_iff.mp hempty
    exact hf_nz (by rw [← hteq, hnil]; rfl)
  have hdv : M.PolyValid (polyDeriv K (polyTrim K f)) := M.polyValid_deriv htv
  have hdeq : M.polyToF (polyDeriv K (polyTrim K f)) = Polynomial.derivative (M.polyToF f) := by
    rw [M.polyToF_deriv htv, hteq]
  obtain ⟨hg_v, hgdvd1, hgdvd2, _, hg_mon⟩ := M.polyGcd_spec htv hdv
  rw [hteq] at hgdvd1
  rw [hdeq] at hgdvd2
  have hg_dvd_one : M.polyToF (polyGcd K (polyTrim K f) (polyDeriv K (polyTrim K f))) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hf_sep
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hgdvd1 u) (dvd_mul_of_dvd_right hgdvd2 v)
  have hg1 : M.polyToF (polyGcd K (polyTrim K f) (polyDeriv K (polyTrim K f))) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (hg_mon (Or.inl (by rw [hteq]; exact hf_nz)))
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hg_dvd_one))
  unfold polySqfreePart
  dsimp only
  simp only [hne_empty, Bool.false_eq_true, ↓reduceIte]
  have hq_spec := M.polyDiv_exact htv hg_v (by rw [hg1]; exact one_ne_zero)
    (by rw [hg1]; exact one_dvd _)
  have hq_eq : M.polyToF (polyDiv K (polyTrim K f)
      (polyGcd K (polyTrim K f) (polyDeriv K (polyTrim K f)))) = M.polyToF f := by
    have hmul := hq_spec.2
    rw [hg1, one_mul, hteq] at hmul
    exact hmul.symm
  refine ⟨M.polyValid_monic hq_spec.1, ?_⟩
  rw [(M.polyToF_monic hq_spec.1 (by rw [hq_eq]; exact hf_nz)).1, hq_eq]

lemma polySepPartCharP_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {f : Poly α} (hf : M.PolyValid f)
    (hf_nz : M.polyToF f ≠ 0) (hf_sep : (M.polyToF f).Separable) :
    M.PolyValid (polySepPartCharP K f) ∧
    M.polyToF (polySepPartCharP K f) = Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f ∧
    M.polyToF (polySepPartCharP K f) = M.polyToF (polySqfreePart K f) ∧
    (M.polyToF (polySepPartCharP K f)).Monic ∧
    (M.polyToF (polySepPartCharP K f)).Separable := by
  have hsq := polySqfreePart_eq_monic_of_separable M hf hf_nz hf_sep
  have hfm_v : M.PolyValid (polyMonic K f) := M.polyValid_monic hf
  have hfm_eq : M.polyToF (polyMonic K f) =
      Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f := (M.polyToF_monic hf hf_nz).1
  have hfm_mon : (M.polyToF (polyMonic K f)).Monic := (M.polyToF_monic hf hf_nz).2
  have hfm_sep : (M.polyToF (polyMonic K f)).Separable := by
    rw [hfm_eq]
    have hlc_ne : (M.polyToF f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
    obtain ⟨u, v, huv⟩ := hf_sep
    refine ⟨Polynomial.C (M.polyToF f).leadingCoeff * u,
      Polynomial.C (M.polyToF f).leadingCoeff * v, ?_⟩
    rw [Polynomial.derivative_C_mul]
    calc Polynomial.C _ * u * (Polynomial.C _ * M.polyToF f) +
          Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (M.polyToF f))
        = (Polynomial.C (M.polyToF f).leadingCoeff *
            Polynomial.C (M.polyToF f).leadingCoeff⁻¹) *
            (u * M.polyToF f + v * Polynomial.derivative (M.polyToF f)) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
  unfold polySepPartCharP
  dsimp only
  split_ifs with hdz
  · exact ⟨hfm_v, hfm_eq, hfm_eq.trans hsq.2.symm, hfm_mon, hfm_sep⟩
  · have hdf_v : M.PolyValid (polyDeriv K (polyMonic K f)) := M.polyValid_deriv hfm_v
    have hdf_eq : M.polyToF (polyDeriv K (polyMonic K f)) =
        Polynomial.derivative (M.polyToF (polyMonic K f)) := M.polyToF_deriv hfm_v
    obtain ⟨hg_v, hgdvd1, hgdvd2, _, hg_mon⟩ := M.polyGcd_spec hfm_v hdf_v
    rw [hdf_eq] at hgdvd2
    have hg_dvd_one : M.polyToF (polyGcd K (polyMonic K f) (polyDeriv K (polyMonic K f))) ∣ 1 := by
      obtain ⟨u, v, huv⟩ := hfm_sep
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hgdvd1 u) (dvd_mul_of_dvd_right hgdvd2 v)
    have hg1 : M.polyToF (polyGcd K (polyMonic K f) (polyDeriv K (polyMonic K f))) = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (hg_mon (Or.inl hfm_mon.ne_zero))
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hg_dvd_one))
    have hq_spec := M.polyDiv_exact hfm_v hg_v (by rw [hg1]; exact one_ne_zero)
      (by rw [hg1]; exact one_dvd _)
    have hq_eq : M.polyToF (polyDiv K (polyMonic K f)
        (polyGcd K (polyMonic K f) (polyDeriv K (polyMonic K f)))) =
        M.polyToF (polyMonic K f) := by
      have hmul := hq_spec.2
      rw [hg1, one_mul] at hmul
      exact hmul.symm
    have hres_eq : M.polyToF (polyMonic K (polyDiv K (polyMonic K f)
        (polyGcd K (polyMonic K f) (polyDeriv K (polyMonic K f))))) =
        M.polyToF (polyMonic K f) := by
      rw [(M.polyToF_monic hq_spec.1 (by rw [hq_eq]; exact hfm_mon.ne_zero)).1, hq_eq,
        hfm_mon.leadingCoeff, inv_one, map_one, one_mul]
    refine ⟨M.polyValid_monic hq_spec.1, hres_eq.trans hfm_eq,
      (hres_eq.trans hfm_eq).trans hsq.2.symm, hres_eq ▸ hfm_mon, hres_eq ▸ hfm_sep⟩

/-! ## Section 2: `shiftByAlphaElem_spec` and `tragerNormWithPts_spec` -/

lemma shiftByAlphaElem_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {s : α} (hs : M.valid s) {f : Poly (Poly α)}
    (hf : (M.extFieldModel m hm_v).PolyValid f) :
    let ME := M.extFieldModel m hm_v
    ME.PolyValid (shiftByAlphaElem K m s f) ∧
    ME.polyToF (shiftByAlphaElem K m s f) =
      (ME.polyToF f).comp (Polynomial.X -
        Polynomial.C (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m))) := by
  let ME := M.extFieldModel m hm_v
  unfold shiftByAlphaElem
  dsimp only
  have hlin_v : M.PolyValid [K.zero, K.neg s] := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact M.valid_zero
    · exact M.valid_neg hs
  have hns_v : ME.valid (polyMod K [K.zero, K.neg s] m) :=
    extValid_polyMod M hm_v hlin_v
  have hns_toF : ME.toF (polyMod K [K.zero, K.neg s] m) =
      -(AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m)) := by
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyMod K [K.zero, K.neg s] m)) = _
    rw [adjoinRoot_mk_polyMod M hlin_v hm_v hm_mon.ne_zero]
    simp [CompFieldModel.polyToF, M.toF_zero, M.toF_neg hs, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have harg_v : ME.PolyValid [polyMod K [K.zero, K.neg s] m, (extField K m).one] := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hns_v
    · exact ME.valid_one
  have harg_toF : ME.polyToF [polyMod K [K.zero, K.neg s] m, (extField K m).one] =
      Polynomial.X - Polynomial.C (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m)) := by
    simp only [CompFieldModel.polyToF_cons, CompFieldModel.polyToF, List.foldr_nil,
      hns_toF, ME.toF_one, map_one, mul_zero, add_zero, mul_one, map_neg]
    ring
  refine ⟨ME.polyValid_comp hf harg_v, ?_⟩
  rw [ME.polyToF_comp hf harg_v, harg_toF]

lemma algPolyNorm_natDegree {F Ω : Type*} [Field F] [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {m : Polynomial F} [Fact (Irreducible m)] (hm_mon : m.Monic)
    {f : Polynomial (AdjoinRoot m)} (hf_mon : f.Monic) :
    (algPolyNorm ι m f).Monic ∧
    (algPolyNorm ι m f).natDegree = m.natDegree * f.natDegree := by
  have hm_splits : (m.map ι).Splits := IsAlgClosed.splits _
  have hcard : (m.map ι).roots.card = m.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hm_splits, hm_mon.natDegree_map]
  have hterm : ∀ r : {x // x ∈ (m.map ι).roots},
      (f.map (liftRoot ι m r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).Monic ∧
      (f.map (liftRoot ι m r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).natDegree =
        f.natDegree := by
    intro r
    exact ⟨hf_mon.map _, hf_mon.natDegree_map _⟩
  unfold algPolyNorm
  constructor
  · exact Polynomial.monic_multiset_prod_of_monic _ _ fun r _ => (hterm r).1
  · rw [Polynomial.natDegree_multiset_prod_of_monic _ (fun p hp => by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp; exact (hterm r).1)]
    have hmap : ((m.map ι).roots.attach.map fun r =>
        (f.map (liftRoot ι m r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).natDegree) =
        (m.map ι).roots.attach.map (fun _ => f.natDegree) := by
      congr 1; ext r; exact (hterm r).2
    rw [Multiset.map_map]
    change ((m.map ι).roots.attach.map fun r =>
      (f.map (liftRoot ι m r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).natDegree).sum = _
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Multiset.card_attach, hcard]

lemma tragerNormWithPts_spec.{u_F} {α : Type} {K : CompField α} {F : Type u_F} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_mon : ((M.extFieldModel m hm_v).polyToF f).Monic)
    {evalPts : List α} (hpts_v : ∀ x ∈ evalPts, M.valid x)
    (hpts_nd : (evalPts.map M.toF).Nodup)
    (hpts_len : (M.polyToF m).natDegree * ((M.extFieldModel m hm_v).polyToF f).natDegree + 1 ≤
      evalPts.length) :
    M.PolyValid (tragerNormWithPts K m evalPts f) ∧
    (M.polyToF (tragerNormWithPts K m evalPts f)).Monic ∧
    ∀ {Ω : Type u_F} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω),
      (M.polyToF (tragerNormWithPts K m evalPts f)).map ι =
        algPolyNorm ι (M.polyToF m) ((M.extFieldModel m hm_v).polyToF f) := by
  let ME := M.extFieldModel m hm_v
  unfold tragerNormWithPts
  dsimp only
  set degN := polyDeg K m * polyDeg (extField K m) f
  have hdegN_eq : degN = (M.polyToF m).natDegree * (ME.polyToF f).natDegree := by
    dsimp only [degN]
    rw [← M.polyToF_natDegree hm_v, ← ME.polyToF_natDegree hf_v]
  set xs := evalPts.take (degN + 1)
  have hxs_len : xs.length = degN + 1 := by
    rw [List.length_take]; change min (degN + 1) evalPts.length = degN + 1
    rw [hdegN_eq]; exact Nat.min_eq_left hpts_len
  have hxs_v : ∀ x ∈ xs, M.valid x := fun x hx => hpts_v x (List.mem_of_mem_take hx)
  have hxs_nd : (xs.map M.toF).Nodup := by
    have hsub : List.Sublist xs evalPts := List.take_sublist _ _
    exact hpts_nd.sublist (hsub.map M.toF)
  set pts : List (α × α) := xs.map fun y =>
    (y, polyResultant K m (polyEval (extField K m) f (polyC K y)))
  have hpts_valid : ∀ p ∈ pts, M.valid p.1 ∧ M.valid p.2 := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have hy_v : M.valid y := hxs_v y hy
    have hcy_v : ME.valid (polyC K y) := extValid_polyC M hm_v hy_v
    have hfy_v : M.PolyValid (polyEval (extField K m) f (polyC K y)) :=
      (ME.polyToF_eval hf_v hcy_v).2.1
    refine ⟨hy_v, (M.polyResultant_spec (algebraMap F (AlgebraicClosure F)) hm_v hfy_v).1⟩
  have hpts_dist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → M.toF (pts[i]).1 ≠ M.toF (pts[j]).1 := by
    intro i j hi hj hij heq
    have hi' : i < xs.length := by simpa [pts] using hi
    have hj' : j < xs.length := by simpa [pts] using hj
    have h1 : (pts[i]).1 = xs[i] := by simp [pts]
    have h2 : (pts[j]).1 = xs[j] := by simp [pts]
    rw [h1, h2] at heq
    have hnodup := List.nodup_iff_injective_getElem.mp hxs_nd
    have hfin := hnodup (a₁ := ⟨i, by simpa using hi'⟩) (a₂ := ⟨j, by simpa using hj'⟩)
      (by simpa using heq)
    exact hij (Fin.mk.inj hfin)
  have hpts_pos : 0 < pts.length := by simp [pts, hxs_len]
  obtain ⟨hinterp_v, hinterp_deg, hinterp_eval⟩ :=
    M.lagrangeInterpGen_spec pts hpts_valid hpts_dist hpts_pos
  have hres_eq_norm_at : ∀ {Ω : Type u_F} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω),
      (M.polyToF (lagrangeInterpGen K pts)).map ι = algPolyNorm ι (M.polyToF m) (ME.polyToF f) := by
    intro Ω _ _ ι
    set NΩ := algPolyNorm ι (M.polyToF m) (ME.polyToF f)
    set QΩ := (M.polyToF (lagrangeInterpGen K pts)).map ι
    have hNΩ_spec := algPolyNorm_natDegree ι hm_mon hf_mon
    have hQΩ_deg : QΩ.natDegree ≤ degN := by
      calc QΩ.natDegree ≤ (M.polyToF (lagrangeInterpGen K pts)).natDegree := Polynomial.natDegree_map_le
        _ ≤ degN := by simp [pts, hxs_len] at hinterp_deg; omega
    have hNΩ_deg : NΩ.natDegree ≤ degN := by rw [hNΩ_spec.2, hdegN_eq]
    have hdiff_zero : QΩ - NΩ = 0 := by
      by_contra hne
      have hdiff_deg : (QΩ - NΩ).natDegree ≤ degN :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le hQΩ_deg hNΩ_deg)
      have hroots_sub : ((xs.map fun y => ι (M.toF y)) : Multiset Ω) ≤ (QΩ - NΩ).roots := by
        have hnd_ι : (xs.map fun y => ι (M.toF y)).Nodup := by
          have : (xs.map fun y => ι (M.toF y)) = (xs.map M.toF).map ι := by simp
          rw [this]; exact hxs_nd.map ι.injective
        refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd_ι)).mpr fun z hz => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
        have hk' : k < pts.length := by simpa [pts] using hk
        have hev := hinterp_eval k hk'
        have hpk : pts[k] = (xs[k], polyResultant K m (polyEval (extField K m) f (polyC K xs[k]))) := by
          simp [pts]
        rw [hpk] at hev
        have hQ_ev : QΩ.eval (ι (M.toF xs[k])) =
            ι (M.toF (polyResultant K m (polyEval (extField K m) f (polyC K xs[k])))) := by
          simp only [QΩ, Polynomial.eval_map, Polynomial.eval₂_at_apply, hev]
        rw [hQ_ev]
        have hy_v : M.valid xs[k] := hxs_v _ (List.getElem_mem hk)
        have hcy_v : ME.valid (polyC K xs[k]) := extValid_polyC M hm_v hy_v
        have hfy_v : M.PolyValid (polyEval (extField K m) f (polyC K xs[k])) :=
          (ME.polyToF_eval hf_v hcy_v).2.1
        rw [(M.polyResultant_spec ι hm_v hfy_v).2]
        have hfy_mk : AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyEval (extField K m) f (polyC K xs[k]))) =
            (ME.polyToF f).eval (AdjoinRoot.of (M.polyToF m) (M.toF xs[k])) := by
          have h1 := (ME.polyToF_eval hf_v hcy_v).1
          have h2 : ME.toF (polyC K xs[k]) = AdjoinRoot.of (M.polyToF m) (M.toF xs[k]) := by
            change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K xs[k])) = _
            rw [M.polyToF_C hy_v, AdjoinRoot.mk_C]
          rw [h2] at h1
          exact h1
        have hfy_eval_eq : ∀ r : {x // x ∈ ((M.polyToF m).map ι).roots},
            ((M.polyToF (polyEval (extField K m) f (polyC K xs[k]))).map ι).eval r.1 =
              ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r.1
                ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).eval (ι (M.toF xs[k])) := by
          intro r
          have hr_root := (Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2
          have hlift := congr_arg (liftRoot ι (M.polyToF m) r.1 hr_root) hfy_mk
          have hcomp : (liftRoot ι (M.polyToF m) r.1 hr_root).comp (AdjoinRoot.of (M.polyToF m)) = ι := by
            ext c; exact liftRoot_of ι (M.polyToF m) r.1 hr_root c
          have hL : liftRoot ι (M.polyToF m) r.1 hr_root (AdjoinRoot.mk (M.polyToF m)
              (M.polyToF (polyEval (extField K m) f (polyC K xs[k])))) =
              ((M.polyToF (polyEval (extField K m) f (polyC K xs[k]))).map ι).eval r.1 := by
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
            have hrt : liftRoot ι (M.polyToF m) r.1 hr_root (AdjoinRoot.root (M.polyToF m)) = r.1 :=
              liftRoot_root ι (M.polyToF m) r.1 hr_root
            rw [AdjoinRoot.algebraMap_eq, hrt, hcomp]
          have hR : liftRoot ι (M.polyToF m) r.1 hr_root ((ME.polyToF f).eval (AdjoinRoot.of (M.polyToF m) (M.toF xs[k]))) =
              ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r.1 hr_root)).eval (ι (M.toF xs[k])) := by
            have h1 := Polynomial.hom_eval₂ (ME.polyToF f) (RingHom.id _) (liftRoot ι (M.polyToF m) r.1 hr_root)
              (AdjoinRoot.of (M.polyToF m) (M.toF xs[k]))
            rw [RingHom.comp_id, Polynomial.eval₂_id, liftRoot_of ι (M.polyToF m) r.1 hr_root,
              ← Polynomial.eval_map] at h1
            exact h1
          exact hL.symm.trans (hlift.trans hR)
        change algResultant ι (M.polyToF m) (M.polyToF (polyEval (extField K m) f (polyC K xs[k]))) =
          (algPolyNorm ι (M.polyToF m) (ME.polyToF f)).eval (ι (M.toF xs[k]))
        unfold algResultant algPolyNorm
        split_ifs with h0
        · rcases h0 with hm0 | hfy0
          · exact absurd hm0 hm_mon.ne_zero
          · rw [Polynomial.eval_multiset_prod]
            -- `fy = 0` means `f(xs[k]) = 0`, so every conjugate `f_r(ι xs[k]) = 0`, and `deg m ≥ 1`!
            have hm_pos : 0 < (M.polyToF m).natDegree := by
              by_contra h
              exact hm_fact.out.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
                (by rw [Polynomial.degree_eq_natDegree hm_mon.ne_zero]; exact_mod_cast (show _ = 0 by omega)))
            have hcard : ((M.polyToF m).map ι).roots.card = (M.polyToF m).natDegree := by
              rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), hm_mon.natDegree_map]
            obtain ⟨r0, hr0⟩ := Multiset.card_pos_iff_exists_mem.mp (hcard ▸ hm_pos)
            symm; apply Multiset.prod_eq_zero
            refine Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr
              ⟨⟨r0, hr0⟩, Multiset.mem_attach _ _, rfl⟩, ?_⟩
            rw [← hfy_eval_eq ⟨r0, hr0⟩, hfy0, Polynomial.map_zero, Polynomial.eval_zero]
        · rw [hm_mon.leadingCoeff, map_one, one_pow, one_mul, Polynomial.eval_multiset_prod,
            Multiset.map_map]
          have h1 : (((M.polyToF m).map ι).roots.map fun r =>
              Polynomial.eval r (Polynomial.map ι (M.polyToF (polyEval (extField K m) f (polyC K xs[k]))))) =
              (((M.polyToF m).map ι).roots.attach.map fun r =>
                Polynomial.eval r.1 (Polynomial.map ι (M.polyToF (polyEval (extField K m) f (polyC K xs[k]))))) := by
            conv_lhs => rw [← Multiset.attach_map_val ((M.polyToF m).map ι).roots]
            rw [Multiset.map_map]; rfl
          rw [h1]
          congr 1; apply Multiset.map_congr rfl
          intro r _; exact hfy_eval_eq r
      have hcard := Multiset.card_le_card hroots_sub
      have hcard' := Polynomial.card_roots' (QΩ - NΩ)
      simp [hxs_len] at hcard
      omega
    exact sub_eq_zero.mp hdiff_zero
  -- Check monicity in `Ω := AlgebraicClosure F` (in `Type u_F`):
  have hinterp_mon : (M.polyToF (lagrangeInterpGen K pts)).Monic := by
    let ι₀ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
    have h1 := hres_eq_norm_at ι₀
    have hN_mon := (algPolyNorm_natDegree ι₀ hm_mon hf_mon).1
    rw [← h1] at hN_mon
    rw [Polynomial.Monic]
    apply ι₀.injective
    rw [map_one, ← Polynomial.leadingCoeff_map_of_injective ι₀.injective]
    exact hN_mon.leadingCoeff
  have hmon_eq : M.polyToF (polyMonic K (lagrangeInterpGen K pts)) =
      M.polyToF (lagrangeInterpGen K pts) := by
    rw [(M.polyToF_monic hinterp_v hinterp_mon.ne_zero).1, hinterp_mon.leadingCoeff,
      inv_one, map_one, one_mul]
  refine ⟨M.polyValid_monic hinterp_v, hmon_eq ▸ hinterp_mon, fun {Ω} _ _ ι => ?_⟩
  rw [hmon_eq]
  exact hres_eq_norm_at (Ω := Ω) ι

/-! ## Section 3: Pigeonhole Shift Existence & `findGoodShiftList_spec` -/

/-- Over any field `F`, given monic irreducible separable `m` of degree `dm` and monic separable
`f ∈ (AdjoinRoot m)[Y]` of degree `df`, among any `> dm^2 * df^2` distinct elements of `F`,
there exists `s` such that `algPolyNorm ι m (f(Y - s * root m))` has no repeated roots! -/
lemma exists_good_shift_in_list {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    (hm_sep : (M.polyToF m).Separable)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_mon : ((M.extFieldModel m hm_v).polyToF f).Monic)
    (hf_sep : ((M.extFieldModel m hm_v).polyToF f).Separable)
    {shifts : List α} (hsh_v : ∀ s ∈ shifts, M.valid s)
    (hsh_nd : (shifts.map M.toF).Nodup)
    (hsh_len : (M.polyToF m).natDegree * (M.polyToF m).natDegree *
      ((M.extFieldModel m hm_v).polyToF f).natDegree *
      ((M.extFieldModel m hm_v).polyToF f).natDegree < shifts.length) :
    ∃ s ∈ shifts, isSqfreeGen K (tragerNormWithPts K m shifts (shiftByAlphaElem K m s f)) = true := by
  classical
  let Ω := AlgebraicClosure F
  let ι : F →+* Ω := algebraMap F Ω
  let ME := M.extFieldModel m hm_v
  set dm := (M.polyToF m).natDegree
  set df := (ME.polyToF f).natDegree
  have hsh_ge : dm * df + 1 ≤ shifts.length := by
    by_cases hdf : df = 0
    · simp [hdf]; omega
    · by_cases hdm : dm = 0
      · simp [hdm]; omega
      · have h3 : dm * df ≤ dm * dm * df * df := by
          have hsq : dm * df ≤ (dm * df) * (dm * df) := Nat.le_mul_self (dm * df)
          linarith
        omega
  -- Collect all bad shifts `s ∈ shifts` where `algPolyNorm ι m (f(Y - s*α))` has a repeated root:
  -- For each `r ∈ (m.map ι).roots`, let `R(r) = (f.map (liftRoot ι m r)).roots`.
  -- A shift `s` is bad iff there exist `r₁ ≠ r₂` in `(m.map ι).roots`, `β₁ ∈ R(r₁)`, `β₂ ∈ R(r₂)`
  -- with `β₁ + ι s * r₁ = β₂ + ι s * r₂`, i.e., `ι s = (β₂ - β₁) / (r₁ - r₂)`!
  let mRoots : Finset Ω := ((M.polyToF m).map ι).roots.toFinset
  have hmRoots_card : mRoots.card ≤ dm :=
    le_trans (Multiset.toFinset_card_le _) (by
      calc ((M.polyToF m).map ι).roots.card ≤ ((M.polyToF m).map ι).natDegree := Polynomial.card_roots' _
        _ = dm := hm_mon.natDegree_map ι)
  let badVals : Finset Ω :=
    mRoots.biUnion fun r₁ =>
      mRoots.biUnion fun r₂ =>
        if hr₁ : r₁ ∈ ((M.polyToF m).map ι).roots then
          if hr₂ : r₂ ∈ ((M.polyToF m).map ι).roots then
            let R₁ := ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₁
              ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₁))).roots.toFinset
            let R₂ := ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₂
              ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₂))).roots.toFinset
            R₁.biUnion fun β₁ => R₂.image fun β₂ => (β₂ - β₁) / (r₁ - r₂)
          else ∅
        else ∅
  have hbad_card : badVals.card ≤ dm * dm * df * df := by
    have h1 : badVals.card ≤ ∑ _r₁ ∈ mRoots, (dm * df * df) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun r₁ _ => ?_)
      refine le_trans Finset.card_biUnion_le ?_
      calc ∑ r₂ ∈ mRoots, (if hr₁ : r₁ ∈ ((M.polyToF m).map ι).roots then
              if hr₂ : r₂ ∈ ((M.polyToF m).map ι).roots then
                let R₁ := ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₁
                  ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₁))).roots.toFinset
                let R₂ := ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₂
                  ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₂))).roots.toFinset
                R₁.biUnion fun β₁ => R₂.image fun β₂ => (β₂ - β₁) / (r₁ - r₂)
              else ∅
            else ∅).card
          ≤ ∑ _r₂ ∈ mRoots, (df * df) := by
            refine Finset.sum_le_sum fun r₂ _ => ?_
            split_ifs with hr₁ hr₂
            · set R₁ := ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₁
                ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₁))).roots.toFinset
              set R₂ := ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₂
                ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₂))).roots.toFinset
              have hR₁ : R₁.card ≤ df := le_trans (Multiset.toFinset_card_le _) (by
                calc _ ≤ _ := Polynomial.card_roots' _
                  _ = df := hf_mon.natDegree_map _)
              have hR₂ : R₂.card ≤ df := le_trans (Multiset.toFinset_card_le _) (by
                calc _ ≤ _ := Polynomial.card_roots' _
                  _ = df := hf_mon.natDegree_map _)
              refine le_trans Finset.card_biUnion_le ?_
              calc ∑ β₁ ∈ R₁, (R₂.image fun β₂ => (β₂ - β₁) / (r₁ - r₂)).card
                  ≤ ∑ _β₁ ∈ R₁, df := Finset.sum_le_sum fun β₁ _ => by
                    have hle : (R₂.image fun β₂ => (β₂ - β₁) / (r₁ - r₂)).card ≤ R₂.card := Finset.card_image_le
                    exact le_trans hle hR₂
                _ = R₁.card * df := by simp
                _ ≤ df * df := Nat.mul_le_mul_right df hR₁
            · simp
            · simp
        _ = mRoots.card * (df * df) := by simp
        _ ≤ dm * (df * df) := Nat.mul_le_mul_right _ hmRoots_card
        _ = dm * df * df := by ring
    calc badVals.card
        ≤ ∑ _r₁ ∈ mRoots, (dm * df * df) := h1
      _ = mRoots.card * (dm * df * df) := by simp
      _ ≤ dm * (dm * df * df) := Nat.mul_le_mul_right _ hmRoots_card
      _ = dm * dm * df * df := by ring
  -- Since `shifts.map (ι ∘ M.toF)` has `shifts.length > dm * dm * df * df ≥ badVals.card` distinct
  -- elements, there exists `s ∈ shifts` with `ι (M.toF s) ∉ badVals`!
  let shFin : Finset Ω := (shifts.map fun s => ι (M.toF s)).toFinset
  have hsh_nd_ι : (shifts.map fun s => ι (M.toF s)).Nodup := by
    have : (shifts.map fun s => ι (M.toF s)) = (shifts.map M.toF).map ι := by simp
    rw [this]; exact hsh_nd.map ι.injective
  have hshFin_card : shFin.card = shifts.length := by
    rw [List.toFinset_card_of_nodup hsh_nd_ι, List.length_map]
  have hex : ∃ z ∈ shFin, z ∉ badVals := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card (show shFin ⊆ badVals from fun z hz => h z hz)
    omega
  obtain ⟨z, hz_sh, hz_not_bad⟩ := hex
  obtain ⟨s, hs_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz_sh)
  refine ⟨s, hs_mem, ?_⟩
  have hs_v : M.valid s := hsh_v s hs_mem
  have hshift := shiftByAlphaElem_spec M hm_v hm_mon hs_v hf_v
  have hshift_mon : (ME.polyToF (shiftByAlphaElem K m s f)).Monic := by
    rw [hshift.2]
    exact hf_mon.comp (Polynomial.monic_X_sub_C _) (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
  have hshift_deg : (ME.polyToF (shiftByAlphaElem K m s f)).natDegree = df := by
    rw [hshift.2, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  have hnrm := tragerNormWithPts_spec M hm_v hm_mon hshift.1 hshift_mon hsh_v hsh_nd
    (by rw [hshift_deg]; exact hsh_ge)
  rw [isSqfreeGen_iff M hnrm.1]
  refine ⟨hnrm.2.1.ne_zero, ?_⟩
  -- Suffices to show `(nrm.map ι).Separable`, i.e., `(algPolyNorm ι m (f(Y - s*α))).Separable`!
  change (M.polyToF (tragerNormWithPts K m shifts (shiftByAlphaElem K m s f))).Separable
  rw [← Polynomial.separable_map ι, hnrm.2.2 ι]
  -- Each factor `g_r(Y) = f_r(Y - ι s * r)` is separable (since `f` is separable) and monic;
  -- and for `r₁ ≠ r₂`, `g_{r₁}` and `g_{r₂}` share no root in `Ω` (since `ι s ∉ badVals`)!
  unfold algPolyNorm
  have hm_nd : ((M.polyToF m).map ι).roots.Nodup := Polynomial.nodup_roots hm_sep.map
  -- Use `Polynomial.separable_multiset_prod` / induction on `Multiset`:
  have hpair_sep : ∀ (r : {x // x ∈ ((M.polyToF m).map ι).roots}),
      ((ME.polyToF (shiftByAlphaElem K m s f)).map
        (liftRoot ι (M.polyToF m) r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).Separable := by
    intro r
    rw [hshift.2, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      map_mul, liftRoot_of, liftRoot_root]
    have hf_r_sep : ((ME.polyToF f).map
        (liftRoot ι (M.polyToF m) r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).Separable :=
      hf_sep.map
    obtain ⟨u, v, huv⟩ := hf_r_sep
    refine ⟨u.comp (Polynomial.X - Polynomial.C (ι (M.toF s) * r.1)),
      v.comp (Polynomial.X - Polynomial.C (ι (M.toF s) * r.1)), ?_⟩
    have hderiv : Polynomial.derivative
        (((ME.polyToF f).map (liftRoot ι (M.polyToF m) r.1
          ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).comp
          (Polynomial.X - Polynomial.C (ι (M.toF s) * r.1))) =
        (Polynomial.derivative ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r.1
          ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2)))).comp
          (Polynomial.X - Polynomial.C (ι (M.toF s) * r.1)) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    rw [hderiv, ← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, huv,
      Polynomial.one_comp]
  have hpair_cop : ∀ (r₁ r₂ : {x // x ∈ ((M.polyToF m).map ι).roots}), r₁ ≠ r₂ →
      IsCoprime
        ((ME.polyToF (shiftByAlphaElem K m s f)).map
          (liftRoot ι (M.polyToF m) r₁.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r₁.2)))
        ((ME.polyToF (shiftByAlphaElem K m s f)).map
          (liftRoot ι (M.polyToF m) r₂.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r₂.2))) := by
    intro r₁ r₂ hne
    set p₁ := (ME.polyToF (shiftByAlphaElem K m s f)).map
      (liftRoot ι (M.polyToF m) r₁.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r₁.2))
    set p₂ := (ME.polyToF (shiftByAlphaElem K m s f)).map
      (liftRoot ι (M.polyToF m) r₂.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r₂.2))
    set g := EuclideanDomain.gcd p₁ p₂
    have hg_ne : g ≠ 0 := fun h0 => (hshift_mon.map _).ne_zero
      (zero_dvd_iff.mp (by rw [← h0]; exact EuclideanDomain.gcd_dvd_left p₁ p₂))
    by_cases hdeg : g.natDegree = 0
    · have hu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg_ne, hdeg]; rfl)
      obtain ⟨w, hw⟩ := hu.exists_left_inv
      exact ⟨w * EuclideanDomain.gcdA p₁ p₂, w * EuclideanDomain.gcdB p₁ p₂, by
        linear_combination w * (EuclideanDomain.gcd_eq_gcd_ab p₁ p₂).symm + hw⟩
    · exfalso
      obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root g (by
        rw [Polynomial.degree_eq_natDegree hg_ne]; exact_mod_cast hdeg)
      have hγ₁ : p₁.eval γ = 0 := by
        obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_left p₁ p₂
        rw [hw, Polynomial.eval_mul, hγ, zero_mul]
      have hγ₂ : p₂.eval γ = 0 := by
        obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_right p₁ p₂
        rw [hw, Polynomial.eval_mul, hγ, zero_mul]
      have hβ₁ : ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₁.1
          ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r₁.2))).eval (γ - ι (M.toF s) * r₁.1) = 0 := by
        dsimp only [p₁] at hγ₁
        rw [hshift.2, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_mul, liftRoot_of, liftRoot_root, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hγ₁
        exact hγ₁
      have hβ₂ : ((ME.polyToF f).map (liftRoot ι (M.polyToF m) r₂.1
          ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r₂.2))).eval (γ - ι (M.toF s) * r₂.1) = 0 := by
        dsimp only [p₂] at hγ₂
        rw [hshift.2, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          map_mul, liftRoot_of, liftRoot_root, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hγ₂
        exact hγ₂
      have hr_diff : r₁.1 - r₂.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
      have hs_eq : ι (M.toF s) =
          ((γ - ι (M.toF s) * r₂.1) - (γ - ι (M.toF s) * r₁.1)) / (r₁.1 - r₂.1) := by
        rw [eq_div_iff hr_diff]; ring
      apply hz_not_bad
      rw [hs_eq]
      refine Finset.mem_biUnion.mpr ⟨r₁.1, Multiset.mem_toFinset.mpr r₁.2,
        Finset.mem_biUnion.mpr ⟨r₂.1, Multiset.mem_toFinset.mpr r₂.2, ?_⟩⟩
      simp only [r₁.2, r₂.2, ↓reduceDIte]
      refine Finset.mem_biUnion.mpr ⟨γ - ι (M.toF s) * r₁.1,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hf_mon.map _).ne_zero).mpr hβ₁),
        Finset.mem_image.mpr ⟨γ - ι (M.toF s) * r₂.1,
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hf_mon.map _).ne_zero).mpr hβ₂), rfl⟩⟩
  -- Deduce `Separable` of the product over the `Nodup` multiset `((M.polyToF m).map ι).roots.attach`:
  have hprod_sep : ∀ (S : Multiset {x // x ∈ ((M.polyToF m).map ι).roots}), S.Nodup →
      (S.map fun r => (ME.polyToF (shiftByAlphaElem K m s f)).map
        (liftRoot ι (M.polyToF m) r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).prod.Separable := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simp [Polynomial.separable_one]
    | cons a T ih =>
        intro hnd
        rw [Multiset.nodup_cons] at hnd
        rw [Multiset.map_cons, Multiset.prod_cons]
        refine (hpair_sep a).mul (ih hnd.2) ?_
        have hcop_T : ∀ U : Multiset {x // x ∈ ((M.polyToF m).map ι).roots}, a ∉ U →
            IsCoprime
              ((ME.polyToF (shiftByAlphaElem K m s f)).map
                (liftRoot ι (M.polyToF m) a.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp a.2)))
              (U.map fun r => (ME.polyToF (shiftByAlphaElem K m s f)).map
                (liftRoot ι (M.polyToF m) r.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp r.2))).prod := by
          intro U
          induction U using Multiset.induction_on with
          | empty => intro _; simp [isCoprime_one_right]
          | cons b U' ihU =>
              intro hnot
              rw [Multiset.map_cons, Multiset.prod_cons]
              refine IsCoprime.mul_right ?_ (ihU fun h => hnot (Multiset.mem_cons_of_mem h))
              exact hpair_cop a b (fun h => hnot (h ▸ Multiset.mem_cons_self _ _))
        exact hcop_T T hnd.1
  exact hprod_sep _ (Multiset.nodup_attach.mpr hm_nd)

lemma findGoodShiftList_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    {evalPts : List α} {f : Poly (Poly α)} :
    ∀ (cand : List α),
      (∃ s ∈ cand, isSqfreeGen K (tragerNormWithPts K m evalPts (shiftByAlphaElem K m s f)) = true) →
      let (s, nrm) := findGoodShiftList K m evalPts f cand
      s ∈ cand ∧
      nrm = tragerNormWithPts K m evalPts (shiftByAlphaElem K m s f) ∧
      isSqfreeGen K nrm = true := by
  intro cand
  induction cand with
  | nil => intro ⟨_, h, _⟩; simp at h
  | cons a rest ih =>
      intro hex
      unfold findGoodShiftList
      dsimp only
      by_cases hsq : isSqfreeGen K (tragerNormWithPts K m evalPts (shiftByAlphaElem K m a f)) = true
      · simp only [hsq, ↓reduceIte]
        exact ⟨List.mem_cons_self, trivial, trivial⟩
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨s, hs, hssq⟩ := hex
        rcases List.mem_cons.mp hs with rfl | hs_rest
        · exact absurd hssq hsq
        · obtain ⟨hmem, heq, hres⟩ := ih ⟨s, hs_rest, hssq⟩
          exact ⟨List.mem_cons_of_mem a hmem, heq, hres⟩

/-! ## Section 4: `factorPolyExtList_spec` -/

theorem factorPolyExtList_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (factorK : Poly α → List (Poly α))
    (hfac : IsSepFactorizer M factorK)
    {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    (hm_sep : (M.polyToF m).Separable)
    {shifts : List α} (hsh_v : ∀ s ∈ shifts, M.valid s)
    (hsh_nd : (shifts.map M.toF).Nodup)
    {f : Poly (Poly α)} (hf_v : (M.extFieldModel m hm_v).PolyValid f)
    (hf_nz : (M.extFieldModel m hm_v).polyToF f ≠ 0)
    (hf_sep : ((M.extFieldModel m hm_v).polyToF f).Separable)
    (hsh_len : (M.polyToF m).natDegree * (M.polyToF m).natDegree *
      ((M.extFieldModel m hm_v).polyToF f).natDegree *
      ((M.extFieldModel m hm_v).polyToF f).natDegree < shifts.length) :
    let ME := M.extFieldModel m hm_v
    (∀ g ∈ factorPolyExtList K factorK m shifts f,
      ME.PolyValid g ∧ (ME.polyToF g).Monic ∧ Irreducible (ME.polyToF g)) ∧
    ((factorPolyExtList K factorK m shifts f).map ME.polyToF).prod =
      ME.polyToF (polySqfreePart (extField K m) f) := by
  classical
  let ME := M.extFieldModel m hm_v
  have hsep := polySepPartCharP_spec ME hf_v hf_nz hf_sep
  set fm := polySepPartCharP (extField K m) f
  have hfm_v : ME.PolyValid fm := hsep.1
  have hfm_mon : (ME.polyToF fm).Monic := hsep.2.2.2.1
  have hfm_sep : (ME.polyToF fm).Separable := hsep.2.2.2.2
  have hfm_deg : (ME.polyToF fm).natDegree = (ME.polyToF f).natDegree := by
    rw [hsep.2.1, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_nz))]
  unfold factorPolyExtList
  dsimp only
  have hdf_eq : polyDeg (extField K m) fm = (ME.polyToF fm).natDegree :=
    (ME.polyToF_natDegree hfm_v).symm
  split_ifs with hd0 hd1
  · have hd0' : polyDeg (extField K m) fm = 0 := beq_iff_eq.mp hd0
    have hfm1 : ME.polyToF fm = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hfm_mon (hdf_eq ▸ hd0')
    exact ⟨fun _ h => by simp at h, by simp only [List.map_nil, List.prod_nil]; exact hfm1.symm.trans hsep.2.2.1⟩
  · have hd1' : polyDeg (extField K m) fm = 1 := beq_iff_eq.mp hd1
    have hfm_deg1 : (ME.polyToF fm).natDegree = 1 := hdf_eq ▸ hd1'
    have hfm_irred : Irreducible (ME.polyToF fm) :=
      Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hfm_mon.ne_zero, hfm_deg1]; rfl)
    exact ⟨fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨hfm_v, hfm_mon, hfm_irred⟩,
      by simp only [List.map_singleton, List.prod_singleton]; exact hsep.2.2.1⟩
  · have hd0' : polyDeg (extField K m) fm ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
    have hd1' : polyDeg (extField K m) fm ≠ 1 := fun h => hd1 (beq_iff_eq.mpr h)
    have hex_s := exists_good_shift_in_list M hm_v hm_mon hm_sep hfm_v hfm_mon hfm_sep
      hsh_v hsh_nd (by rw [hfm_deg]; exact hsh_len)
    have hfg := findGoodShiftList_spec M hm_v shifts hex_s
    rcases hfind : findGoodShiftList K m shifts fm shifts with ⟨s, nrm⟩
    rw [hfind] at hfg
    obtain ⟨hs_mem, hnrm_eq, hnrm_sq⟩ := hfg
    have hs_v : M.valid s := hsh_v s hs_mem
    have hsh_ge : (M.polyToF m).natDegree * (ME.polyToF fm).natDegree + 1 ≤ shifts.length := by
      rw [hfm_deg]
      have hdm_pos : 1 ≤ (M.polyToF m).natDegree := irred_natDegree_pos hm_fact.out
      have hdf_pos : 1 ≤ (ME.polyToF f).natDegree := by rw [← hfm_deg, ← hdf_eq]; omega
      have hsq : (M.polyToF m).natDegree * (ME.polyToF f).natDegree ≤
          ((M.polyToF m).natDegree * (ME.polyToF f).natDegree) *
            ((M.polyToF m).natDegree * (ME.polyToF f).natDegree) := Nat.le_mul_self _
      linarith
    have hshift := shiftByAlphaElem_spec M hm_v hm_mon hs_v hfm_v
    have hshift_mon : (ME.polyToF (shiftByAlphaElem K m s fm)).Monic := by
      rw [hshift.2]; exact hfm_mon.comp (Polynomial.monic_X_sub_C _)
        (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
    have hshift_deg : (ME.polyToF (shiftByAlphaElem K m s fm)).natDegree = (ME.polyToF fm).natDegree := by
      rw [hshift.2, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    have hnrm_spec := tragerNormWithPts_spec M hm_v hm_mon hshift.1 hshift_mon hsh_v hsh_nd
      (by rw [hshift_deg]; exact hsh_ge)
    rw [← hnrm_eq] at hnrm_spec
    have hnrm_sep : (M.polyToF nrm).Separable := (isSqfreeGen_iff M hnrm_spec.1).mp hnrm_sq |>.2
    obtain ⟨hfac_mem, hfac_prod⟩ := hfac nrm hnrm_spec.1 hnrm_spec.2.1.ne_zero hnrm_sep
    have hfac_prod_nrm : ((factorK nrm).map M.polyToF).prod = M.polyToF nrm := by
      rw [hfac_prod,
        (polySqfreePart_eq_monic_of_separable M hnrm_spec.1 hnrm_spec.2.1.ne_zero hnrm_sep).2,
        hnrm_spec.2.1.leadingCoeff, inv_one, map_one, one_mul]
    let Ω := AlgebraicClosure F
    let ι : F →+* Ω := algebraMap F Ω
    let α_root := AdjoinRoot.root (M.polyToF m)
    let sα := AdjoinRoot.of (M.polyToF m) (M.toF s) * α_root
    have hunshift_comp : ∀ p : Polynomial (AdjoinRoot (M.polyToF m)),
        (p.comp (Polynomial.X - Polynomial.C sα)).comp (Polynomial.X + Polynomial.C sα) = p := by
      intro p
      rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      simp [Polynomial.comp_X]
    have hshift_inv : ∀ q : Poly (Poly α), ME.PolyValid q →
        ME.polyToF (shiftByAlphaElem K m (K.neg s) q) =
          (ME.polyToF q).comp (Polynomial.X + Polynomial.C sα) := by
      intro q hq
      have h1 := shiftByAlphaElem_spec M hm_v hm_mon (M.valid_neg hs_v) hq
      rw [h1.2, M.toF_neg hs_v, map_neg, neg_mul, map_neg, sub_neg_eq_add]
    -- Each returned factor is valid, monic, irreducible:
    have hpart1 : ∀ g ∈ (factorK nrm).filterMap (fun hK =>
        let hE : Poly (Poly α) := hK.map (polyC K)
        let fShifted := shiftByAlphaElem K m s fm
        let gShifted := polyGcd (extField K m) fShifted hE
        if polyDeg (extField K m) gShifted == 0 then none
        else some (polyMonic (extField K m) (shiftByAlphaElem K m (K.neg s) gShifted))),
        ME.PolyValid g ∧ (ME.polyToF g).Monic ∧ Irreducible (ME.polyToF g) := by
      intro g hg
      obtain ⟨hK, hhK_mem, hhK_eq⟩ := List.mem_filterMap.mp hg
      obtain ⟨hhK_v, hhK_mon, hhK_irred⟩ := hfac_mem hK hhK_mem
      have hhE_v : ME.PolyValid (hK.map (polyC K)) := by
        intro c hc; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact extValid_polyC M hm_v (hhK_v a ha)
      have hhE_toF : ME.polyToF (hK.map (polyC K)) = (M.polyToF hK).map (AdjoinRoot.of (M.polyToF m)) := by
        clear hhK_eq hhK_mon hhK_irred hhE_v hhK_mem
        induction hK with
        | nil => simp [CompFieldModel.polyToF]
        | cons a as ih =>
            simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
              Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
            rw [ih (fun x hx => hhK_v x (List.mem_cons_of_mem a hx))]
            congr 2
            change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K a)) = _
            rw [M.polyToF_C (hhK_v a List.mem_cons_self), AdjoinRoot.mk_C]
      set gShifted := polyGcd (extField K m) (shiftByAlphaElem K m s fm) (hK.map (polyC K))
      have hgSh_spec := ME.polyGcd_spec hshift.1 hhE_v
      dsimp only at hhK_eq
      by_cases hdeg0 : (polyDeg (extField K m) gShifted == 0) = true
      · simp [gShifted, hdeg0] at hhK_eq
      · simp only [gShifted, hdeg0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hhK_eq
        subst hhK_eq
        have hgSh_pos : 1 ≤ (ME.polyToF gShifted).natDegree := by
          rw [ME.polyToF_natDegree hgSh_spec.1]
          have hne0 : polyDeg (extField K m) gShifted ≠ 0 := fun h => hdeg0 (beq_iff_eq.mpr h)
          dsimp only [gShifted] at hne0
          omega
        have hgSh_mon : (ME.polyToF gShifted).Monic := hgSh_spec.2.2.2.2 (Or.inl hshift_mon.ne_zero)
        have hgSh_irred : Irreducible (ME.polyToF gShifted) :=
          trager_factor_irreducible ι hm_mon hnrm_spec.2.1 (hnrm_spec.2.2 ι)
            (Polynomial.nodup_roots hnrm_sep.map) hhK_irred hgSh_mon hgSh_pos
            hgSh_spec.2.1 (hhE_toF ▸ hgSh_spec.2.2.1)
        have hunsh_v : ME.PolyValid (shiftByAlphaElem K m (K.neg s) gShifted) :=
          (shiftByAlphaElem_spec M hm_v hm_mon (M.valid_neg hs_v) hgSh_spec.1).1
        have hunsh_toF := hshift_inv gShifted hgSh_spec.1
        have hunsh_mon : (ME.polyToF (shiftByAlphaElem K m (K.neg s) gShifted)).Monic := by
          rw [hunsh_toF]; exact hgSh_mon.comp (Polynomial.monic_X_add_C _) (by simp)
        have hpm_eq : ME.polyToF (polyMonic (extField K m) (shiftByAlphaElem K m (K.neg s) gShifted)) =
            (ME.polyToF gShifted).comp (Polynomial.X + Polynomial.C sα) := by
          rw [(ME.polyToF_monic hunsh_v hunsh_mon.ne_zero).1, hunsh_mon.leadingCoeff,
            inv_one, map_one, one_mul, hunsh_toF]
        refine ⟨ME.polyValid_monic hunsh_v, ?_, ?_⟩
        · rw [hpm_eq, ← hunsh_toF]; exact hunsh_mon
        rw [hpm_eq]
        -- Composition by `X + C sα` is a ring automorphism of `E[Y]`, hence preserves `Irreducible`!
        refine ⟨fun hu => hgSh_irred.not_isUnit (by
          have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one] at h1
          omega), fun a b hab => ?_⟩
        have hab' : ME.polyToF gShifted =
            a.comp (Polynomial.X - Polynomial.C sα) * b.comp (Polynomial.X - Polynomial.C sα) := by
          have h1 := congr_arg (fun p => p.comp (Polynomial.X - Polynomial.C sα)) hab
          rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp] at h1
          have hsub : Polynomial.X - Polynomial.C sα + Polynomial.C sα = Polynomial.X := by ring
          rw [hsub, Polynomial.comp_X, Polynomial.mul_comp] at h1
          exact h1
        rcases hgSh_irred.isUnit_or_isUnit hab' with ha | hb
        · left
          have hda := Polynomial.natDegree_eq_zero_of_isUnit ha
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at hda
          have ha_ne : a ≠ 0 := fun h0 => hunsh_mon.ne_zero (by rw [hunsh_toF, hab, h0, zero_mul])
          rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => ha_ne
            (by rw [Polynomial.eq_C_of_natDegree_eq_zero hda, h0, map_zero]))
        · right
          have hdb := Polynomial.natDegree_eq_zero_of_isUnit hb
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at hdb
          have hb_ne : b ≠ 0 := fun h0 => hunsh_mon.ne_zero (by rw [hunsh_toF, hab, h0, mul_zero])
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hb_ne
            (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdb, h0, map_zero]))
    refine ⟨hpart1, ?_⟩
    -- Product of returned factors equals `ME.polyToF fm = ME.polyToF (polySqfreePart ... f)`:
    rw [← hsep.2.2.1]
    -- First prove the product of shifted gcds equals `ME.polyToF (shiftByAlphaElem K m s fm)`:
    have hshifted_prod :
        ((factorK nrm).map fun hK =>
          ME.polyToF (polyGcd (extField K m) (shiftByAlphaElem K m s fm) (hK.map (polyC K)))).prod =
        ME.polyToF (shiftByAlphaElem K m s fm) := by
      have hdvd_nrm : ME.polyToF (shiftByAlphaElem K m s fm) ∣
          ((factorK nrm).map fun hK => (M.polyToF hK).map (AdjoinRoot.of (M.polyToF m))).prod := by
        have h1 : ((factorK nrm).map fun hK => (M.polyToF hK).map (AdjoinRoot.of (M.polyToF m))).prod =
            (M.polyToF nrm).map (AdjoinRoot.of (M.polyToF m)) := by
          rw [← hfac_prod_nrm, Polynomial.map_list_prod, List.map_map]; rfl
        rw [h1]
        exact dvd_algPolyNorm ι hm_mon (hnrm_spec.2.2 ι)
      have hpair_cop_h : (factorK nrm).Pairwise fun h₁ h₂ =>
          IsCoprime ((M.polyToF h₁).map (AdjoinRoot.of (M.polyToF m)))
            ((M.polyToF h₂).map (AdjoinRoot.of (M.polyToF m))) := by
        -- Distinct monic irreducibles in `factorK nrm` (since `nrm` is separable, `factorK nrm` has no repeated factors!):
        have hnd_fac : ((factorK nrm).map M.polyToF).Nodup := by
          have hprod_sep : ((factorK nrm).map M.polyToF).prod.Separable := by
            rw [hfac_prod_nrm]; exact hnrm_sep
          have haux : ∀ l : List (Polynomial F), (∀ p ∈ l, Irreducible p) → l.prod.Separable → l.Nodup := by
            intro l; induction l with
            | nil => intro _ _; exact List.nodup_nil
            | cons a as ih =>
                intro hirr hsp
                rw [List.prod_cons] at hsp
                rw [List.nodup_cons]
                refine ⟨fun ha_in => ?_, ih (fun p hp => hirr p (List.mem_cons_of_mem a hp))
                  (Polynomial.Separable.of_mul_right hsp)⟩
                have hdvd_a : a ∣ as.prod := List.dvd_prod ha_in
                have hcop := isCoprime_of_separable_mul hsp
                have hu : IsUnit a := isUnit_of_dvd_one (by
                  obtain ⟨u, v, huv⟩ := hcop; rw [← huv]
                  exact dvd_add (dvd_mul_of_dvd_right (dvd_refl a) u) (dvd_mul_of_dvd_right hdvd_a v))
                exact (hirr a List.mem_cons_self).not_isUnit hu
          exact haux _ (fun p hp => by obtain ⟨hK, hhK, rfl⟩ := List.mem_map.mp hp; exact (hfac_mem hK hhK).2.2) hprod_sep
        have hpw := List.pairwise_map.mp hnd_fac
        refine hpw.imp_of_mem fun {h₁ h₂} hh₁ hh₂ hne => ?_
        have hcopF : IsCoprime (M.polyToF h₁) (M.polyToF h₂) := by
          have hi₁ := (hfac_mem h₁ hh₁).2.2
          have hi₂ := (hfac_mem h₂ hh₂).2.2
          have hm₁ := (hfac_mem h₁ hh₁).2.1
          have hm₂ := (hfac_mem h₂ hh₂).2.1
          exact (hi₁.isCoprime_or_dvd (M.polyToF h₂)).resolve_right fun hd => hne
            (Polynomial.eq_of_monic_of_associated hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hd))
        exact hcopF.map (Polynomial.mapRingHom (AdjoinRoot.of (M.polyToF m)))
      have hshift_sqfree : Squarefree (ME.polyToF (shiftByAlphaElem K m s fm)) := by
        have hsep_sh : (ME.polyToF (shiftByAlphaElem K m s fm)).Separable := by
          rw [hshift.2]
          obtain ⟨u, v, huv⟩ := hfm_sep
          refine ⟨u.comp (Polynomial.X - Polynomial.C sα), v.comp (Polynomial.X - Polynomial.C sα), ?_⟩
          have hderiv : Polynomial.derivative ((ME.polyToF fm).comp (Polynomial.X - Polynomial.C sα)) =
              (Polynomial.derivative (ME.polyToF fm)).comp (Polynomial.X - Polynomial.C sα) := by
            rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, one_mul]
          rw [hderiv, ← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, huv,
            Polynomial.one_comp]
        exact hsep_sh.squarefree
      exact prod_gcd_eq_of_dvd_prod
        ((factorK nrm).map fun hK => (M.polyToF hK).map (AdjoinRoot.of (M.polyToF m)))
        (ME.polyToF (shiftByAlphaElem K m s fm))
        hshift_mon hshift_sqfree (List.pairwise_map.mpr hpair_cop_h) hdvd_nrm
        ((factorK nrm).map fun hK =>
          ME.polyToF (polyGcd (extField K m) (shiftByAlphaElem K m s fm) (hK.map (polyC K))))
        (by simp) fun i hi => by
          have hi' : i < (factorK nrm).length := by simpa using hi
          set hK := (factorK nrm)[i]'hi'
          have hhK_mem : hK ∈ factorK nrm := List.getElem_mem hi'
          have hhK_v := (hfac_mem hK hhK_mem).1
          have hhE_v : ME.PolyValid (hK.map (polyC K)) := fun c hc => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact extValid_polyC M hm_v (hhK_v a ha)
          have hhE_toF : ME.polyToF (hK.map (polyC K)) = (M.polyToF hK).map (AdjoinRoot.of (M.polyToF m)) :=
            extPolyToF_map_polyC M hm_v hhK_v
          have hgs := ME.polyGcd_spec hshift.1 hhE_v
          rw [hhE_toF] at hgs
          simp only [List.getElem_map]
          exact ⟨hgs.2.2.2.2 (Or.inl hshift_mon.ne_zero), hgs.2.1, hgs.2.2.1, hgs.2.2.2.1⟩
    -- Now apply `comp (X + C sα)` to `hshifted_prod` and drop the degree-0 (= 1) terms!
    have hdrop :
        (((factorK nrm).filterMap (fun hK =>
          let hE : Poly (Poly α) := hK.map (polyC K)
          let fShifted := shiftByAlphaElem K m s fm
          let gShifted := polyGcd (extField K m) fShifted hE
          if polyDeg (extField K m) gShifted == 0 then none
          else some (polyMonic (extField K m) (shiftByAlphaElem K m (K.neg s) gShifted)))).map ME.polyToF).prod =
        (((factorK nrm).map fun hK =>
          ME.polyToF (polyGcd (extField K m) (shiftByAlphaElem K m s fm) (hK.map (polyC K)))).prod).comp
          (Polynomial.X + Polynomial.C sα) := by
      have hgen : ∀ l : List (Poly α), (∀ hK ∈ l, M.PolyValid hK) →
          (((l.filterMap (fun hK =>
            let hE : Poly (Poly α) := hK.map (polyC K)
            let fShifted := shiftByAlphaElem K m s fm
            let gShifted := polyGcd (extField K m) fShifted hE
            if polyDeg (extField K m) gShifted == 0 then none
            else some (polyMonic (extField K m) (shiftByAlphaElem K m (K.neg s) gShifted)))).map ME.polyToF).prod) =
          ((l.map fun hK =>
            ME.polyToF (polyGcd (extField K m) (shiftByAlphaElem K m s fm) (hK.map (polyC K)))).prod).comp
            (Polynomial.X + Polynomial.C sα) := by
        intro l; induction l with
        | nil => intro _; simp [Polynomial.one_comp]
        | cons hK rest ih =>
            intro hl
            have hhK_v := hl hK List.mem_cons_self
            have hhE_v : ME.PolyValid (hK.map (polyC K)) := fun c hc => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact extValid_polyC M hm_v (hhK_v a ha)
            set gSh := polyGcd (extField K m) (shiftByAlphaElem K m s fm) (hK.map (polyC K))
            have hgs := ME.polyGcd_spec hshift.1 hhE_v
            have hgSh_mon : (ME.polyToF gSh).Monic := hgs.2.2.2.2 (Or.inl hshift_mon.ne_zero)
            simp only [List.filterMap_cons, List.map_cons, List.prod_cons, Polynomial.mul_comp]
            by_cases hd : (polyDeg (extField K m) gSh == 0) = true
            · simp only [gSh, hd, ↓reduceIte]
              have hg1 : ME.polyToF gSh = 1 :=
                Polynomial.eq_one_of_monic_natDegree_zero hgSh_mon ((ME.polyToF_natDegree hgs.1).trans (beq_iff_eq.mp hd))
              rw [hg1, Polynomial.one_comp, one_mul]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem hK hx))
            · simp only [gSh] at hd
              simp only [hd, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
              rw [ih (fun x hx => hl x (List.mem_cons_of_mem hK hx))]
              congr 1
              have hunsh_v := (shiftByAlphaElem_spec M hm_v hm_mon (M.valid_neg hs_v) hgs.1).1
              have hunsh_toF := hshift_inv gSh hgs.1
              have hunsh_mon : (ME.polyToF (shiftByAlphaElem K m (K.neg s) gSh)).Monic := by
                rw [hunsh_toF]; exact hgSh_mon.comp (Polynomial.monic_X_add_C _)
                  (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
              rw [(ME.polyToF_monic hunsh_v hunsh_mon.ne_zero).1, hunsh_mon.leadingCoeff,
                inv_one, map_one, one_mul, hunsh_toF]
      exact hgen (factorK nrm) (fun hK hhK => (hfac_mem hK hhK).1)
    rw [hdrop, hshifted_prod, hshift.2, hunshift_comp]

/-! ## Section 5: `adjoinRootPrimList_spec` and `splittingFieldList_spec` -/

lemma adjoinRootPrimList_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    (hm_sep : (M.polyToF m).Separable)
    {g : Poly (Poly α)} (hg_v : (M.extFieldModel m hm_v).PolyValid g)
    (hg_mon : ((M.extFieldModel m hm_v).polyToF g).Monic)
    (hg_irred : Irreducible ((M.extFieldModel m hm_v).polyToF g))
    (hg_sep : ((M.extFieldModel m hm_v).polyToF g).Separable)
    (hg_deg : 1 < ((M.extFieldModel m hm_v).polyToF g).natDegree)
    {shifts : List α} (hsh_v : ∀ s ∈ shifts, M.valid s)
    (hsh_nd : (shifts.map M.toF).Nodup)
    (hsh_len : (M.polyToF m).natDegree * (M.polyToF m).natDegree *
      ((M.extFieldModel m hm_v).polyToF g).natDegree *
      ((M.extFieldModel m hm_v).polyToF g).natDegree < shifts.length) :
    let ME := M.extFieldModel m hm_v
    let (m', θInL', βInL') := adjoinRootPrimList K m g shifts
    ∃ (hm'_v : M.PolyValid m') (hm'_irred : Irreducible (M.polyToF m')),
      haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
      let ML' := M.extFieldModel m' hm'_v
      (M.polyToF m').Monic ∧
      (M.polyToF m').Separable ∧
      ML'.valid θInL' ∧
      ML'.valid βInL' ∧
      ∃ (hθ_root : (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m')) (ML'.toF θInL') = 0),
        ((ME.polyToF g).map (AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) (ML'.toF θInL')
          hθ_root)).eval (ML'.toF βInL') = 0 ∧
        AdjoinRoot.root (M.polyToF m') ∈
          Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m')) ∪ {ML'.toF θInL', ML'.toF βInL'}) := by
  classical
  let ME := M.extFieldModel m hm_v
  generalize hres : adjoinRootPrimList K m g shifts = res
  rcases res with ⟨m_out, θ_out, β_out⟩
  dsimp only
  unfold adjoinRootPrimList at hres
  dsimp only at hres
  have hdm_eq : polyDeg K m = (M.polyToF m).natDegree := (M.polyToF_natDegree hm_v).symm
  split_ifs at hres with hdm1 hdm_eq1
  · have hm_deg1 : (M.polyToF m).natDegree = 1 := by
      have hpos : 0 < (M.polyToF m).natDegree := irred_natDegree_pos hm_fact.out
      omega
    rcases Prod.mk.inj hres with ⟨hm_out, hθβ⟩
    rcases Prod.mk.inj hθβ with ⟨hθ_out, hβ_out⟩
    subst hm_out hθ_out hβ_out
    set θ0 := K.neg (polyCoeff K m 0)
    have hθ0_v : M.valid θ0 := M.valid_neg (polyValid_polyCoeff M hm_v 0)
    have hm_eq : M.polyToF m = Polynomial.X - Polynomial.C (M.toF θ0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hm_deg1)
      have hc1 : (M.polyToF m).coeff 1 = 1 := hm_deg1 ▸ hm_mon.leadingCoeff
      have hc0 : (M.polyToF m).coeff 0 = -M.toF θ0 := by
        rw [M.toF_neg (polyValid_polyCoeff M hm_v 0), polyToF_coeff_val M 0, neg_neg]
      rw [hc1, hc0, map_one, one_mul, map_neg, ← sub_eq_add_neg] at h1
      exact h1
    -- `AdjoinRoot m ≃+* F` via `eval θ0`:
    let e : AdjoinRoot (M.polyToF m) →+* F :=
      AdjoinRoot.lift (RingHom.id F) (M.toF θ0) (by rw [hm_eq]; simp)
    have he_of : ∀ c : F, e (AdjoinRoot.of (M.polyToF m) c) = c := fun c => AdjoinRoot.lift_of _
    have he_root : e (AdjoinRoot.root (M.polyToF m)) = M.toF θ0 := AdjoinRoot.lift_root _
    have he_inv : ∀ x : AdjoinRoot (M.polyToF m), AdjoinRoot.of (M.polyToF m) (e x) = x := by
      intro x
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      refine Polynomial.induction_on' P (fun a b ha hb => by simp [map_add, ha, hb]) (fun k c => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
      simp only [map_mul, map_pow, he_of, he_root]
      have hrt : AdjoinRoot.root (M.polyToF m) = AdjoinRoot.of (M.polyToF m) (M.toF θ0) := by
        have h0 : (Polynomial.X - Polynomial.C (M.toF θ0)).eval₂ (AdjoinRoot.of (M.polyToF m))
            (AdjoinRoot.root (M.polyToF m)) = 0 := by
          rw [← hm_eq]; exact AdjoinRoot.eval₂_root (M.polyToF m)
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h0
        exact h0
      rw [hrt]
    let eEquiv : AdjoinRoot (M.polyToF m) ≃+* F :=
      { e with invFun := AdjoinRoot.of (M.polyToF m), left_inv := he_inv, right_inv := he_of }
    set gK : Poly α := g.map fun c => polyEval K c θ0
    have hgK_v : M.PolyValid gK := fun c hc => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact (M.polyToF_eval (hg_v p hp).1 hθ0_v).2
    have hgK_eq : M.polyToF gK = (ME.polyToF g).map e := by
      have hgen : ∀ l : Poly (Poly α), ME.PolyValid l →
          M.polyToF (l.map fun c => polyEval K c θ0) = (ME.polyToF l).map e := by
        intro l; induction l with
        | nil => intro _; simp [CompFieldModel.polyToF]
        | cons p ps ih =>
            intro hl
            simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
              Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
            rw [ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
            congr 2
            rw [(M.polyToF_eval (hl p List.mem_cons_self).1 hθ0_v).1]
            change _ = e (AdjoinRoot.mk (M.polyToF m) (M.polyToF p))
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂]
            have hcomp : e.comp (algebraMap F (AdjoinRoot (M.polyToF m))) = RingHom.id F := by
              ext c; exact he_of c
            rw [hcomp, he_root, Polynomial.eval₂_id]
      exact hgen g hg_v
    have hgK_mon : (M.polyToF gK).Monic := hgK_eq ▸ hg_mon.map e
    have hgK_irred : Irreducible (M.polyToF gK) := by
      rw [hgK_eq]
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eEquiv).toMulEquiv).mpr hg_irred
    have hgK_sep : (M.polyToF gK).Separable := hgK_eq ▸ hg_sep.map
    have hgK_deg : 1 < (M.polyToF gK).natDegree := by
      rw [hgK_eq, hg_mon.natDegree_map]; exact hg_deg
    haveI : Fact (Irreducible (M.polyToF gK)) := ⟨hgK_irred⟩
    have hθ_root_gK : (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF gK))
        ((M.extFieldModel gK hgK_v).toF (polyC K θ0)) = 0 := by
      change (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF gK))
        (AdjoinRoot.mk (M.polyToF gK) (M.polyToF (polyC K θ0))) = 0
      rw [M.polyToF_C hθ0_v, AdjoinRoot.mk_C, hm_eq, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sub_self]
    refine ⟨hgK_v, hgK_irred, hgK_mon, hgK_sep, extValid_polyC M hgK_v hθ0_v,
      extValid_polyX M hgK_v hgK_deg, hθ_root_gK, ?_, ?_⟩
    · have hθ_val : (M.extFieldModel gK hgK_v).toF (polyC K θ0) =
          AdjoinRoot.of (M.polyToF gK) (M.toF θ0) := by
        change AdjoinRoot.mk (M.polyToF gK) (M.polyToF (polyC K θ0)) = _
        rw [M.polyToF_C hθ0_v, AdjoinRoot.mk_C]
      have hβ_val : (M.extFieldModel gK hgK_v).toF (polyX K) = AdjoinRoot.root (M.polyToF gK) := by
        change AdjoinRoot.mk (M.polyToF gK) (M.polyToF (polyX K)) = _
        rw [M.polyToF_X, AdjoinRoot.mk_X]
      have hlift_eq : AdjoinRoot.lift (AdjoinRoot.of (M.polyToF gK))
          ((M.extFieldModel gK hgK_v).toF (polyC K θ0)) hθ_root_gK =
          (AdjoinRoot.of (M.polyToF gK)).comp e := by
        apply AdjoinRoot.ringHom_ext
        · ext c; simp [he_of]
        · rw [AdjoinRoot.lift_root, RingHom.comp_apply, he_root, hθ_val]
      rw [hlift_eq, ← Polynomial.map_map, ← hgK_eq, hβ_val, Polynomial.eval_map]
      exact AdjoinRoot.eval₂_root (M.polyToF gK)
    · have hβ_val : (M.extFieldModel gK hgK_v).toF (polyX K) = AdjoinRoot.root (M.polyToF gK) := by
        change AdjoinRoot.mk (M.polyToF gK) (M.polyToF (polyX K)) = _
        rw [M.polyToF_X, AdjoinRoot.mk_X]
      rw [← hβ_val]
      exact Subring.subset_closure (Or.inr (by simp))
  · exfalso
    have hpos : 0 < (M.polyToF m).natDegree := irred_natDegree_pos hm_fact.out
    have h1 : polyDeg K m = 1 := by omega
    exact hdm_eq1 (beq_iff_eq.mpr h1)
  · have hex_s := exists_good_shift_in_list M hm_v hm_mon hm_sep hg_v hg_mon hg_sep
      hsh_v hsh_nd hsh_len
    have hfg := findGoodShiftList_spec M hm_v shifts hex_s
    rcases hfind : findGoodShiftList K m shifts g shifts with ⟨s, m'⟩
    rw [hfind] at hfg hres
    dsimp only at hres
    rcases Prod.mk.inj hres with ⟨hm_out, hθβ⟩
    rcases Prod.mk.inj hθβ with ⟨hθ_out, hβ_out⟩
    subst hm_out hθ_out hβ_out
    obtain ⟨hs_mem, hm'_eq, hm'_sq⟩ := hfg
    have hs_v : M.valid s := hsh_v s hs_mem
    have hsh_ge : (M.polyToF m).natDegree * (ME.polyToF g).natDegree + 1 ≤ shifts.length := by
      have hsq : (M.polyToF m).natDegree * (ME.polyToF g).natDegree ≤
          ((M.polyToF m).natDegree * (ME.polyToF g).natDegree) *
            ((M.polyToF m).natDegree * (ME.polyToF g).natDegree) := Nat.le_mul_self _
      linarith
    have hshift := shiftByAlphaElem_spec M hm_v hm_mon hs_v hg_v
    have hshift_mon : (ME.polyToF (shiftByAlphaElem K m s g)).Monic := by
      rw [hshift.2]; exact hg_mon.comp (Polynomial.monic_X_sub_C _)
        (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
    have hshift_deg : (ME.polyToF (shiftByAlphaElem K m s g)).natDegree = (ME.polyToF g).natDegree := by
      rw [hshift.2, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    have hm'_spec := tragerNormWithPts_spec M hm_v hm_mon hshift.1 hshift_mon hsh_v hsh_nd
      (by rw [hshift_deg]; exact hsh_ge)
    rw [← hm'_eq] at hm'_spec
    have hm'_sep : (M.polyToF m').Separable := (isSqfreeGen_iff M hm'_spec.1).mp hm'_sq |>.2
    let Ω := AlgebraicClosure F
    let ι : F →+* Ω := algebraMap F Ω
    have hshift_irred : Irreducible (ME.polyToF (shiftByAlphaElem K m s g)) := by
      rw [hshift.2]
      refine ⟨fun hu => hg_irred.not_isUnit (by
        have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h1
        have hg_pos : 0 < (ME.polyToF g).natDegree := by
          by_contra h0
          exact hg_irred.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero]; exact_mod_cast (show _ = 0 by omega)))
        omega), fun a b hab => ?_⟩
      have hab' : ME.polyToF g =
          a.comp (Polynomial.X + Polynomial.C (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m))) *
          b.comp (Polynomial.X + Polynomial.C (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m))) := by
        have h1 := congr_arg (fun p => p.comp (Polynomial.X + Polynomial.C
          (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m)))) hab
        rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp] at h1
        have hadd : Polynomial.X + Polynomial.C (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m)) -
            Polynomial.C (AdjoinRoot.of (M.polyToF m) (M.toF s) * AdjoinRoot.root (M.polyToF m)) = Polynomial.X := by ring
        rw [hadd, Polynomial.comp_X, Polynomial.mul_comp] at h1
        exact h1
      rcases hg_irred.isUnit_or_isUnit hab' with ha | hb
      · left
        have hda := Polynomial.natDegree_eq_zero_of_isUnit ha
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one] at hda
        have ha_ne : a ≠ 0 := fun h0 => hshift_mon.ne_zero (by rw [hshift.2, hab, h0, zero_mul])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => ha_ne
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hda, h0, map_zero]))
      · right
        have hdb := Polynomial.natDegree_eq_zero_of_isUnit hb
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one] at hdb
        have hb_ne : b ≠ 0 := fun h0 => hshift_mon.ne_zero (by rw [hshift.2, hab, h0, mul_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hb_ne
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdb, h0, map_zero]))
    have hm'_irred : Irreducible (M.polyToF m') :=
      trager_norm_irreducible ι hm_mon hshift_irred hm'_spec.2.1 (hm'_spec.2.2 ι)
        (Polynomial.nodup_roots hm'_sep.map)
    haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
    let ML' := M.extFieldModel m' hm'_spec.1
    -- Now verify `common = polyGcd L' mOfX gOfX` has degree 1 (unique common root `θInL'` of `m(X)` and `g(X, θ' - s*X)`):
    have hm'_deg : 1 < (M.polyToF m').natDegree := by
      have h1 := congr_arg Polynomial.natDegree (hm'_spec.2.2 ι)
      rw [hm'_spec.2.1.natDegree_map, (algPolyNorm_natDegree ι hm_mon hshift_mon).2, hshift_deg] at h1
      have hdm_gt1 : 1 < (M.polyToF m).natDegree := by rw [← hdm_eq]; omega
      have hmul : 2 * 2 ≤ (M.polyToF m).natDegree * (ME.polyToF g).natDegree :=
        Nat.mul_le_mul hdm_gt1 hg_deg
      omega
    let liftCoeff (c : Poly α) : Poly (Poly α) := c.map (polyC K)
    have hliftCoeff_v : ∀ c : Poly α, M.PolyValid c → ML'.PolyValid (liftCoeff c) := fun c hc x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact extValid_polyC M hm'_spec.1 (hc a ha)
    have hliftCoeff_toF : ∀ c : Poly α, M.PolyValid c →
        ML'.polyToF (liftCoeff c) = (M.polyToF c).map (AdjoinRoot.of (M.polyToF m')) := by
      intro c hc; induction c with
      | nil => simp [liftCoeff, CompFieldModel.polyToF]
      | cons a as ih =>
          simp only [liftCoeff, List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
            Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
          rw [ih (fun x hx => hc x (List.mem_cons_of_mem a hx))]
          congr 2
          change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyC K a)) = _
          rw [M.polyToF_C (hc a List.mem_cons_self), AdjoinRoot.mk_C]
    set yOfX : Poly (Poly α) := [polyX K, polyC K (K.neg s)]
    have hyOfX_v : ML'.PolyValid yOfX := by
      intro c hc; simp only [yOfX, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact extValid_polyX M hm'_spec.1 hm'_deg
      · exact extValid_polyC M hm'_spec.1 (M.valid_neg hs_v)
    have hyOfX_toF : ML'.polyToF yOfX =
        Polynomial.C (AdjoinRoot.root (M.polyToF m')) -
          Polynomial.C (AdjoinRoot.of (M.polyToF m') (M.toF s)) * Polynomial.X := by
      simp only [yOfX, CompFieldModel.polyToF_cons, CompFieldModel.polyToF, List.foldr_nil,
        mul_zero, add_zero]
      have h1 : ML'.toF (polyX K) = AdjoinRoot.root (M.polyToF m') := by
        change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyX K)) = _
        rw [M.polyToF_X, AdjoinRoot.mk_X]
      have h2 : ML'.toF (polyC K (K.neg s)) = -AdjoinRoot.of (M.polyToF m') (M.toF s) := by
        change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyC K (K.neg s))) = _
        rw [M.polyToF_C (M.valid_neg hs_v), M.toF_neg hs_v, AdjoinRoot.mk_C, map_neg]
      rw [h1, h2, map_neg]; ring
    set gOfX : Poly (Poly α) :=
      g.foldr (fun c acc => polyAdd (extField K m') (liftCoeff c) (polyMul (extField K m') yOfX acc)) []
    have hgOfX_v_gen : ∀ l : Poly (Poly α), ME.PolyValid l →
        ML'.PolyValid (l.foldr (fun c acc =>
          polyAdd (extField K m') (liftCoeff c) (polyMul (extField K m') yOfX acc)) []) := by
      intro l; induction l with
      | nil => intro _; simp [CompFieldModel.PolyValid]
      | cons c cs ih =>
          intro hl
          exact ML'.polyValid_add (hliftCoeff_v c (hl c List.mem_cons_self).1)
            (ML'.polyValid_mul hyOfX_v (ih (fun x hx => hl x (List.mem_cons_of_mem c hx))))
    have hgOfX_v : ML'.PolyValid gOfX := hgOfX_v_gen g hg_v
    have hgOfX_eval : ∀ (L_ext : Type _) [Field L_ext] (φ : AdjoinRoot (M.polyToF m') →+* L_ext)
        (r : L_ext) (hr : (M.polyToF m).eval₂ (φ.comp (AdjoinRoot.of (M.polyToF m'))) r = 0),
        ((ML'.polyToF gOfX).map φ).eval r =
          ((ME.polyToF g).map (AdjoinRoot.lift (φ.comp (AdjoinRoot.of (M.polyToF m'))) r hr)).eval
            (φ (AdjoinRoot.root (M.polyToF m')) - φ (AdjoinRoot.of (M.polyToF m') (M.toF s)) * r) := by
      intro L_ext _ φ r hr
      have hgen : ∀ l : Poly (Poly α), ME.PolyValid l →
          ((ML'.polyToF (l.foldr (fun c acc =>
            polyAdd (extField K m') (liftCoeff c) (polyMul (extField K m') yOfX acc)) [])).map φ).eval r =
          ((ME.polyToF l).map (AdjoinRoot.lift (φ.comp (AdjoinRoot.of (M.polyToF m'))) r hr)).eval
            (φ (AdjoinRoot.root (M.polyToF m')) - φ (AdjoinRoot.of (M.polyToF m') (M.toF s)) * r) := by
        intro l; induction l with
        | nil => intro _; simp [CompFieldModel.polyToF]
        | cons c cs ih =>
            intro hl
            have hc_v := (hl c List.mem_cons_self).1
            have hcs_v : ME.PolyValid cs := fun x hx => hl x (List.mem_cons_of_mem c hx)
            have htail_v := hgOfX_v_gen cs hcs_v
            change ((ML'.polyToF (polyAdd (extField K m') (liftCoeff c)
                (polyMul (extField K m') yOfX _))).map φ).eval r = _
            rw [ML'.polyToF_add (hliftCoeff_v c hc_v) (ML'.polyValid_mul hyOfX_v htail_v),
              ML'.polyToF_mul hyOfX_v htail_v, hliftCoeff_toF c hc_v, hyOfX_toF,
              Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
              ih hcs_v]
            simp only [CompFieldModel.polyToF_cons, Polynomial.map_add, Polynomial.map_C,
              Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_X, Polynomial.map_sub, Polynomial.eval_sub]
            congr 1
            rw [Polynomial.map_map, Polynomial.eval_map]
            change (M.polyToF c).eval₂ (φ.comp (AdjoinRoot.of (M.polyToF m'))) r =
              AdjoinRoot.lift (φ.comp (AdjoinRoot.of (M.polyToF m'))) r hr (AdjoinRoot.mk (M.polyToF m) (M.polyToF c))
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂]
            have hcomp' : (AdjoinRoot.lift (φ.comp (AdjoinRoot.of (M.polyToF m'))) r hr).comp
                (algebraMap F (AdjoinRoot (M.polyToF m))) = φ.comp (AdjoinRoot.of (M.polyToF m')) := by
              ext a; exact AdjoinRoot.lift_of hr
            rw [hcomp', AdjoinRoot.lift_root hr]
      exact hgen g hg_v
    set mOfX := liftCoeff m
    set common := polyGcd (extField K m') mOfX gOfX
    have hmOfX_v : ML'.PolyValid mOfX := hliftCoeff_v m hm_v
    have hmOfX_toF : ML'.polyToF mOfX = (M.polyToF m).map (AdjoinRoot.of (M.polyToF m')) :=
      hliftCoeff_toF m hm_v
    have hcomm_spec := ML'.polyGcd_spec hmOfX_v hgOfX_v
    have hcomm_mon : (ML'.polyToF common).Monic :=
      hcomm_spec.2.2.2.2 (Or.inl (by rw [hmOfX_toF]; exact (hm_mon.map _).ne_zero))
    -- Show `(ML'.polyToF common).natDegree = 1` by embedding `AdjoinRoot m' ↪ Ω`!
    haveI : FiniteDimensional F (AdjoinRoot (M.polyToF m')) :=
      (AdjoinRoot.powerBasis hm'_spec.2.1.ne_zero).finite
    haveI : Algebra.IsAlgebraic F (AdjoinRoot (M.polyToF m')) := Algebra.IsAlgebraic.of_finite _ _
    let ψ : AdjoinRoot (M.polyToF m') →ₐ[F] Ω :=
      IsAlgClosed.lift (R := F) (S := AdjoinRoot (M.polyToF m')) (M := Ω)
    have hψ_comp : ψ.toRingHom.comp (AdjoinRoot.of (M.polyToF m')) = ι := by
      ext c; exact ψ.commutes c
    have hθ'_root_m' : ((M.polyToF m').map ι).eval (ψ (AdjoinRoot.root (M.polyToF m'))) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    -- Since `(M.polyToF m').map ι = algPolyNorm ι m (f_shift)` is separable, `ψ (root m')` is a root
    -- of `f_shift` at a UNIQUE root `r₀` of `m.map ι`!
    have hθ'_in_norm : (algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaElem K m s g))).eval
        (ψ (AdjoinRoot.root (M.polyToF m'))) = 0 := by
      rw [← hm'_spec.2.2 ι]; exact hθ'_root_m'
    unfold algPolyNorm at hθ'_in_norm
    rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hθ'_in_norm
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hθ'_in_norm
    obtain ⟨⟨r₀, hr₀⟩, _, rfl⟩ := Multiset.mem_map.mp hp
    have hr₀_m : (M.polyToF m).eval₂ (ψ.toRingHom.comp (AdjoinRoot.of (M.polyToF m'))) r₀ = 0 := by
      rw [hψ_comp, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₀
    have hr₀_gOfX : ((ML'.polyToF gOfX).map ψ.toRingHom).eval r₀ = 0 := by
      rw [hgOfX_eval Ω ψ.toRingHom r₀ hr₀_m]
      have hlift_eq : AdjoinRoot.lift (ψ.toRingHom.comp (AdjoinRoot.of (M.polyToF m'))) r₀ hr₀_m =
          liftRoot ι (M.polyToF m) r₀ ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₀) := by
        apply AdjoinRoot.ringHom_ext
        · ext c
          simp only [RingHom.comp_apply, AdjoinRoot.lift_of, liftRoot_of]
          exact congr_arg (fun f : F →+* Ω => f c) hψ_comp
        · simp [liftRoot_root]
      rw [hlift_eq]
      have hψ_s : ψ.toRingHom (AdjoinRoot.of (M.polyToF m') (M.toF s)) = ι (M.toF s) := ψ.commutes _
      rw [hψ_s]
      dsimp only at hp0
      rw [hshift.2, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        map_mul, liftRoot_of, liftRoot_root, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hp0
      exact hp0
    have hcomm_roots_eq : ((ML'.polyToF common).map ψ.toRingHom).roots = {r₀} := by
      have hcomm_div_m : (ML'.polyToF common).map ψ.toRingHom ∣ (M.polyToF m).map ι := by
        rw [← hψ_comp, ← Polynomial.map_map, ← hmOfX_toF]
        exact Polynomial.map_dvd ψ.toRingHom hcomm_spec.2.1
      have hcomm_nd : ((ML'.polyToF common).map ψ.toRingHom).roots.Nodup :=
        Polynomial.nodup_roots (Polynomial.Separable.of_dvd hm_sep.map hcomm_div_m)
      have hr₀_mem : r₀ ∈ ((ML'.polyToF common).map ψ.toRingHom).roots := by
        rw [Polynomial.mem_roots (hcomm_mon.map _).ne_zero, Polynomial.IsRoot]
        have hbez := ML'.polyExtGcd_spec hmOfX_v hgOfX_v
        rcases hpg : polyExtGcd (extField K m') mOfX gOfX with ⟨gg, u, v⟩
        rw [hpg] at hbez
        have hdvd_comm : ML'.polyToF gg ∣ ML'.polyToF common :=
          hcomm_spec.2.2.2.1 _ hbez.2.2.2.2.1 hbez.2.2.2.2.2.1
        have hcomm_dvd_gg : ML'.polyToF common ∣ ML'.polyToF gg := by
          rw [← hbez.2.2.2.1]
          exact dvd_add (dvd_mul_of_dvd_right hcomm_spec.2.1 _) (dvd_mul_of_dvd_right hcomm_spec.2.2.1 _)
        obtain ⟨w, hw⟩ := Polynomial.map_dvd ψ.toRingHom hcomm_dvd_gg
        have hgg0 : ((ML'.polyToF gg).map ψ.toRingHom).eval r₀ = 0 := by
          rw [← hbez.2.2.2.1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hmOfX_toF,
            Polynomial.map_map, hψ_comp, (Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₀,
            hr₀_gOfX, mul_zero, mul_zero, add_zero]
        have hcomm_dvd_gg' := hcomm_spec.2.2.2.1 _ hbez.2.2.2.2.1 hbez.2.2.2.2.2.1
        obtain ⟨w2, hw2⟩ := Polynomial.map_dvd ψ.toRingHom hcomm_dvd_gg'
        have hassoc : Associated (ML'.polyToF common) (ML'.polyToF gg) :=
          associated_of_dvd_dvd hcomm_dvd_gg hcomm_dvd_gg'
        obtain ⟨u0, hu0⟩ := hassoc
        have hu0_ne : ((u0 : Polynomial (AdjoinRoot (M.polyToF m'))).map ψ.toRingHom).eval r₀ ≠ 0 := by
          obtain ⟨c, hc_ne, hc_eq⟩ := Polynomial.isUnit_iff.mp u0.isUnit
          rw [← hc_eq, Polynomial.map_C, Polynomial.eval_C]
          exact map_ne_zero_of_mem_nonZeroDivisors ψ.toRingHom ψ.injective
            (mem_nonZeroDivisors_iff_ne_zero.mpr hc_ne.ne_zero)
        have hmul0 : ((ML'.polyToF common).map ψ.toRingHom).eval r₀ *
            ((u0 : Polynomial (AdjoinRoot (M.polyToF m'))).map ψ.toRingHom).eval r₀ = 0 := by
          rw [← Polynomial.eval_mul, ← Polynomial.map_mul, hu0]; exact hgg0
        exact (mul_eq_zero.mp hmul0).resolve_right hu0_ne
      refine Multiset.eq_of_le_of_card_le ?_ ?_
      · refine (Multiset.le_iff_subset hcomm_nd).mpr fun r hr => ?_
        rw [Multiset.mem_singleton]
        by_contra hr_ne
        have hr_mem : r ∈ ((M.polyToF m).map ι).roots :=
          Multiset.mem_of_le (Polynomial.roots.le_of_dvd (hm_mon.map ι).ne_zero hcomm_div_m) hr
        have hr_m : (M.polyToF m).eval₂ (ψ.toRingHom.comp (AdjoinRoot.of (M.polyToF m'))) r = 0 := by
          rw [hψ_comp, ← Polynomial.eval_map]
          exact (Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr_mem
        have hr_g : ((ML'.polyToF gOfX).map ψ.toRingHom).eval r = 0 := by
          obtain ⟨w, hw⟩ := Polynomial.map_dvd ψ.toRingHom hcomm_spec.2.2.1
          rw [hw, Polynomial.eval_mul, (Polynomial.mem_roots (hcomm_mon.map _).ne_zero).mp hr, zero_mul]
        rw [hgOfX_eval Ω ψ.toRingHom r hr_m] at hr_g
        have hlift_eq : AdjoinRoot.lift (ψ.toRingHom.comp (AdjoinRoot.of (M.polyToF m'))) r hr_m =
            liftRoot ι (M.polyToF m) r ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr_mem) := by
          apply AdjoinRoot.ringHom_ext
          · ext c
            simp only [RingHom.comp_apply, AdjoinRoot.lift_of, liftRoot_of]
            exact congr_arg (fun f : F →+* Ω => f c) hψ_comp
          · simp [liftRoot_root]
        have hψ_s' : ψ.toRingHom (AdjoinRoot.of (M.polyToF m') (M.toF s)) = ι (M.toF s) := ψ.commutes _
        rw [hlift_eq, hψ_s'] at hr_g
        have hnorm_nd : (algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaElem K m s g))).roots.Nodup := by
          rw [← hm'_spec.2.2 ι]; exact Polynomial.nodup_roots hm'_sep.map
        -- Since `r ≠ r₀`, `{r₀, r} ≤ (m.map ι).roots`, so `ψ (root m')` has multiplicity ≥ 2 in `algPolyNorm`!
        have h2le : ({⟨r₀, hr₀⟩, ⟨r, hr_mem⟩} : Multiset {x // x ∈ ((M.polyToF m).map ι).roots}) ≤
            ((M.polyToF m).map ι).roots.attach := by
          rw [Multiset.le_iff_subset (by simp [Subtype.ext_iff, Ne.symm hr_ne])]
          intro x _; exact Multiset.mem_attach _ _
        obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp h2le
        have hfac_nrm : algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaElem K m s g)) =
            ((ME.polyToF (shiftByAlphaElem K m s g)).map
              (liftRoot ι (M.polyToF m) r₀ ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₀))) *
            ((ME.polyToF (shiftByAlphaElem K m s g)).map
              (liftRoot ι (M.polyToF m) r ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr_mem))) *
            (rest.map fun x => (ME.polyToF (shiftByAlphaElem K m s g)).map
              (liftRoot ι (M.polyToF m) x.1 ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp x.2))).prod := by
          unfold algPolyNorm
          rw [hrest, Multiset.map_add, Multiset.prod_add]
          simp [mul_assoc]
        have hne_all : algPolyNorm ι (M.polyToF m) (ME.polyToF (shiftByAlphaElem K m s g)) ≠ 0 := by
          rw [← hm'_spec.2.2 ι]; exact (hm'_spec.2.1.map ι).ne_zero
        rw [hfac_nrm] at hnorm_nd hne_all
        have hne12 := left_ne_zero_of_mul hne_all
        rw [Polynomial.roots_mul hne_all, Polynomial.roots_mul hne12, Multiset.nodup_add,
          Multiset.nodup_add] at hnorm_nd
        have hmem1 : ψ (AdjoinRoot.root (M.polyToF m')) ∈
            ((ME.polyToF (shiftByAlphaElem K m s g)).map
              (liftRoot ι (M.polyToF m) r₀ ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr₀))).roots :=
          (Polynomial.mem_roots (left_ne_zero_of_mul hne12)).mpr hp0
        have hmem2 : ψ (AdjoinRoot.root (M.polyToF m')) ∈
            ((ME.polyToF (shiftByAlphaElem K m s g)).map
              (liftRoot ι (M.polyToF m) r ((Polynomial.mem_roots (hm_mon.map ι).ne_zero).mp hr_mem))).roots :=
          (Polynomial.mem_roots (right_ne_zero_of_mul hne12)).mpr (by
            rw [Polynomial.IsRoot.def, hshift.2, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, map_mul, liftRoot_of, liftRoot_root]
            exact hr_g)
        exact Multiset.disjoint_left.mp hnorm_nd.1.2.2 hmem1 hmem2
      · rw [Multiset.card_singleton]
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨r₀, hr₀_mem⟩
    have hcomm_deg1 : (ML'.polyToF common).natDegree = 1 := by
      have hsp : ((ML'.polyToF common).map ψ.toRingHom).Splits := IsAlgClosed.splits _
      have h1 := Polynomial.Splits.natDegree_eq_card_roots hsp
      rw [hcomm_mon.natDegree_map, hcomm_roots_eq, Multiset.card_singleton] at h1
      exact h1
    set θInL' := (extField K m').neg (polyCoeff (extField K m') common 0)
    set βInL' := (extField K m').sub (polyX K)
      ((extField K m').mul (polyC K s) θInL')
    have hθ_v : ML'.valid θInL' := ML'.valid_neg (polyValid_polyCoeff ML' hcomm_spec.1 0)
    have hβ_v : ML'.valid βInL' :=
      ML'.valid_sub (extValid_polyX M hm'_spec.1 hm'_deg)
        (ML'.valid_mul (extValid_polyC M hm'_spec.1 hs_v) hθ_v)
    have hcomm_eq : ML'.polyToF common = Polynomial.X - Polynomial.C (ML'.toF θInL') := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hcomm_deg1)
      have hc1 : (ML'.polyToF common).coeff 1 = 1 := hcomm_deg1 ▸ hcomm_mon.leadingCoeff
      have hc0 : (ML'.polyToF common).coeff 0 = -ML'.toF θInL' := by
        rw [ML'.toF_neg (polyValid_polyCoeff ML' hcomm_spec.1 0), polyToF_coeff_val ML' 0, neg_neg]
      rw [hc1, hc0, map_one, one_mul, map_neg, ← sub_eq_add_neg] at h1
      exact h1
    have hθ_root_m : (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m')) (ML'.toF θInL') = 0 := by
      rw [← Polynomial.eval_map, ← hmOfX_toF]
      obtain ⟨w, hw⟩ := hcomm_spec.2.1
      rw [hw, hcomm_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul]
    have hβ_toF : ML'.toF βInL' =
        AdjoinRoot.root (M.polyToF m') - AdjoinRoot.of (M.polyToF m') (M.toF s) * ML'.toF θInL' := by
      rw [ML'.toF_sub (extValid_polyX M hm'_spec.1 hm'_deg)
          (ML'.valid_mul (extValid_polyC M hm'_spec.1 hs_v) hθ_v),
        ML'.toF_mul (extValid_polyC M hm'_spec.1 hs_v) hθ_v]
      have h1 : ML'.toF (polyX K) = AdjoinRoot.root (M.polyToF m') := by
        change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyX K)) = _
        rw [M.polyToF_X, AdjoinRoot.mk_X]
      have h2 : ML'.toF (polyC K s) = AdjoinRoot.of (M.polyToF m') (M.toF s) := by
        change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyC K s)) = _
        rw [M.polyToF_C hs_v, AdjoinRoot.mk_C]
      rw [h1, h2]
    refine ⟨hm'_spec.1, hm'_irred, hm'_spec.2.1, hm'_sep, hθ_v, hβ_v, hθ_root_m, ?_, ?_⟩
    · have hgOfX_zero : (ML'.polyToF gOfX).eval (ML'.toF θInL') = 0 := by
        obtain ⟨w, hw⟩ := hcomm_spec.2.2.1
        rw [hw, hcomm_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul]
      have h1 := hgOfX_eval (AdjoinRoot (M.polyToF m')) (RingHom.id _) (ML'.toF θInL') hθ_root_m
      rw [Polynomial.map_id, hgOfX_zero] at h1
      rw [hβ_toF]
      exact h1.symm
    · have hrt_eq : AdjoinRoot.root (M.polyToF m') =
          ML'.toF βInL' + AdjoinRoot.of (M.polyToF m') (M.toF s) * ML'.toF θInL' := by
        rw [hβ_toF]; ring
      rw [hrt_eq]
      exact add_mem (Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (mul_mem (Subring.subset_closure (Or.inl ⟨M.toF s, rfl⟩))
          (Subring.subset_closure (Or.inr (Set.mem_insert _ _))))

/-! ## Section 6: `splittingFieldList_spec` -/

private lemma monic_list_prod {R : Type*} [CommRing R] :
    ∀ l : List (Polynomial R), (∀ p ∈ l, p.Monic) → l.prod.Monic
  | [], _ => Polynomial.monic_one
  | p :: ps, h => (h p List.mem_cons_self).mul (monic_list_prod ps (fun q hq => h q (List.mem_cons_of_mem p hq)))

lemma splitLoopListFuel_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (factorK : Poly α → List (Poly α))
    (hfac : IsSepFactorizer M factorK)
    (shiftsGen : Nat → List α)
    (hsh_v : ∀ N, ∀ s ∈ shiftsGen N, M.valid s)
    (hsh_nd : ∀ N, ((shiftsGen N).map M.toF).Nodup)
    (hsh_len : ∀ N, (shiftsGen N).length = N) :
    ∀ (fuel : Nat) (m : Poly α) (hm_v : M.PolyValid m)
      (_ : Fact (Irreducible (M.polyToF m))) (hm_mon : (M.polyToF m).Monic)
      (hm_sep : (M.polyToF m).Separable)
      (f : Poly (Poly α)) (hf_v : (M.extFieldModel m hm_v).PolyValid f)
      (hf_mon : ((M.extFieldModel m hm_v).polyToF f).Monic)
      (hf_sep : ((M.extFieldModel m hm_v).polyToF f).Separable)
      (foundRoots : List (Poly α))
      (hfr_v : ∀ r ∈ foundRoots, (M.extFieldModel m hm_v).valid r)
      (hfr_nd : (foundRoots.map (M.extFieldModel m hm_v).toF).Nodup)
      (hfr_disj : ∀ r ∈ foundRoots, ((M.extFieldModel m hm_v).polyToF f).eval
        ((M.extFieldModel m hm_v).toF r) ≠ 0)
      (hfr_gen : AdjoinRoot.root (M.polyToF m) ∈
        Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m)) ∪
          {x | x ∈ foundRoots.map (M.extFieldModel m hm_v).toF}))
      (hfuel : ((M.extFieldModel m hm_v).polyToF f).natDegree < fuel),
      let (m', roots') := splitLoopListFuel K factorK shiftsGen fuel m f foundRoots
      ∃ (hm'_v : M.PolyValid m') (hm'_irred : Irreducible (M.polyToF m')),
        haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
        let ML' := M.extFieldModel m' hm'_v
        (M.polyToF m').Monic ∧
        (M.polyToF m').Separable ∧
        (∀ r ∈ roots', ML'.valid r) ∧
        (roots'.map ML'.toF).Nodup ∧
        AdjoinRoot.root (M.polyToF m') ∈
          Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m')) ∪
            {x | x ∈ roots'.map ML'.toF}) ∧
        ∃ (emb : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m')),
          emb.comp (AdjoinRoot.of (M.polyToF m)) = AdjoinRoot.of (M.polyToF m') ∧
          ((M.extFieldModel m hm_v).polyToF f).map emb *
            (foundRoots.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m'))) -
              Polynomial.C (emb ((M.extFieldModel m hm_v).toF r))).prod =
            (roots'.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m'))) -
              Polynomial.C (ML'.toF r)).prod := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
      intro m hm_v hm_fact hm_mon hm_sep f hf_v hf_mon hf_sep foundRoots hfr_v hfr_nd hfr_disj hfr_gen hfuel
      let ME := M.extFieldModel m hm_v
      generalize hloop_res : splitLoopListFuel K factorK shiftsGen (fuel + 1) m f foundRoots = loopRes
      rcases loopRes with ⟨m_out, roots_out⟩
      dsimp only
      unfold splitLoopListFuel at hloop_res
      dsimp only at hloop_res
      set dm := polyDeg K m
      set df := polyDeg (extField K m) f
      have hdm : dm = (M.polyToF m).natDegree := (M.polyToF_natDegree hm_v).symm
      have hdf : df = (ME.polyToF f).natDegree := (ME.polyToF_natDegree hf_v).symm
      set shifts := shiftsGen (dm * dm * df * df + 4)
      have hfac_ext := factorPolyExtList_spec M factorK hfac hm_v hm_mon hm_sep
        (hsh_v (dm * dm * df * df + 4)) (hsh_nd (dm * dm * df * df + 4)) hf_v hf_mon.ne_zero hf_sep
        (by dsimp only [ME] at hdf; rw [hsh_len, hdm, hdf]; omega)
      set factors := factorPolyExtList K factorK m shifts f
      have hfac_prod : (factors.map ME.polyToF).prod = ME.polyToF f := by
        rw [hfac_ext.2, (polySqfreePart_eq_monic_of_separable ME hf_v hf_mon.ne_zero hf_sep).2,
          hf_mon.leadingCoeff, inv_one, map_one, one_mul]
      rcases hpart : factors.partition (fun g => polyDeg (extField K m) g == 1) with ⟨lins, nonlins⟩
      rw [hpart] at hloop_res
      dsimp only at hloop_res
      have hpart_eq := List.partition_eq_filter_filter (p := fun g => polyDeg (extField K m) g == 1) (l := factors)
      rw [hpart] at hpart_eq
      have hlins_eq : lins = factors.filter (fun g => polyDeg (extField K m) g == 1) := (Prod.mk.inj hpart_eq).1
      have hnonlins_eq : nonlins = factors.filter (fun g => !(polyDeg (extField K m) g == 1)) := (Prod.mk.inj hpart_eq).2
      have hperm : factors.Perm (lins ++ nonlins) := by
        rw [hlins_eq, hnonlins_eq]
        have hfp : ∀ (l : List (Poly (Poly α))) (p : Poly (Poly α) → Bool),
            l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
          intro l p; induction l with
          | nil => simp
          | cons a as iha =>
              by_cases hp : p a = true
              · simp [hp]; exact iha
              · simp [hp]; exact (iha.cons a).trans List.perm_middle.symm
        exact hfp factors (fun g => polyDeg (extField K m) g == 1)
      have hprod_split : (lins.map ME.polyToF).prod * (nonlins.map ME.polyToF).prod = ME.polyToF f := by
        rw [← List.prod_append, ← List.map_append, (hperm.map ME.polyToF).symm.prod_eq, hfac_prod]
      set newRoots := lins.map fun g => (extField K m).neg (polyCoeff (extField K m) g 0)
      have hlins_toF : ∀ g ∈ lins,
          ME.PolyValid g ∧ (ME.polyToF g).Monic ∧ (ME.polyToF g).natDegree = 1 ∧
          ME.polyToF g = Polynomial.X - Polynomial.C (ME.toF ((extField K m).neg (polyCoeff (extField K m) g 0))) := by
        intro g hg
        have hg_mem : g ∈ factors := hperm.symm.subset (List.mem_append_left _ hg)
        have hgv := (hfac_ext.1 g hg_mem).1
        have hgmon := (hfac_ext.1 g hg_mem).2.1
        have hgd : (ME.polyToF g).natDegree = 1 := by
          rw [hlins_eq] at hg
          have h1 := beq_iff_eq.mp (List.mem_filter.mp hg).2
          rwa [← ME.polyToF_natDegree hgv] at h1
        refine ⟨hgv, hgmon, hgd, ?_⟩
        have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hgd)
        have hc1 : (ME.polyToF g).coeff 1 = 1 := hgd ▸ hgmon.leadingCoeff
        have hc0 : (ME.polyToF g).coeff 0 = -ME.toF ((extField K m).neg (polyCoeff (extField K m) g 0)) := by
          rw [ME.toF_neg (polyValid_polyCoeff ME hgv 0), polyToF_coeff_val ME 0, neg_neg]
        rw [hc1, hc0, map_one, one_mul, map_neg, ← sub_eq_add_neg] at h1
        exact h1
      have hlins_prod : (lins.map ME.polyToF).prod =
          (newRoots.map fun r => Polynomial.X - Polynomial.C (ME.toF r)).prod := by
        rw [List.map_map]
        congr 1; apply List.map_congr_left
        intro g hg; exact (hlins_toF g hg).2.2.2
      have hnew_v : ∀ r ∈ newRoots, ME.valid r := by
        intro r hr; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
        exact ME.valid_neg (polyValid_polyCoeff ME (hlins_toF g hg).1 0)
      have hall_v : ∀ r ∈ foundRoots ++ newRoots, ME.valid r := by
        intro r hr; rcases List.mem_append.mp hr with h | h
        · exact hfr_v r h
        · exact hnew_v r h
      have hnew_nd : (newRoots.map ME.toF).Nodup := by
        have hlins_sep : (lins.map ME.polyToF).prod.Separable := by
          rw [← hprod_split] at hf_sep; exact Polynomial.Separable.of_mul_left hf_sep
        rw [hlins_prod] at hlins_sep
        have haux : ∀ l : List (AdjoinRoot (M.polyToF m)),
            (l.map fun r => Polynomial.X - Polynomial.C r).prod.Separable → l.Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a as iha =>
              intro hsp; rw [List.map_cons, List.prod_cons] at hsp
              rw [List.nodup_cons]
              refine ⟨fun ha => ?_, iha (Polynomial.Separable.of_mul_right hsp)⟩
              have hdvd : Polynomial.X - Polynomial.C a ∣
                  (as.map fun r => Polynomial.X - Polynomial.C r).prod :=
                List.dvd_prod (List.mem_map_of_mem ha)
              have hcop := isCoprime_of_separable_mul hsp
              have hu : IsUnit (Polynomial.X - Polynomial.C a) := isUnit_of_dvd_one (by
                obtain ⟨u, v, huv⟩ := hcop; rw [← huv]
                exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) u) (dvd_mul_of_dvd_right hdvd v))
              exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
        have hlins_sep' : ((newRoots.map ME.toF).map fun r => Polynomial.X - Polynomial.C r).prod.Separable := by
          rw [List.map_map]; exact hlins_sep
        exact haux (newRoots.map ME.toF) hlins_sep'
      have hall_nd : ((foundRoots ++ newRoots).map ME.toF).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hfr_nd, hnew_nd, fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        obtain ⟨r', hr', heq⟩ := List.mem_map.mp hb
        have hzero : (ME.polyToF f).eval (ME.toF r) = 0 := by
          rw [← hprod_split, hlins_prod, Polynomial.eval_mul]
          obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hr'
            (f := fun x => Polynomial.X - Polynomial.C (ME.toF x)))
          rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            heq, sub_self, zero_mul, zero_mul]
        exact hfr_disj r hr hzero
      cases nonlins with
      | nil =>
          dsimp only at hloop_res
          rcases Prod.mk.inj hloop_res with ⟨rfl, rfl⟩
          have hnon1 : (ME.polyToF f) = (newRoots.map fun r => Polynomial.X - Polynomial.C (ME.toF r)).prod := by
            rw [← hprod_split, hlins_prod, List.map_nil, List.prod_nil, mul_one]
          refine ⟨hm_v, hm_fact.out, hm_mon, hm_sep, hall_v, hall_nd, ?_, RingHom.id _, RingHom.id_comp _, ?_⟩
          · refine Subring.closure_mono ?_ hfr_gen
            intro x hx; rcases hx with h | h
            · exact Or.inl h
            · exact Or.inr (by rw [List.map_append]; exact List.mem_append_left _ h)
          · rw [Polynomial.map_id, hnon1, List.map_append, List.prod_append, mul_comm]; rfl
      | cons g rest =>
          dsimp only at hloop_res
          have hg_mem : g ∈ factors := hperm.symm.subset (List.mem_append_right _ List.mem_cons_self)
          have hrest_mem : ∀ h ∈ rest, h ∈ factors := fun h hh =>
            hperm.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem g hh))
          obtain ⟨hg_v, hg_mon, hg_irred⟩ := hfac_ext.1 g hg_mem
          have hnon_sep : (ME.polyToF g * (rest.map ME.polyToF).prod).Separable := by
            rw [← hprod_split, List.map_cons, List.prod_cons] at hf_sep
            exact Polynomial.Separable.of_mul_right hf_sep
          have hg_sep : (ME.polyToF g).Separable := Polynomial.Separable.of_mul_left hnon_sep
          set dg := polyDeg (extField K m) g
          have hdg : dg = (ME.polyToF g).natDegree := (ME.polyToF_natDegree hg_v).symm
          have hg_deg_gt1 : 1 < (ME.polyToF g).natDegree := by
            have hg_pos : 0 < (ME.polyToF g).natDegree := irred_natDegree_pos hg_irred
            have hg_ne1 : polyDeg (extField K m) g ≠ 1 := by
              have hmem_nl : g ∈ factors.filter (fun g => !(polyDeg (extField K m) g == 1)) := by
                rw [← hnonlins_eq]; exact List.mem_cons_self
              have hfilt := (List.mem_filter.mp hmem_nl).2
              intro heq; simp [heq] at hfilt
            rw [ME.polyToF_natDegree hg_v] at hg_pos ⊢; omega
          set shiftsP := shiftsGen (dm * dg * dm * dg + 4)
          have hprim := adjoinRootPrimList_spec M hm_v hm_mon hm_sep hg_v hg_mon hg_irred hg_sep hg_deg_gt1
            (hsh_v (dm * dg * dm * dg + 4)) (hsh_nd (dm * dg * dm * dg + 4))
            (by rw [hsh_len, hdm, hdg]; nlinarith)
          rcases hprim_eq : adjoinRootPrimList K m g shiftsP with ⟨m', θInL', βInL'⟩
          rw [hprim_eq] at hprim hloop_res
          dsimp only at hprim hloop_res
          obtain ⟨hm'_v, hm'_irred, hm'_mon, hm'_sep, hθ_v, hβ_v, hθ_root, hβ_root, hrt'_gen⟩ := hprim
          haveI : Fact (Irreducible (M.polyToF m')) := ⟨hm'_irred⟩
          let ML' := M.extFieldModel m' hm'_v
          let emb₁ : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m') :=
            AdjoinRoot.lift (AdjoinRoot.of (M.polyToF m')) (ML'.toF θInL') hθ_root
          have hemb₁_of : emb₁.comp (AdjoinRoot.of (M.polyToF m)) = AdjoinRoot.of (M.polyToF m') := by
            ext c; exact AdjoinRoot.lift_of hθ_root
          -- `liftEl p` models `emb₁ (ME.toF p)`:
          let liftEl (p : Poly α) : Poly α := polyMod K (polyComp K p θInL') m'
          have hliftEl_v : ∀ p, ME.valid p → ML'.valid (liftEl p) := fun p hp =>
            extValid_polyMod M hm'_v (M.polyValid_comp hp.1 hθ_v.1)
          have hliftEl_toF : ∀ p, ME.valid p → ML'.toF (liftEl p) = emb₁ (ME.toF p) := by
            intro p hp
            change AdjoinRoot.mk (M.polyToF m') (M.polyToF (polyMod K (polyComp K p θInL') m')) =
              emb₁ (AdjoinRoot.mk (M.polyToF m) (M.polyToF p))
            rw [adjoinRoot_mk_polyMod M (M.polyValid_comp hp.1 hθ_v.1) hm'_v hm'_mon.ne_zero,
              M.polyToF_comp hp.1 hθ_v.1]
            have hL : AdjoinRoot.mk (M.polyToF m') ((M.polyToF p).comp (M.polyToF θInL')) =
                (M.polyToF p).eval₂ (AdjoinRoot.of (M.polyToF m')) (ML'.toF θInL') := by
              rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq,
                Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
              rfl
            have hR : emb₁ (AdjoinRoot.mk (M.polyToF m) (M.polyToF p)) =
                (M.polyToF p).eval₂ (AdjoinRoot.of (M.polyToF m')) (ML'.toF θInL') := by
              rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq,
                Polynomial.hom_eval₂, hemb₁_of, AdjoinRoot.lift_root hθ_root]
            exact hL.trans hR.symm
          let liftP (h : Poly (Poly α)) : Poly (Poly α) := h.map liftEl
          have hliftP_v : ∀ h, ME.PolyValid h → ML'.PolyValid (liftP h) := fun h hh x hx => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hliftEl_v p (hh p hp)
          have hliftP_toF : ∀ h, ME.PolyValid h → ML'.polyToF (liftP h) = (ME.polyToF h).map emb₁ := by
            intro h hh; induction h with
            | nil => simp [liftP, CompFieldModel.polyToF]
            | cons p ps ihp =>
                simp only [liftP, List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                  Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
                rw [hliftEl_toF p (hh p List.mem_cons_self),
                  ihp (fun x hx => hh x (List.mem_cons_of_mem p hx))]
          -- `gQuot = gL' / (Y - βInL')`:
          set linβ : Poly (Poly α) := [(extField K m').neg βInL', (extField K m').one]
          have hlinβ_v : ML'.PolyValid linβ := by
            intro c hc; simp only [linβ, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ML'.valid_neg hβ_v
            · exact ML'.valid_one
          have hlinβ_toF : ML'.polyToF linβ = Polynomial.X - Polynomial.C (ML'.toF βInL') := by
            simp only [linβ, CompFieldModel.polyToF_cons, CompFieldModel.polyToF, List.foldr_nil,
              ML'.toF_neg hβ_v, ML'.toF_one, map_one, mul_zero, add_zero, mul_one, map_neg]
            ring
          have hlinβ_dvd : ML'.polyToF linβ ∣ ML'.polyToF (liftP g) := by
            rw [hlinβ_toF, hliftP_toF g hg_v, Polynomial.dvd_iff_isRoot]
            exact hβ_root
          have hgQuot_spec := ML'.polyDiv_exact (hliftP_v g hg_v) hlinβ_v
            (by rw [hlinβ_toF]; exact (Polynomial.monic_X_sub_C _).ne_zero) hlinβ_dvd
          set gQuot := polyDiv (extField K m') (liftP g) linβ
          have hgQuot_mul : (Polynomial.X - Polynomial.C (ML'.toF βInL')) * ML'.polyToF gQuot =
              (ME.polyToF g).map emb₁ := by
            rw [← hlinβ_toF, ← hliftP_toF g hg_v]; exact hgQuot_spec.2.symm
          -- `restProd` = `gQuot * ∏_{h ∈ rest} liftP h`:
          set restProd := rest.foldl (fun acc h => polyMul (extField K m') acc (liftP h)) gQuot
          have hrestProd_spec : ML'.PolyValid restProd ∧
              ML'.polyToF restProd = ML'.polyToF gQuot * ((rest.map ME.polyToF).prod).map emb₁ := by
            have hfold : ∀ (l : List (Poly (Poly α))) (acc : Poly (Poly α)),
                ML'.PolyValid acc → (∀ h ∈ l, ME.PolyValid h) →
                ML'.PolyValid (l.foldl (fun a h => polyMul (extField K m') a (liftP h)) acc) ∧
                ML'.polyToF (l.foldl (fun a h => polyMul (extField K m') a (liftP h)) acc) =
                  ML'.polyToF acc * ((l.map ME.polyToF).prod).map emb₁ := by
              intro l; induction l with
              | nil => intro acc hacc _; simp [hacc]
              | cons h hs ihh =>
                  intro acc hacc hl
                  have hh_v := hl h List.mem_cons_self
                  have hmul_v := ML'.polyValid_mul hacc (hliftP_v h hh_v)
                  obtain ⟨hv, htoF⟩ := ihh _ hmul_v (fun x hx => hl x (List.mem_cons_of_mem h hx))
                  refine ⟨hv, ?_⟩
                  rw [List.foldl_cons, htoF, ML'.polyToF_mul hacc (hliftP_v h hh_v), hliftP_toF h hh_v,
                    List.map_cons, List.prod_cons, Polynomial.map_mul, mul_assoc]
            exact hfold rest gQuot hgQuot_spec.1 (fun h hh => (hfac_ext.1 h (hrest_mem h hh)).1)
          have hnon_eq_L' : (Polynomial.X - Polynomial.C (ML'.toF βInL')) * ML'.polyToF restProd =
              (ME.polyToF g * (rest.map ME.polyToF).prod).map emb₁ := by
            rw [hrestProd_spec.2, ← mul_assoc, hgQuot_mul, Polynomial.map_mul]
          have hnon_mon_L' : ((ME.polyToF g * (rest.map ME.polyToF).prod).map emb₁).Monic := by
            have hrest_mon : (rest.map ME.polyToF).prod.Monic :=
              monic_list_prod _ fun p hp => by
                obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp; exact (hfac_ext.1 h (hrest_mem h hh)).2.1
            exact (hg_mon.mul hrest_mon).map emb₁
          have hrestProd_mon : (ML'.polyToF restProd).Monic := by
            have h1 := hnon_mon_L'
            rw [← hnon_eq_L'] at h1
            exact (Polynomial.monic_X_sub_C _).of_mul_monic_left h1
          have hrestProd_sep : (ML'.polyToF restProd).Separable := by
            have h1 : ((ME.polyToF g * (rest.map ME.polyToF).prod).map emb₁).Separable := hnon_sep.map
            rw [← hnon_eq_L'] at h1
            exact Polynomial.Separable.of_mul_right h1
          have hrestProd_deg : (ML'.polyToF restProd).natDegree < fuel := by
            have h1 : (ML'.polyToF restProd).natDegree + 1 =
                (ME.polyToF g * (rest.map ME.polyToF).prod).natDegree := by
              have h := congr_arg Polynomial.natDegree hnon_eq_L'
              rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hrestProd_mon.ne_zero,
                Polynomial.natDegree_X_sub_C, add_comm,
                Polynomial.natDegree_map_eq_of_injective emb₁.injective] at h
              exact h
            have h2 : (ME.polyToF g * (rest.map ME.polyToF).prod).natDegree ≤ (ME.polyToF f).natDegree := by
              rw [← hprod_split, List.map_cons, List.prod_cons]
              have hlins_mon : (lins.map ME.polyToF).prod.Monic :=
                monic_list_prod _ fun p hp => by
                  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact (hlins_toF q hq).2.1
              have hnon_mon : (ME.polyToF g * (rest.map ME.polyToF).prod).Monic := by
                have hrest_mon : (rest.map ME.polyToF).prod.Monic :=
                  monic_list_prod _ fun p hp => by
                    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp; exact (hfac_ext.1 h (hrest_mem h hh)).2.1
                exact hg_mon.mul hrest_mon
              rw [Polynomial.natDegree_mul hlins_mon.ne_zero hnon_mon.ne_zero]; omega
            dsimp only [ME] at h1 h2
            omega
          set liftedRoots := βInL' :: (foundRoots ++ newRoots).map liftEl
          have hlifted_v : ∀ r ∈ liftedRoots, ML'.valid r := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hβ_v
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'; exact hliftEl_v p (hall_v p hp)
          have hlifted_map_eq : ((foundRoots ++ newRoots).map liftEl).map ML'.toF =
              ((foundRoots ++ newRoots).map ME.toF).map emb₁ := by
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            intro p hp; exact hliftEl_toF p (hall_v p hp)
          have hβ_not_in : ML'.toF βInL' ∉ ((foundRoots ++ newRoots).map ME.toF).map emb₁ := by
            intro hmem
            obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            rcases List.mem_append.mp hr with hr_fr | hr_new
            · -- `emb₁ (ME.toF r) = βInL'` is a root of `g.map emb₁`, hence of `f.map emb₁`, contradicting `hfr_disj`!
              have h0 : ((ME.polyToF g).map emb₁).eval (emb₁ (ME.toF r)) = 0 := heq ▸ hβ_root
              have h1 := Polynomial.hom_eval₂ (ME.polyToF g) (RingHom.id _) emb₁ (ME.toF r)
              rw [RingHom.comp_id, Polynomial.eval₂_id, ← Polynomial.eval_map] at h1
              rw [← h1] at h0
              have hg0 : (ME.polyToF g).eval (ME.toF r) = 0 := emb₁.injective (h0.trans (map_zero _).symm)
              have hf0 : (ME.polyToF f).eval (ME.toF r) = 0 := by
                rw [← hprod_split, List.map_cons, List.prod_cons, Polynomial.eval_mul,
                  Polynomial.eval_mul, hg0, zero_mul, mul_zero]
              exact hfr_disj r hr_fr hf0
            · -- `emb₁ (ME.toF r)` is a root of BOTH `lins` and `g`, contradicting `hf_sep`!
              have h0 : ((ME.polyToF g).map emb₁).eval (emb₁ (ME.toF r)) = 0 := heq ▸ hβ_root
              have h1 := Polynomial.hom_eval₂ (ME.polyToF g) (RingHom.id _) emb₁ (ME.toF r)
              rw [RingHom.comp_id, Polynomial.eval₂_id, ← Polynomial.eval_map] at h1
              rw [← h1] at h0
              have hg0 : (ME.polyToF g).eval (ME.toF r) = 0 := emb₁.injective (h0.trans (map_zero _).symm)
              have hl0 : (lins.map ME.polyToF).prod.eval (ME.toF r) = 0 := by
                rw [hlins_prod]
                obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hr_new
                  (f := fun y => Polynomial.X - Polynomial.C (ME.toF y)))
                rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C, sub_self, zero_mul]
              rw [← hprod_split, List.map_cons, List.prod_cons] at hf_sep
              have hcop := isCoprime_of_separable_mul hf_sep
              have hd1 : Polynomial.X - Polynomial.C (ME.toF r) ∣ (lins.map ME.polyToF).prod :=
                Polynomial.dvd_iff_isRoot.mpr hl0
              have hd2 : Polynomial.X - Polynomial.C (ME.toF r) ∣ ME.polyToF g * (rest.map ME.polyToF).prod :=
                dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr hg0) _
              obtain ⟨u, v, huv⟩ := hcop
              have hu : IsUnit (Polynomial.X - Polynomial.C (ME.toF r)) := isUnit_of_dvd_one (by
                rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hd1 u) (dvd_mul_of_dvd_right hd2 v))
              exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
          have hlifted_nd : (liftedRoots.map ML'.toF).Nodup := by
            rw [List.map_cons, List.nodup_cons, hlifted_map_eq]
            exact ⟨hβ_not_in, hall_nd.map emb₁.injective⟩
          have hlifted_disj : ∀ r ∈ liftedRoots, (ML'.polyToF restProd).eval (ML'.toF r) ≠ 0 := by
            intro r hr hzero
            rcases List.mem_cons.mp hr with hr_eq | hr'
            · -- `βInL'` is a double root of `(g * rest).map emb₁`, contradicting `hnon_sep`!
              rw [hr_eq] at hzero
              have hsep' : ((Polynomial.X - Polynomial.C (ML'.toF βInL')) * ML'.polyToF restProd).Separable := by
                rw [hnon_eq_L']; exact hnon_sep.map
              have hcop := isCoprime_of_separable_mul hsep'
              have hd2 : Polynomial.X - Polynomial.C (ML'.toF βInL') ∣ ML'.polyToF restProd :=
                Polynomial.dvd_iff_isRoot.mpr hzero
              obtain ⟨u, v, huv⟩ := hcop
              have hu : IsUnit (Polynomial.X - Polynomial.C (ML'.toF βInL')) := isUnit_of_dvd_one (by
                rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) u) (dvd_mul_of_dvd_right hd2 v))
              exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
              rw [hliftEl_toF p (hall_v p hp)] at hzero
              have hnon0 : ((ME.polyToF g * (rest.map ME.polyToF).prod).map emb₁).eval (emb₁ (ME.toF p)) = 0 := by
                rw [← hnon_eq_L', Polynomial.eval_mul, hzero, mul_zero]
              have h1 := Polynomial.hom_eval₂ (ME.polyToF g * (rest.map ME.polyToF).prod) (RingHom.id _) emb₁ (ME.toF p)
              rw [RingHom.comp_id, Polynomial.eval₂_id, ← Polynomial.eval_map] at h1
              rw [← h1] at hnon0
              have hnon0' : (ME.polyToF g * (rest.map ME.polyToF).prod).eval (ME.toF p) = 0 :=
                emb₁.injective (hnon0.trans (map_zero _).symm)
              rcases List.mem_append.mp hp with hp_fr | hp_new
              · have hf0 : (ME.polyToF f).eval (ME.toF p) = 0 := by
                  rw [← hprod_split, List.map_cons, List.prod_cons, Polynomial.eval_mul, hnon0', mul_zero]
                exact hfr_disj p hp_fr hf0
              · have hl0 : (lins.map ME.polyToF).prod.eval (ME.toF p) = 0 := by
                  rw [hlins_prod]
                  obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hp_new
                    (f := fun y => Polynomial.X - Polynomial.C (ME.toF y)))
                  rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                    Polynomial.eval_C, sub_self, zero_mul]
                rw [← hprod_split, List.map_cons, List.prod_cons] at hf_sep
                have hcop := isCoprime_of_separable_mul hf_sep
                obtain ⟨u, v, huv⟩ := hcop
                have hu : IsUnit (Polynomial.X - Polynomial.C (ME.toF p)) := isUnit_of_dvd_one (by
                  rw [← huv]
                  exact dvd_add (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hl0) u)
                    (dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hnon0') v))
                exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
          have hlifted_gen : AdjoinRoot.root (M.polyToF m') ∈
              Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m')) ∪
                {x | x ∈ liftedRoots.map ML'.toF}) := by
            -- First show `ML'.toF θInL' = emb₁ (root m)` is in the closure:
            have hθ_in : ML'.toF θInL' ∈ Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m')) ∪
                {x | x ∈ liftedRoots.map ML'.toF}) := by
              have h1 : emb₁ (AdjoinRoot.root (M.polyToF m)) = ML'.toF θInL' := AdjoinRoot.lift_root hθ_root
              rw [← h1]
              have hsub : Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m)) ∪
                  {x | x ∈ foundRoots.map ME.toF}) ≤
                  Subring.comap emb₁ (Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m')) ∪
                    {x | x ∈ liftedRoots.map ML'.toF})) := by
                refine Subring.closure_le.mpr ?_
                intro x hx
                rw [SetLike.mem_coe, Subring.mem_comap]
                rcases hx with ⟨c, rfl⟩ | hx_fr
                · exact Subring.subset_closure (Or.inl ⟨c, by rw [← RingHom.comp_apply, hemb₁_of]⟩)
                · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx_fr
                  refine Subring.subset_closure (Or.inr ?_)
                  rw [List.map_cons, hlifted_map_eq]
                  exact List.mem_cons_of_mem _ (List.mem_map_of_mem
                    (List.mem_map_of_mem (List.mem_append_left _ hr)))
              exact hsub hfr_gen
            have hβ_in : ML'.toF βInL' ∈ Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m')) ∪
                {x | x ∈ liftedRoots.map ML'.toF}) :=
              Subring.subset_closure (Or.inr (by simp [liftedRoots]))
            refine Subring.closure_le.mpr ?_ hrt'_gen
            intro x hx
            rcases hx with h | h
            · exact Subring.subset_closure (Or.inl h)
            · rcases h with rfl | rfl
              · exact hθ_in
              · exact hβ_in
          have hrec := ih m' hm'_v ⟨hm'_irred⟩ hm'_mon hm'_sep restProd hrestProd_spec.1 hrestProd_mon hrestProd_sep
            liftedRoots hlifted_v hlifted_nd hlifted_disj hlifted_gen hrestProd_deg
          rw [hloop_res] at hrec
          dsimp only at hrec
          obtain ⟨hm''_v, hm''_irred, hm''_mon, hm''_sep, hr''_v, hr''_nd, hrt''_gen, emb₂, hemb₂_of, hprod''⟩ := hrec
          haveI : Fact (Irreducible (M.polyToF m_out)) := ⟨hm''_irred⟩
          refine ⟨hm''_v, hm''_irred, hm''_mon, hm''_sep, hr''_v, hr''_nd, hrt''_gen, emb₂.comp emb₁, ?_, ?_⟩
          · rw [RingHom.comp_assoc, hemb₁_of, hemb₂_of]
          · -- Expand `hprod''` and match `(f.map (emb₂ ∘ emb₁)) * ∏_{foundRoots} (X - C ...)`:
            have hlifted_prod :
                (liftedRoots.map fun r => Polynomial.X - Polynomial.C (emb₂ (ML'.toF r))).prod =
                (Polynomial.X - Polynomial.C (emb₂ (ML'.toF βInL'))) *
                (foundRoots.map fun r => Polynomial.X - Polynomial.C (emb₂ (emb₁ (ME.toF r)))).prod *
                (newRoots.map fun r => Polynomial.X - Polynomial.C (emb₂ (emb₁ (ME.toF r)))).prod := by
              simp only [liftedRoots, List.map_cons, List.prod_cons, List.map_map, List.map_append,
                List.prod_append, mul_assoc]
              congr 1
              have hfr_map : (foundRoots.map ((fun r => Polynomial.X - Polynomial.C (emb₂ (ML'.toF r))) ∘ liftEl)) =
                  foundRoots.map fun r => Polynomial.X - Polynomial.C (emb₂ (emb₁ (ME.toF r))) :=
                List.map_congr_left fun r hr => by simp only [Function.comp_def, hliftEl_toF r (hfr_v r hr)]
              have hnew_map : (newRoots.map ((fun r => Polynomial.X - Polynomial.C (emb₂ (ML'.toF r))) ∘ liftEl)) =
                  newRoots.map fun r => Polynomial.X - Polynomial.C (emb₂ (emb₁ (ME.toF r))) :=
                List.map_congr_left fun r hr => by simp only [Function.comp_def, hliftEl_toF r (hnew_v r hr)]
              exact congr_arg₂ (· * ·) (congr_arg List.prod hfr_map) (congr_arg List.prod hnew_map)
            rw [← hprod'', hlifted_prod, ← hprod_split, List.map_cons, List.prod_cons,
              hlins_prod, Polynomial.map_mul, Polynomial.map_list_prod, List.map_map,
              ← Polynomial.map_map, ← hnon_eq_L', Polynomial.map_mul, Polynomial.map_sub,
              Polynomial.map_X, Polynomial.map_C]
            simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
              RingHom.comp_apply]
            ring

theorem splittingFieldList_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (factorK : Poly α → List (Poly α))
    (hfac : IsSepFactorizer M factorK)
    (shiftsGen : Nat → List α)
    (hsh_v : ∀ N, ∀ s ∈ shiftsGen N, M.valid s)
    (hsh_nd : ∀ N, ((shiftsGen N).map M.toF).Nodup)
    (hsh_len : ∀ N, (shiftsGen N).length = N)
    {f : Poly α} (hf_v : M.PolyValid f) (hf_nz : M.polyToF f ≠ 0)
    (hf_sep : (M.polyToF f).Separable) :
    let sd := splittingFieldList K factorK shiftsGen f
    ∃ (hm_v : M.PolyValid sd.minpoly) (hm_irred : Irreducible (M.polyToF sd.minpoly)),
      haveI : Fact (Irreducible (M.polyToF sd.minpoly)) := ⟨hm_irred⟩
      let ML := M.extFieldModel sd.minpoly hm_v
      (M.polyToF sd.minpoly).Monic ∧
      (∀ r ∈ sd.roots, ML.valid r) ∧
      (M.polyToF f).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
        Polynomial.C ((AdjoinRoot.of (M.polyToF sd.minpoly)) (M.polyToF f).leadingCoeff) *
          (sd.roots.map fun r =>
            (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
              Polynomial.C (ML.toF r)).prod ∧
      (sd.roots.map ML.toF).Nodup ∧
      (∀ g ∈ sd.galElems, ML.valid g) ∧
      (M.polyToF sd.minpoly).map (AdjoinRoot.of (M.polyToF sd.minpoly)) =
        (sd.galElems.map fun g =>
          (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF g)).prod ∧
      (sd.galElems.map ML.toF).Nodup ∧
      sd.galElems.length = (M.polyToF sd.minpoly).natDegree := by
  classical
  have hsep := polySepPartCharP_spec M hf_v hf_nz hf_sep
  set sf := polySepPartCharP K f
  have hsf_v : M.PolyValid sf := hsep.1
  have hsf_mon : (M.polyToF sf).Monic := hsep.2.2.2.1
  have hsf_sep : (M.polyToF sf).Separable := hsep.2.2.2.2
  generalize hsd : splittingFieldList K factorK shiftsGen f = sd
  dsimp only
  unfold splittingFieldList at hsd
  dsimp only at hsd
  have hdf_eq : polyDeg K sf = (M.polyToF sf).natDegree := (M.polyToF_natDegree hsf_v).symm
  split_ifs at hsd with hd0
  · subst hsd
    have hd0' : polyDeg K sf = 0 := beq_iff_eq.mp hd0
    have hX_v : M.PolyValid (polyX K) := M.polyValid_X
    have hX_irred : Irreducible (M.polyToF (polyX K)) := by
      rw [M.polyToF_X]; exact Polynomial.irreducible_X
    haveI : Fact (Irreducible (M.polyToF (polyX K))) := ⟨hX_irred⟩
    have hsf1 : M.polyToF sf = 1 := Polynomial.eq_one_of_monic_natDegree_zero hsf_mon (hdf_eq ▸ hd0')
    have hf_eq : M.polyToF f = Polynomial.C (M.polyToF f).leadingCoeff := by
      have h1 := hsep.2.1
      rw [hsf1] at h1
      have hlc_ne := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
      calc M.polyToF f = Polynomial.C (M.polyToF f).leadingCoeff *
            (Polynomial.C (M.polyToF f).leadingCoeff⁻¹ * M.polyToF f) := by
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
        _ = Polynomial.C (M.polyToF f).leadingCoeff := by rw [← h1, mul_one]
    refine ⟨hX_v, hX_irred, M.polyToF_X ▸ Polynomial.monic_X, fun _ h => by simp at h, ?_,
      List.nodup_nil, fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨fun _ h => by simp at h, Or.inl (by simp [CompFieldModel.polyToF])⟩, ?_,
      List.nodup_singleton _, by rw [M.polyToF_X, Polynomial.natDegree_X]; rfl⟩
    · rw [hf_eq, Polynomial.map_C, List.map_nil, List.prod_nil, mul_one, Polynomial.leadingCoeff_C]
    · simp only [M.polyToF_X, Polynomial.map_X, List.map_singleton, List.prod_singleton]
      have h0 : (M.extFieldModel (polyX K) hX_v).toF [] = 0 := by
        change AdjoinRoot.mk _ (M.polyToF []) = 0; simp [CompFieldModel.polyToF]
      rw [h0, map_zero, sub_zero]
  · have hX_v : M.PolyValid (polyX K) := M.polyValid_X
    have hX_irred : Irreducible (M.polyToF (polyX K)) := by rw [M.polyToF_X]; exact Polynomial.irreducible_X
    haveI : Fact (Irreducible (M.polyToF (polyX K))) := ⟨hX_irred⟩
    have hX_mon : (M.polyToF (polyX K)).Monic := M.polyToF_X ▸ Polynomial.monic_X
    have hX_sep : (M.polyToF (polyX K)).Separable := M.polyToF_X ▸ Polynomial.separable_X
    let MX := M.extFieldModel (polyX K) hX_v
    have hsfX_v : MX.PolyValid (sf.map (polyC K)) := fun c hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact extValid_polyC M hX_v (hsf_v a ha)
    have hsfX_toF : MX.polyToF (sf.map (polyC K)) = (M.polyToF sf).map (AdjoinRoot.of (M.polyToF (polyX K))) :=
      extPolyToF_map_polyC M hX_v hsf_v
    have hloop := splitLoopListFuel_spec M factorK hfac shiftsGen hsh_v hsh_nd hsh_len
      (polyDeg K sf + 1) (polyX K) hX_v ⟨hX_irred⟩ hX_mon hX_sep
      (sf.map (polyC K)) hsfX_v (hsfX_toF ▸ hsf_mon.map _) (hsfX_toF ▸ hsf_sep.map)
      [] (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h)
      (by
        have hrt0 : AdjoinRoot.root (M.polyToF (polyX K)) = 0 := by
          have h0 : (Polynomial.X : Polynomial F).eval₂ (AdjoinRoot.of (M.polyToF (polyX K)))
              (AdjoinRoot.root (M.polyToF (polyX K))) = 0 := by
            rw [← M.polyToF_X]; exact AdjoinRoot.eval₂_root (M.polyToF (polyX K))
          simpa using h0
        rw [hrt0]; exact zero_mem _)
      (by rw [hsfX_toF, hsf_mon.natDegree_map, hdf_eq]; omega)
    rcases hl_eq : splitLoopListFuel K factorK shiftsGen (polyDeg K sf + 1) (polyX K) (sf.map (polyC K)) [] with
      ⟨m, roots⟩
    rw [hl_eq] at hloop hsd
    dsimp only at hsd
    subst hsd
    obtain ⟨hm_v, hm_irred, hm_mon, hm_sep, hr_v, hr_nd, hrt_gen, emb, hemb_of, hprod_roots⟩ := hloop
    haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
    let ML := M.extFieldModel m hm_v
    have hsf_split : (M.polyToF sf).map (AdjoinRoot.of (M.polyToF m)) =
        (roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
      rw [hsfX_toF, Polynomial.map_map, hemb_of, List.map_nil, List.prod_nil, mul_one] at hprod_roots
      exact hprod_roots
    have hf_split : (M.polyToF f).map (AdjoinRoot.of (M.polyToF m)) =
        Polynomial.C ((AdjoinRoot.of (M.polyToF m)) (M.polyToF f).leadingCoeff) *
          (roots.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
      have hlc_ne := Polynomial.leadingCoeff_ne_zero.mpr hf_nz
      have hι_lc_ne : AdjoinRoot.of (M.polyToF m) (M.polyToF f).leadingCoeff ≠ 0 := fun h0 =>
        hlc_ne ((AdjoinRoot.of _).injective (h0.trans (map_zero _).symm))
      rw [hsep.2.1, Polynomial.map_mul, Polynomial.map_C, map_inv₀] at hsf_split
      rw [← hsf_split, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hι_lc_ne, map_one, one_mul]
    -- Now verify `galElems` from `factorPolyExtList K factorK m shiftsM (m.map (polyC K))`!
    set dm := polyDeg K m
    set shiftsM := shiftsGen (dm * dm * dm * dm + 4)
    have hmL_v : ML.PolyValid (m.map (polyC K)) := fun c hc => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact extValid_polyC M hm_v (hm_v a ha)
    have hmL_toF : ML.polyToF (m.map (polyC K)) = (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) :=
      extPolyToF_map_polyC M hm_v hm_v
    have hfac_m := factorPolyExtList_spec M factorK hfac hm_v hm_mon hm_sep
      (hsh_v (dm * dm * dm * dm + 4)) (hsh_nd (dm * dm * dm * dm + 4))
      hmL_v (by rw [hmL_toF]; exact (hm_mon.map _).ne_zero)
      (by rw [hmL_toF]; exact hm_sep.map)
      (by rw [hsh_len, hmL_toF, hm_mon.natDegree_map]; dsimp only [dm]; rw [← M.polyToF_natDegree hm_v]; omega)
    set mFactors := factorPolyExtList K factorK m shiftsM (m.map (polyC K))
    have hmFac_prod : (mFactors.map ML.polyToF).prod = (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) := by
      rw [hfac_m.2, (polySqfreePart_eq_monic_of_separable ML hmL_v
        (by rw [hmL_toF]; exact (hm_mon.map _).ne_zero) (by rw [hmL_toF]; exact hm_sep.map)).2,
        hmL_toF, (hm_mon.map _).leadingCoeff, inv_one, map_one, one_mul]
    -- `AdjoinRoot m` is a splitting field of `sf` over `F` (hence `Normal F (AdjoinRoot m)`):
    have hsf_splits : ((M.polyToF sf).map (AdjoinRoot.of (M.polyToF m))).Splits := by
      rw [hsf_split]
      have hlist : ∀ l : List (Poly α),
          (l.map fun r => (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (ML.toF r)).prod.Splits := by
        intro l; induction l with
        | nil => exact Polynomial.Splits.one
        | cons a as iha => rw [List.map_cons, List.prod_cons]; exact (Polynomial.Splits.X_sub_C _).mul iha
      exact hlist roots
    haveI : Normal F (AdjoinRoot (M.polyToF m)) := by
      refine Normal.of_isSplittingField (M.polyToF sf) (hFEp := ⟨hsf_splits, ?_⟩)
      rw [eq_top_iff]
      intro z _
      have hrt_mem : AdjoinRoot.root (M.polyToF m) ∈
          Algebra.adjoin F ((M.polyToF sf).rootSet (AdjoinRoot (M.polyToF m))) := by
        have hsub : Subring.closure (Set.range (AdjoinRoot.of (M.polyToF m)) ∪
            {x | x ∈ roots.map ML.toF}) ≤
            (Algebra.adjoin F ((M.polyToF sf).rootSet (AdjoinRoot (M.polyToF m)))).toSubring := by
          refine Subring.closure_le.mpr ?_
          rintro x (⟨c, rfl⟩ | hx)
          · exact Subalgebra.algebraMap_mem _ c
          · refine Algebra.subset_adjoin ?_
            rw [Polynomial.mem_rootSet_of_ne hsf_mon.ne_zero, Polynomial.aeval_def,
              ← Polynomial.eval_map, AdjoinRoot.algebraMap_eq, hsf_split]
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hr
              (f := fun y => (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
                Polynomial.C (ML.toF y)))
            rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, sub_self, zero_mul]
        exact hsub hrt_gen
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
      refine Polynomial.induction_on' P (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
        (fun k c => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem hrt_mem k)
    have hm_splits : ((M.polyToF m).map (AdjoinRoot.of (M.polyToF m))).Splits := by
      have hmin : minpoly F (AdjoinRoot.root (M.polyToF m)) = M.polyToF m :=
        (minpoly.eq_of_irreducible_of_monic hm_irred
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hm_mon).symm
      have hsp := Normal.splits (F := F) (K := AdjoinRoot (M.polyToF m)) inferInstance
        (AdjoinRoot.root (M.polyToF m))
      rw [hmin] at hsp
      exact hsp
    -- Every irreducible factor `g ∈ mFactors` divides `m.map of` (which splits!), hence has `natDegree = 1`!
    have hmFac_deg1 : ∀ g ∈ mFactors,
        ML.PolyValid g ∧ (ML.polyToF g).Monic ∧ (ML.polyToF g).natDegree = 1 ∧
        ML.polyToF g = Polynomial.X - Polynomial.C (ML.toF ((extField K m).neg (polyCoeff (extField K m) g 0))) := by
      intro g hg
      obtain ⟨hg_v, hg_mon, hg_irred⟩ := hfac_m.1 g hg
      have hg_dvd : ML.polyToF g ∣ (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) := by
        rw [← hmFac_prod]; exact List.dvd_prod (List.mem_map_of_mem hg)
      have hg_splits : (ML.polyToF g).Splits := Polynomial.Splits.of_dvd hm_splits (hm_mon.map _).ne_zero hg_dvd
      have hg_deg1 : (ML.polyToF g).natDegree = 1 := by
        have hg_pos : 0 < (ML.polyToF g).natDegree := irred_natDegree_pos hg_irred
        obtain ⟨r, hr⟩ := Polynomial.Splits.exists_eval_eq_zero hg_splits (by
          rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero]; exact_mod_cast hg_pos.ne')
        have hdvd_lin : Polynomial.X - Polynomial.C r ∣ ML.polyToF g := Polynomial.dvd_iff_isRoot.mpr hr
        have hassoc := (Polynomial.irreducible_X_sub_C r).associated_of_dvd hg_irred hdvd_lin
        have heq := Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r) hg_mon hassoc
        rw [← heq, Polynomial.natDegree_X_sub_C]
      refine ⟨hg_v, hg_mon, hg_deg1, ?_⟩
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hg_deg1)
      have hc1 : (ML.polyToF g).coeff 1 = 1 := hg_deg1 ▸ hg_mon.leadingCoeff
      have hc0 : (ML.polyToF g).coeff 0 = -ML.toF ((extField K m).neg (polyCoeff (extField K m) g 0)) := by
        rw [ML.toF_neg (polyValid_polyCoeff ML hg_v 0), polyToF_coeff_val ML 0, neg_neg]
      rw [hc1, hc0, map_one, one_mul, map_neg, ← sub_eq_add_neg] at h1
      exact h1
    set galElems := mFactors.filterMap fun g =>
      if polyDeg (extField K m) g == 1 then some ((extField K m).neg (polyCoeff (extField K m) g 0)) else none
    have hgal_eq_map : galElems = mFactors.map fun g => (extField K m).neg (polyCoeff (extField K m) g 0) := by
      clear hmFac_prod
      have hgen : ∀ l : List (Poly (Poly α)),
          (∀ g ∈ l, polyDeg (extField K m) g = 1) →
          l.filterMap (fun g => if polyDeg (extField K m) g == 1 then
            some ((extField K m).neg (polyCoeff (extField K m) g 0)) else none) =
          l.map fun g => (extField K m).neg (polyCoeff (extField K m) g 0) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a as iha =>
            intro hl
            have ha1 : polyDeg (extField K m) a = 1 := hl a List.mem_cons_self
            simp only [List.filterMap_cons, ha1, beq_self_eq_true, ↓reduceIte, List.map_cons]
            rw [iha (fun g hg => hl g (List.mem_cons_of_mem a hg))]
      exact hgen mFactors fun g hg => by
        rw [← ML.polyToF_natDegree (hmFac_deg1 g hg).1]; exact (hmFac_deg1 g hg).2.2.1
    have hgal_v : ∀ g ∈ galElems, ML.valid g := by
      intro r hr
      rw [hgal_eq_map] at hr
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact ML.valid_neg (polyValid_polyCoeff ML (hmFac_deg1 g hg).1 0)
    have hgal_split : (M.polyToF m).map (AdjoinRoot.of (M.polyToF m)) =
        (galElems.map fun g => Polynomial.X - Polynomial.C (ML.toF g)).prod := by
      rw [← hmFac_prod, hgal_eq_map, List.map_map]
      congr 1; apply List.map_congr_left
      intro g hg; exact (hmFac_deg1 g hg).2.2.2
    have hgal_nd : (galElems.map ML.toF).Nodup := by
      have hsp : (galElems.map fun g => Polynomial.X - Polynomial.C (ML.toF g)).prod.Separable := by
        rw [← hgal_split]; exact hm_sep.map
      have haux : ∀ l : List (AdjoinRoot (M.polyToF m)),
          (l.map fun r => Polynomial.X - Polynomial.C r).prod.Separable → l.Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a as iha =>
            intro hsp'; rw [List.map_cons, List.prod_cons] at hsp'
            rw [List.nodup_cons]
            refine ⟨fun ha => ?_, iha (Polynomial.Separable.of_mul_right hsp')⟩
            have hdvd : Polynomial.X - Polynomial.C a ∣
                (as.map fun r => Polynomial.X - Polynomial.C r).prod :=
              List.dvd_prod (List.mem_map_of_mem ha)
            have hcop := isCoprime_of_separable_mul hsp'
            have hu : IsUnit (Polynomial.X - Polynomial.C a) := isUnit_of_dvd_one (by
              obtain ⟨u, v, huv⟩ := hcop; rw [← huv]
              exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) u) (dvd_mul_of_dvd_right hdvd v))
            exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
      have hsp' : ((galElems.map ML.toF).map fun r => Polynomial.X - Polynomial.C r).prod.Separable := by
        rw [List.map_map]; exact hsp
      exact haux (galElems.map ML.toF) hsp'
    have hgal_len : galElems.length = (M.polyToF m).natDegree := by
      have hmon_lin : ∀ l : List (Poly α),
          (l.map fun g => (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (ML.toF g)).prod.Monic := by
        intro l; induction l with
        | nil => exact Polynomial.monic_one
        | cons a as iha => rw [List.map_cons, List.prod_cons]; exact (Polynomial.monic_X_sub_C _).mul iha
      have hdeg_lin : ∀ l : List (Poly α),
          (l.map fun g => (Polynomial.X : Polynomial (AdjoinRoot (M.polyToF m))) -
            Polynomial.C (ML.toF g)).prod.natDegree = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a as iha =>
            rw [List.map_cons, List.prod_cons, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
              (hmon_lin as).ne_zero, Polynomial.natDegree_X_sub_C, iha, List.length_cons, add_comm]
      have hdeg := congr_arg Polynomial.natDegree hgal_split
      rw [hm_mon.natDegree_map, hdeg_lin galElems] at hdeg
      exact hdeg.symm
    exact ⟨hm_v, hm_irred, hm_mon, hr_v, hf_split, hr_nd, hgal_v, hgal_split, hgal_nd, hgal_len⟩

end FODecide.FinFields
