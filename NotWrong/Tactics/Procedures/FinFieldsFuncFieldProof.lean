/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFuncFieldAuxProof
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Correctness of Recursive Function-Field Factorization and Splitting Fields

Proves by induction on `n : ℕ`:
1. `factorPolyFrac_spec n : IsFactorizer (fracMPolyModel n) (factorPolyFrac n)`.
2. `splittingFieldFrac_spec n`: full specification of `splittingFieldFrac n` over `RatFuncIter n`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Helper Lemmas for `W = D * Z` Scaling, `polyPow`, & `polySqfreePart` -/

lemma getLastD_eq_getLast {α : Type*} {l : List α} (hl : l ≠ []) (d : α) :
    l.getLastD d = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a tl => simp [List.getLastD]

lemma polyPow_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) :
    ∀ k : ℕ, M.PolyValid (polyPow K p k) ∧ M.polyToF (polyPow K p k) = (M.polyToF p) ^ k
  | 0 => ⟨M.polyValid_one, by simp [polyPow, M.polyToF_one]⟩
  | k + 1 => by
      obtain ⟨hv, heq⟩ := polyPow_spec M hp k
      exact ⟨M.polyValid_mul hp hv,
        by simp only [polyPow, M.polyToF_mul hp hv, heq, pow_succ']⟩

/-- Two monic separable polynomials over a field with the same irreducible divisors are equal. -/
lemma eq_of_monic_of_separable_of_irred_dvd {F : Type*} [Field F] {p q : Polynomial F}
    (hp_mon : p.Monic) (hq_mon : q.Monic) (hp_sep : p.Separable) (hq_sep : q.Separable)
    (hirred : ∀ u : Polynomial F, Irreducible u → (u ∣ p ↔ u ∣ q)) : p = q := by
  classical
  have hp_sq : Squarefree p := hp_sep.squarefree
  have hq_sq : Squarefree q := hq_sep.squarefree
  have hdvd : ∀ {a b : Polynomial F}, a ≠ 0 → b ≠ 0 → Squarefree a →
      (∀ u : Polynomial F, Irreducible u → u ∣ a → u ∣ b) → a ∣ b := by
    intro a b ha hb ha_sq hab
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors ha hb]
    have hnd : (UniqueFactorizationMonoid.normalizedFactors a).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha).mp ha_sq
    refine (Multiset.le_iff_subset hnd).mpr fun u hu => ?_
    have hu_irred : Irreducible u := UniqueFactorizationMonoid.irreducible_of_normalized_factor u hu
    have hu_dvd_a : u ∣ a :=
      dvd_trans (Multiset.dvd_prod hu) (UniqueFactorizationMonoid.prod_normalizedFactors ha).dvd
    have hu_dvd_b : u ∣ b := hab u hu_irred hu_dvd_a
    obtain ⟨v, hv_mem, hv_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hb hu_irred hu_dvd_b
    have hu_norm : normalize u = u := UniqueFactorizationMonoid.normalize_normalized_factor u hu
    have hv_norm : normalize v = v := UniqueFactorizationMonoid.normalize_normalized_factor v hv_mem
    have hu_m : u.Monic := by
      rw [← hu_norm]; exact Polynomial.monic_normalize hu_irred.ne_zero
    have hv_m : v.Monic := by
      rw [← hv_norm]
      exact Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor v hv_mem).ne_zero
    have huv : u = v := Polynomial.eq_of_monic_of_associated hu_m hv_m hv_assoc
    rwa [huv]
  exact Polynomial.eq_of_monic_of_associated hp_mon hq_mon
    (associated_of_dvd_dvd
      (hdvd hp_mon.ne_zero hq_mon.ne_zero hp_sq fun u hu h => (hirred u hu).mp h)
      (hdvd hq_mon.ne_zero hp_mon.ne_zero hq_sq fun u hu h => (hirred u hu).mpr h))

/-- Degree of a product of linear factors `∏ (X - C r)`. -/
lemma natDegree_prod_X_sub_C {F : Type*} [Field F] (l : List F) :
    (l.map fun r => Polynomial.X - Polynomial.C r).prod.natDegree = l.length := by
  induction l with
  | nil => simp
  | cons r tl iht =>
      have hmon_tl : (tl.map fun x => Polynomial.X - Polynomial.C x).prod.Monic := by
        clear iht
        induction tl with
        | nil => exact Polynomial.monic_one
        | cons a b ihb => exact (Polynomial.monic_X_sub_C a).mul ihb
      rw [List.map_cons, List.prod_cons, List.length_cons,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hmon_tl.ne_zero,
        Polynomial.natDegree_X_sub_C, iht]
      omega

/-- For a nonzero `d ∈ F` in a field `F`, the ring automorphism `Z ↦ d * Z` of `F[Z]`. -/
noncomputable def scaleZEquiv {F : Type*} [Field F] {d : F} (hd : d ≠ 0) :
    Polynomial F ≃+* Polynomial F where
  toFun p := p.comp (Polynomial.C d * Polynomial.X)
  invFun p := p.comp (Polynomial.C d⁻¹ * Polynomial.X)
  left_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul, Polynomial.comp_X]
  right_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul, Polynomial.comp_X]
  map_mul' p q := Polynomial.mul_comp p q _
  map_add' _ _ := Polynomial.add_comp

lemma scaleZEquiv_coeff {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (p : Polynomial F) (j : ℕ) :
    (scaleZEquiv hd p).coeff j = p.coeff j * d ^ j := by
  change (p.comp (Polynomial.C d * Polynomial.X)).coeff j = p.coeff j * d ^ j
  refine Polynomial.induction_on' p (fun a b ha hb => ?_) (fun k c => ?_)
  · simp only [Polynomial.add_comp, Polynomial.coeff_add, ha, hb]; ring
  · simp only [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : k = j
    · subst h; simp
    · have h' : j ≠ k := Ne.symm h
      simp [h, h']

lemma scaleZEquiv_natDegree {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (p : Polynomial F) :
    (scaleZEquiv hd p).natDegree = p.natDegree := by
  change (p.comp (Polynomial.C d * Polynomial.X)).natDegree = p.natDegree
  rw [Polynomial.natDegree_comp]
  have hdeg : (Polynomial.C d * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hd, Polynomial.natDegree_X]
  rw [hdeg, mul_one]

lemma scaleZEquiv_leadingCoeff {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (p : Polynomial F) :
    (scaleZEquiv hd p).leadingCoeff = p.leadingCoeff * d ^ p.natDegree := by
  rw [Polynomial.leadingCoeff, scaleZEquiv_natDegree, scaleZEquiv_coeff, Polynomial.leadingCoeff]

/-- Scaling an irreducible polynomial by a nonzero constant preserves irreducibility. -/
lemma irreducible_C_mul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) {p : Polynomial F}
    (hp : Irreducible p) : Irreducible (Polynomial.C c * p) := by
  have hassoc : Associated p (Polynomial.C c * p) :=
    ⟨(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).unit, by simp [mul_comm]⟩
  exact hassoc.irreducible hp

/-- Helper: `polyToF (raw)` for `(gK.zipIdx).map fun (cX, j) => F.mul (polyFracToFrac cX) (F.pow D_frac j)`. -/
lemma scaleBack_spec {n : ℕ} {D_frac : FracMPoly (n + 1)}
    (hD_v : (fracMPolyModel (n + 1)).valid D_frac)
    (hD_ne : (fracMPolyModel (n + 1)).toF D_frac ≠ 0)
    (gK : Poly (Poly (FracMPoly n))) (hgK_v : (fracMPolyModel n).BivValid gK) :
    let F := fracMPolyField (n + 1)
    let raw : Poly (FracMPoly (n + 1)) :=
      gK.zipIdx.map fun (cX, j) => F.mul (polyFracToFrac cX) (F.pow D_frac j)
    (fracMPolyModel (n + 1)).PolyValid raw ∧
    (fracMPolyModel (n + 1)).polyToF raw =
      scaleZEquiv hD_ne (((fracMPolyModel n).bivToF gK).map (polyToRatFunc n)) := by
  let MF := fracMPolyModel (n + 1)
  let F := fracMPolyField (n + 1)
  suffices h : ∀ (l : Poly (Poly (FracMPoly n))) (k : ℕ), (fracMPolyModel n).BivValid l →
      let raw : Poly (FracMPoly (n + 1)) :=
        (l.zipIdx k).map fun (cX, j) => F.mul (polyFracToFrac cX) (F.pow D_frac j)
      MF.PolyValid raw ∧
      MF.polyToF raw =
        Polynomial.C (MF.toF D_frac ^ k) *
          scaleZEquiv hD_ne (((fracMPolyModel n).bivToF l).map (polyToRatFunc n)) by
    have ⟨hv, heq⟩ := h gK 0 hgK_v
    exact ⟨hv, by simpa using heq⟩
  intro l
  induction l with
  | nil =>
      intro k _
      exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.bivToF, CompFieldModel.polyToF]⟩
  | cons cX rest ih =>
      intro k hl
      have hcX := hl cX (by simp)
      have ⟨hpf_v, hpf_eq⟩ := polyFracToFrac_spec hcX
      have hpow_v := MF.valid_pow hD_v k
      have hpow_eq := MF.toF_pow hD_v k
      have ⟨hrv, hreq⟩ := ih (k + 1) (fun c hc => hl c (by simp [hc]))
      refine ⟨?_, ?_⟩
      · intro c hc
        simp only [List.zipIdx_cons, List.map_cons, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact MF.valid_mul hpf_v hpow_v
        · exact hrv c hc'
      · simp only [List.zipIdx_cons, List.map_cons, CompFieldModel.polyToF_cons, hreq,
          CompFieldModel.bivToF_cons, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_X, map_add, map_mul]
        have hmul_eq : MF.toF (F.mul (polyFracToFrac cX) (F.pow D_frac k)) =
            polyToRatFunc n ((fracMPolyModel n).polyToF cX) * MF.toF D_frac ^ k := by
          rw [MF.toF_mul hpf_v hpow_v, hpf_eq, hpow_eq]
        rw [hmul_eq]
        have hC_sc : scaleZEquiv hD_ne (Polynomial.C (polyToRatFunc n ((fracMPolyModel n).polyToF cX))) =
            Polynomial.C (polyToRatFunc n ((fracMPolyModel n).polyToF cX)) :=
          Polynomial.C_comp
        have hX_sc : scaleZEquiv hD_ne Polynomial.X = Polynomial.C (MF.toF D_frac) * Polynomial.X :=
          Polynomial.X_comp
        rw [hC_sc, hX_sc, pow_succ, map_mul, map_mul]
        ring

/-- Helper: `FmonK` built in `factorPolyFrac` has `FmonK(X, W) = D^(df-1) * Fbiv(X, W / D)`. -/
lemma buildFmonK_spec {n : ℕ} {Fbiv : Poly (Poly (FracMPoly n))}
    (hF_v : (fracMPolyModel n).BivValid Fbiv)
    {df : ℕ} (hdf : 1 ≤ df) (hF_len : Fbiv.length = df + 1)
    {D : Poly (FracMPoly n)} (hD_eq : D = Fbiv.getLastD (polyOne (fracMPolyField n))) :
    let K := fracMPolyField n
    let MK := fracMPolyModel n
    let FmonK : Poly (Poly (FracMPoly n)) :=
      Fbiv.zipIdx.map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    MK.BivValid FmonK ∧
    (MK.bivToF FmonK).Monic ∧
    (MK.bivToF FmonK).natDegree = df ∧
    (MK.bivToF FmonK).coeff df = 1 ∧
    (∀ j < df, (MK.bivToF FmonK).coeff j = (MK.bivToF Fbiv).coeff j * (MK.polyToF D) ^ (df - 1 - j)) ∧
    MK.polyToF D = (MK.bivToF Fbiv).coeff df := by
  let K := fracMPolyField n
  let MK := fracMPolyModel n
  have hF_ne : Fbiv ≠ [] := by intro h0; rw [h0] at hF_len; simp at hF_len
  have hD_val : D = Fbiv[df]'(by omega) := by
    rw [hD_eq, getLastD_eq_getLast hF_ne, List.getLast_eq_getElem]
    congr 1; omega
  have hD_v : MK.PolyValid D := by rw [hD_val]; exact hF_v _ (List.getElem_mem _)
  have hD_coeff : MK.polyToF D = (MK.bivToF Fbiv).coeff df := by
    have hbiv_get : ∀ (l : Poly (Poly (FracMPoly n))) (j : ℕ) (hj : j < l.length),
        (MK.bivToF l).coeff j = MK.polyToF l[j] := by
      intro l
      induction l with
      | nil => intro j hj; simp at hj
      | cons a rest ih =>
          intro j hj
          cases j with
          | zero => simp [CompFieldModel.bivToF_cons]
          | succ j => simp [CompFieldModel.bivToF_cons, ih j (by simpa using hj)]
    rw [hD_val, hbiv_get Fbiv df (by omega)]
  set FmonK : Poly (Poly (FracMPoly n)) :=
    Fbiv.zipIdx.map fun (c, j) =>
      if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
  have hFmon_v : MK.BivValid FmonK := by
    intro c hc
    obtain ⟨⟨c0, j⟩, hmem, rfl⟩ := List.mem_map.mp hc
    have hc0_mem : c0 ∈ Fbiv := by
      obtain ⟨_, hj_lt, heq⟩ := List.mem_zipIdx hmem
      have hlt : j < Fbiv.length := by omega
      have hget : Fbiv[j]'hlt = c0 := by simpa using heq.symm
      rw [← hget]; exact List.getElem_mem hlt
    by_cases hjd : (j == df) = true
    · simp only [hjd, ↓reduceIte]; exact MK.polyValid_one
    · simp only [hjd, Bool.false_eq_true, ↓reduceIte]
      exact MK.polyValid_mul (hF_v c0 hc0_mem) (polyPow_spec MK hD_v _).1
  have hFmon_len : FmonK.length = df + 1 := by simp [FmonK, hF_len]
  have hcoeff_all : ∀ j, (MK.bivToF FmonK).coeff j =
      if j < df then (MK.bivToF Fbiv).coeff j * (MK.polyToF D) ^ (df - 1 - j)
      else if j = df then 1 else 0 := by
    have hbiv_get : ∀ (l : Poly (Poly (FracMPoly n))) (j : ℕ),
        (MK.bivToF l).coeff j = match l[j]? with | some c => MK.polyToF c | none => 0 := by
      intro l
      induction l with
      | nil => intro j; simp [CompFieldModel.bivToF]
      | cons a rest ih =>
          intro j
          cases j with
          | zero => simp [CompFieldModel.bivToF_cons]
          | succ j => simp [CompFieldModel.bivToF_cons, ih j]
    intro j
    rw [hbiv_get FmonK j, hbiv_get Fbiv j]
    by_cases hj : j < df + 1
    · have hj1 : j < FmonK.length := by omega
      have hj2 : j < Fbiv.length := by omega
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
      have hget : FmonK[j] =
          if j == df then polyOne K else polyMul K Fbiv[j] (polyPow K D (df - 1 - j)) := by
        simp [FmonK]
      rw [hget]
      by_cases hlt : j < df
      · have hne : (j == df) = false := beq_false_of_ne (by omega)
        simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true]
        rw [MK.polyToF_mul (hF_v _ (List.getElem_mem _)) (polyPow_spec MK hD_v _).1,
          (polyPow_spec MK hD_v _).2]
      · have heq : j = df := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true]
        exact MK.polyToF_one
    · have hj1 : FmonK.length ≤ j := by omega
      rw [List.getElem?_eq_none hj1]
      have h1 : ¬ (j < df) := by omega
      have h2 : j ≠ df := by omega
      simp [h1, h2]
  have hdeg : (MK.bivToF FmonK).natDegree = df := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hcoeff_all j]
      have h1 : ¬ j < df := by omega
      have h2 : j ≠ df := by omega
      simp [h1, h2]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_all df]
      simp
  have hmon : (MK.bivToF FmonK).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_all df]
    simp
  refine ⟨hFmon_v, hmon, hdeg, by rw [hcoeff_all df]; simp, fun j hj => ?_, hD_coeff⟩
  rw [hcoeff_all j, if_pos hj]

/-- Lift of `FmonK ∈ K[X][Z]` to `L[X][Z]` via `polyC K` equals `map (Polynomial.mapRingHom (AdjoinRoot.of m))`. -/
lemma liftBivToExt_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    (P : Poly (Poly α)) (hP : M.BivValid P) :
    let ML := M.extFieldModel m hm_v
    let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
    let PL := P.map fun cX => cX.map (polyC K)
    ML.BivValid PL ∧ ML.bivToF PL = (M.bivToF P).map (Polynomial.mapRingHom ι) := by
  let ML := M.extFieldModel m hm_v
  let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
  have hm_deg_pos : 0 < (M.polyToF m).natDegree := by
    by_contra h0
    have h0' : (M.polyToF m).natDegree = 0 := by omega
    exact hm_fact.out.not_isUnit
      (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
  have hC_spec : ∀ a : α, M.valid a → ML.valid (polyC K a) ∧ ML.toF (polyC K a) = ι (M.toF a) := by
    intro a ha
    refine ⟨⟨M.polyValid_C ha, ?_⟩, ?_⟩
    · right; rw [M.polyToF_C ha, Polynomial.natDegree_C]; exact hm_deg_pos
    · change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyC K a)) = AdjoinRoot.of (M.polyToF m) (M.toF a)
      rw [M.polyToF_C ha, AdjoinRoot.mk_C]
  have hpoly : ∀ p : Poly α, M.PolyValid p →
      ML.PolyValid (p.map (polyC K)) ∧ ML.polyToF (p.map (polyC K)) = (M.polyToF p).map ι := by
    intro p
    induction p with
    | nil => intro _; exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.polyToF]⟩
    | cons a rest ih =>
        intro hp
        obtain ⟨hav, haeq⟩ := hC_spec a (hp a (by simp))
        obtain ⟨hrv, hreq⟩ := ih (fun c hc => hp c (by simp [hc]))
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hav
          · exact hrv c hc'
        · simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
            Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, haeq, hreq]
  induction P with
  | nil => exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.bivToF]⟩
  | cons cX rest ih =>
      obtain ⟨hav, haeq⟩ := hpoly cX (hP cX (by simp))
      obtain ⟨hrv, hreq⟩ := ih (fun c hc => hP c (by simp [hc]))
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hav
        · exact hrv c hc'
      · change ML.bivToF ((cX.map (polyC K)) :: (rest.map fun x => x.map (polyC K))) =
          (M.bivToF (cX :: rest)).map (Polynomial.mapRingHom ι)
        rw [CompFieldModel.bivToF_cons, CompFieldModel.bivToF_cons, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_mapRingHom,
          haeq, hreq]

/-- `polySqfreePart K p` is trimmed, so if `p ≠ 0` then `(polySqfreePart K p).length = deg + 1`. -/
lemma polySqfreePart_length {α : Type} {K : CompField α} {F : Type*} [Field F] [CharZero F]
    (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    (polySqfreePart K p).length = (M.polyToF (polySqfreePart K p)).natDegree + 1 := by
  have hpt_ne : polyTrim K p ≠ [] := by
    intro hnil
    have h0 := M.polyToF_trim hp
    rw [hnil] at h0; exact hp_nz h0.symm
  have hempty : (polyTrim K p).isEmpty = false := List.isEmpty_eq_false_iff.mpr hpt_ne
  unfold polySqfreePart
  simp only [hempty, Bool.false_eq_true, ↓reduceIte]
  set g := polyGcd K (polyTrim K p) (polyDeriv K (polyTrim K p))
  have hg_sp := M.polyGcd_spec (M.polyValid_trim hp) (M.polyValid_deriv (M.polyValid_trim hp))
  have hg_nz : M.polyToF g ≠ 0 :=
    (hg_sp.2.2.2.2 (Or.inl (by rw [M.polyToF_trim hp]; exact hp_nz))).ne_zero
  set q := polyDiv K (polyTrim K p) g
  have hq_v : M.PolyValid q := (M.polyDivMod_spec (M.polyValid_trim hp) hg_sp.1 hg_nz).1
  have hmon_nz : M.polyToF (polyMonic K q) ≠ 0 := by
    have hsq := (M.polySqfreePart_spec hp hp_nz).2.1
    unfold polySqfreePart at hsq
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hsq
    exact hsq.ne_zero
  have hmon_tr : polyTrim K (polyMonic K q) = polyMonic K q := by
    unfold polyMonic
    dsimp only
    split_ifs
    · simp [polyTrim]
    · unfold polyScale
      split_ifs
      · simp [polyTrim]
      · exact CompFieldModel.polyTrim_idem (K := K) _
  have hmon_ne : polyMonic K q ≠ [] := fun h0 => by
    rw [h0] at hmon_nz; exact hmon_nz rfl
  have h1 := M.polyToF_natDegree (M.polyValid_monic hq_v)
  unfold polyDeg at h1
  dsimp only at h1
  rw [hmon_tr, List.isEmpty_eq_false_iff.mpr hmon_ne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hpos : 0 < (polyMonic K q).length := List.length_pos_of_ne_nil hmon_ne
  omega

/-! ## Section 2: Base Case `n = 0` and Inductive Step `n + 1` -/

lemma factorPolyFrac_zero : IsFactorizer (fracMPolyModel 0) (factorPolyFrac 0) := by
  intro p hp
  let M0 : CompFieldModel (fracMPolyField 0) ℚ := fracMPolyModel 0
  let fQ : Poly RatQ := p.map fun c => RatQ.div c.num c.den
  have hfQ_spec : ratFieldModel.PolyValid fQ ∧ ratFieldModel.polyToF fQ = M0.polyToF p := by
    induction p with
    | nil => exact ⟨by intro c hc; simp [fQ] at hc, rfl⟩
    | cons a rest ih =>
        have ha : a.num.Valid ∧ a.den.Valid ∧ a.den.toRat ≠ 0 := hp a (by simp)
        have ⟨hrv, hreq⟩ := ih (fun c hc => hp c (by simp [hc]))
        have hdiv_v : (RatQ.div a.num a.den).Valid := RatQ.valid_mul a.num a.den.inv
        have hdiv_eq : (RatQ.div a.num a.den).toRat = a.num.toRat / a.den.toRat := by
          change (a.num.mul a.den.inv).toRat = a.num.toRat / a.den.toRat
          rw [RatQ.toRat_mul ha.1 (RatQ.valid_inv a.den), RatQ.toRat_inv ha.2.1, div_eq_mul_inv]
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hdiv_v
          · exact hrv c hc'
        · simp only [fQ, List.map_cons, CompFieldModel.polyToF_cons, hreq]
          exact congrArg (fun x => Polynomial.C x + Polynomial.X * M0.polyToF rest) hdiv_eq
  obtain ⟨hfac_g, hfac_prod⟩ := isFactorizer_factorPolyQ fQ hfQ_spec.1
  have hmap_g : ∀ g : Poly RatQ, ratFieldModel.PolyValid g →
      M0.PolyValid (g.map (fracOfRat 0)) ∧ M0.polyToF (g.map (fracOfRat 0)) = ratFieldModel.polyToF g := by
    intro g
    induction g with
    | nil => intro _; exact ⟨by intro c hc; simp at hc, rfl⟩
    | cons a rest ih =>
        intro hg
        have ha := hg a (by simp)
        have ⟨hv, heq⟩ := fracOfRat_spec 0 ha
        have ⟨hrv, hreq⟩ := ih (fun c hc => hg c (by simp [hc]))
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hv
          · exact hrv c hc'
        · simp only [List.map_cons, CompFieldModel.polyToF_cons, hreq]
          have h1 : M0.toF (fracOfRat 0 a) = ratFieldModel.toF a := by
            change (fracMPolyModel 0).toF (fracOfRat 0 a) = a.toRat
            rw [heq]; change (algebraMap ℚ ℚ) a.toRat = a.toRat; simp
          rw [h1]
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨gQ, hgQ, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hgQ_v, hgQ_mon, hgQ_irred⟩ := hfac_g gQ hgQ
    obtain ⟨hg_v, hg_eq⟩ := hmap_g gQ hgQ_v
    change M0.PolyValid _ ∧ (M0.polyToF _).Monic ∧ Irreducible (M0.polyToF _)
    exact ⟨hg_v, by rw [hg_eq]; exact hgQ_mon, by rw [hg_eq]; exact hgQ_irred⟩
  · intro hp_nz
    have hfQ_nz : ratFieldModel.polyToF fQ ≠ 0 := by rw [hfQ_spec.2]; exact hp_nz
    have hprod_eq : ((factorPolyFrac 0 p).map M0.polyToF).prod =
        ((factorPolyQ fQ).map ratFieldModel.polyToF).prod := by
      simp only [factorPolyFrac, List.map_map]
      congr 1
      apply List.map_congr_left
      intro gQ hgQ
      exact (hmap_g gQ (hfac_g gQ hgQ).1).2
    change ((factorPolyFrac 0 p).map M0.polyToF).prod = M0.polyToF (polySqfreePart (fracMPolyField 0) p)
    rw [hprod_eq, hfac_prod hfQ_nz]
    have hsq1 := ratFieldModel.polySqfreePart_spec hfQ_spec.1 hfQ_nz
    have hsq2 := M0.polySqfreePart_spec hp hp_nz
    rw [hfQ_spec.2] at hsq1
    exact eq_of_monic_of_separable_of_irred_dvd hsq1.2.1 hsq2.2.1
      hsq1.2.2.2.2 hsq2.2.2.2.2
      fun u hu => (hsq1.2.2.2.1 u hu).trans (hsq2.2.2.2.1 u hu).symm

set_option maxHeartbeats 400000 in
lemma factorPolyFrac_step (n : ℕ) (ih_fac : IsFactorizer (fracMPolyModel n) (factorPolyFrac n)) :
    IsFactorizer (fracMPolyModel (n + 1)) (factorPolyFrac (n + 1)) := by
  intro f hf_v
  let F := fracMPolyField (n + 1)
  let MF := fracMPolyModel (n + 1)
  let K := fracMPolyField n
  let MK := fracMPolyModel n
  unfold factorPolyFrac
  dsimp only
  set sf := polySqfreePart F f
  set df := polyDeg F sf
  have hsf_v : MF.PolyValid sf := MF.polyValid_sqfreePart hf_v
  have hdf_eq : (MF.polyToF sf).natDegree = df := MF.polyToF_natDegree hsf_v
  by_cases h0 : (df == 0) = true
  · simp only [h0, ↓reduceIte]
    refine ⟨by intro g hg; simp at hg, fun hf_nz => ?_⟩
    have hdeg0 : (MF.polyToF sf).natDegree = 0 := by rw [hdf_eq]; exact beq_iff_eq.mp h0
    have hsf_mon := (MF.polySqfreePart_spec hf_v hf_nz).2.1
    rw [List.map_nil, List.prod_nil, Polynomial.eq_one_of_monic_natDegree_zero hsf_mon hdeg0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hdf_ge1 : 1 ≤ df := by
      have : df ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      omega
    have hf_nz : MF.polyToF f ≠ 0 := by
      intro hf0
      have hsf0 : sf = [] := by
        unfold sf polySqfreePart
        have htr : polyTrim F f = [] := by
          by_contra hne
          have hlast := MF.polyTrim_getLast_ne_zero hf_v hne
          have htr0 : MF.polyToF (polyTrim F f) = 0 := by rw [MF.polyToF_trim hf_v, hf0]
          have hlast_eq : MF.toF ((polyTrim F f).getLast hne) =
              (MF.polyToF (polyTrim F f)).coeff ((polyTrim F f).length - 1) := by
            rw [MF.polyToF_coeff]
            have hlt : (polyTrim F f).length - 1 < (polyTrim F f).length :=
              Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
            rw [List.getElem?_eq_getElem hlt, List.getLast_eq_getElem]
          rw [htr0, Polynomial.coeff_zero] at hlast_eq
          exact hlast hlast_eq
        rw [htr]; simp
      rw [hsf0] at hdf_eq
      simp [CompFieldModel.polyToF] at hdf_eq
      omega
    obtain ⟨_, hsf_mon, _, _, hsf_cop⟩ := MF.polySqfreePart_spec hf_v hf_nz
    by_cases h1 : (df == 1) = true
    · simp only [h1, ↓reduceIte]
      have hdeg1 : (MF.polyToF sf).natDegree = 1 := by rw [hdf_eq]; exact beq_iff_eq.mp h1
      refine ⟨fun g hg => ?_, fun _ => by simp⟩
      simp only [List.mem_singleton] at hg; subst g
      exact ⟨hsf_v, hsf_mon, Polynomial.irreducible_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hsf_mon.ne_zero, hdeg1]; rfl)⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hdf_ge2 : 2 ≤ df := by
        have : df ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
        omega
      -- Step 1: Clear denominators to `Fbiv ∈ K[x_0][Z]`:
      set Fbiv := clearDenomToBiv sf
      have hsf_len : sf.length = df + 1 := by
        rw [polySqfreePart_length MF hf_v hf_nz, hdf_eq]
      obtain ⟨hFbiv_v, hFbiv_len, hd_v, hd_ne, hFbiv_map⟩ := clearDenomToBiv_spec hsf_v
      have hFbiv_deg : (MK.bivToF Fbiv).natDegree = df := by
        rw [← Polynomial.natDegree_map_eq_of_injective (polyToRatFunc_injective n), hFbiv_map,
          Polynomial.natDegree_C_mul hd_ne, hdf_eq]
      set d_mp := sf.foldl (fun acc g => mpMul (n + 1) acc g.den) (mpOne (n + 1))
      have hFbiv_cop : IsCoprime ((MK.bivToF Fbiv).map (polyToRatFunc n))
          (Polynomial.derivative ((MK.bivToF Fbiv).map (polyToRatFunc n))) := by
        rw [hFbiv_map, Polynomial.derivative_C_mul]
        obtain ⟨u, v, huv⟩ := hsf_cop
        refine ⟨Polynomial.C (mpToF (n + 1) d_mp)⁻¹ * u, Polynomial.C (mpToF (n + 1) d_mp)⁻¹ * v, ?_⟩
        calc Polynomial.C (mpToF (n + 1) d_mp)⁻¹ * u * (Polynomial.C (mpToF (n + 1) d_mp) * MF.polyToF sf) +
              Polynomial.C (mpToF (n + 1) d_mp)⁻¹ * v *
                (Polynomial.C (mpToF (n + 1) d_mp) * Polynomial.derivative (MF.polyToF sf))
            = (Polynomial.C (mpToF (n + 1) d_mp)⁻¹ * Polynomial.C (mpToF (n + 1) d_mp)) *
                (u * MF.polyToF sf + v * Polynomial.derivative (MF.polyToF sf)) := by ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one, huv, mul_one]
      set maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
      have hFbiv_xDeg : ∀ j, ((MK.bivToF Fbiv).coeff j).natDegree ≤ maxDegX :=
        bivToF_coeff_natDegree_le MK Fbiv maxDegX (foldl_max_polyDeg_ge MK Fbiv hFbiv_v 0).2
      -- Step 2: Find good base point `a₀Nat`:
      set a₀Nat := findGoodBasePtAux Fbiv df (2 * df * (maxDegX + 1) + 4) 0
      set a₀ := K.ofNat a₀Nat
      set fa := evalBivAtBase Fbiv a₀
      obtain ⟨hfa_deg, hfa_nz, hfa_cop⟩ :=
        findGoodBasePtAux_spec hFbiv_v hdf_ge2 hFbiv_deg hFbiv_xDeg hFbiv_cop
      obtain ⟨hfa_v, hfa_eq⟩ := evalBivAtBase_spec hFbiv_v (MK.valid_ofNat a₀Nat)
      -- Step 3: Splitting field `sd` of `fa` over `K = RatFuncIter n` (by IH!):
      set sd := splittingFieldGen K (factorPolyFrac n) fa
      obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split, hroots_nd,
        hgal_v, hgal_split, hgal_nd, hgal_len, _⟩ :=
        MK.splittingFieldGen_spec ih_fac hfa_v hfa_nz (sd := sd) rfl
      haveI : Fact (Irreducible (MK.polyToF sd.minpoly)) := ⟨hm_irred⟩
      let ML := MK.extFieldModel sd.minpoly hm_v
      let L := AdjoinRoot (MK.polyToF sd.minpoly)
      let ι : RatFuncIter n →+* L := AdjoinRoot.of (MK.polyToF sd.minpoly)
      -- `fa` is already squarefree, so `polySqfreePart K fa = C (lc fa)⁻¹ * fa`:
      have hfa_sq_eq : MK.polyToF (polySqfreePart K fa) =
          Polynomial.C (MK.polyToF fa).leadingCoeff⁻¹ * MK.polyToF fa := by
        have hsq := MK.polySqfreePart_spec hfa_v hfa_nz
        have hlc_ne : (MK.polyToF fa).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfa_nz
        have hmon_fa : (Polynomial.C (MK.polyToF fa).leadingCoeff⁻¹ * MK.polyToF fa).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ hlc_ne]
        have hcop_fa : (Polynomial.C (MK.polyToF fa).leadingCoeff⁻¹ * MK.polyToF fa).Separable := by
          change IsCoprime _ _
          rw [Polynomial.derivative_C_mul]
          obtain ⟨u, v, huv⟩ := hfa_cop
          refine ⟨Polynomial.C (MK.polyToF fa).leadingCoeff * u,
            Polynomial.C (MK.polyToF fa).leadingCoeff * v, ?_⟩
          calc Polynomial.C _ * u * (Polynomial.C _ * MK.polyToF fa) +
                Polynomial.C _ * v * (Polynomial.C _ * Polynomial.derivative (MK.polyToF fa))
              = (Polynomial.C (MK.polyToF fa).leadingCoeff *
                  Polynomial.C (MK.polyToF fa).leadingCoeff⁻¹) *
                  (u * MK.polyToF fa + v * Polynomial.derivative (MK.polyToF fa)) := by ring
            _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]
        exact eq_of_monic_of_separable_of_irred_dvd hsq.2.1 hmon_fa hsq.2.2.2.2 hcop_fa fun u hu => by
          rw [hsq.2.2.2.1 u hu]
          have hunit : IsUnit (Polynomial.C (MK.polyToF fa).leadingCoeff⁻¹) :=
            Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
          exact (hunit.dvd_mul_left).symm
      -- Step 4: Build monic `FmonK` and `FmonL`, and `rootsW`:
      set D := Fbiv.getLastD (polyOne K)
      have hFbiv_len_df : Fbiv.length = df + 1 := hFbiv_len.trans hsf_len
      obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_cdf, hFmonK_cj, hD_coeff⟩ :=
        buildFmonK_spec hFbiv_v (by omega) hFbiv_len_df (D := D) rfl
      set FmonK : Poly (Poly (FracMPoly n)) :=
        Fbiv.zipIdx.map fun (c, j) =>
          if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
      have hD_v : MK.PolyValid D := by
        have hne : Fbiv ≠ [] := by intro h0; rw [h0] at hFbiv_len_df; simp at hFbiv_len_df
        rw [show D = Fbiv.getLast hne from getLastD_eq_getLast hne (polyOne K)]
        exact hFbiv_v _ (List.getLast_mem hne)
      have hD_nz : MK.polyToF D ≠ 0 := by
        rw [hD_coeff, ← hFbiv_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]
        intro h0; rw [h0, Polynomial.natDegree_zero] at hFbiv_deg; omega
      set D_a₀ := polyEval K D a₀
      have ⟨hDa₀_eq, hDa₀_v⟩ := MK.polyToF_eval hD_v (MK.valid_ofNat a₀Nat)
      have hDa₀_eq_lc : MK.toF D_a₀ = (MK.polyToF fa).leadingCoeff := by
        rw [hDa₀_eq, hD_coeff, Polynomial.leadingCoeff, hfa_deg, hfa_eq,
          Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hDa₀_nz : MK.toF D_a₀ ≠ 0 := by
        rw [hDa₀_eq_lc, Polynomial.leadingCoeff_ne_zero]; exact hfa_nz
      set FmonL : Poly (Poly (Poly (FracMPoly n))) := FmonK.map fun cX => cX.map (polyC K)
      obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec MK hm_v hm_mon FmonK hFmonK_v
      have hFmonL_mon : (ML.bivToF FmonL).Monic := by rw [hFmonL_eq]; exact hFmonK_mon.map _
      have hFmonL_deg_pos : 1 ≤ (ML.bivToF FmonL).natDegree := by
        rw [hFmonL_eq, hFmonK_mon.natDegree_map, hFmonK_deg]; omega
      have hm_deg_pos : 0 < (MK.polyToF sd.minpoly).natDegree := by
        by_contra h0
        have h0' : (MK.polyToF sd.minpoly).natDegree = 0 := by omega
        exact hm_irred.not_isUnit
          (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
      have hC_Da₀_v : ML.valid (polyC K D_a₀) :=
        ⟨MK.polyValid_C hDa₀_v, Or.inr (by rw [MK.polyToF_C hDa₀_v, Polynomial.natDegree_C]; exact hm_deg_pos)⟩
      have hC_Da₀_eq : ML.toF (polyC K D_a₀) = ι (MK.toF D_a₀) := by
        change AdjoinRoot.mk _ (MK.polyToF (polyC K D_a₀)) = AdjoinRoot.of _ _
        rw [MK.polyToF_C hDa₀_v, AdjoinRoot.mk_C]
      have hC_a₀_v : ML.valid (polyC K a₀) :=
        ⟨MK.polyValid_C (MK.valid_ofNat a₀Nat),
          Or.inr (by rw [MK.polyToF_C (MK.valid_ofNat a₀Nat), Polynomial.natDegree_C]; exact hm_deg_pos)⟩
      have hC_a₀_eq : ML.toF (polyC K a₀) = ι (MK.toF a₀) := by
        change AdjoinRoot.mk _ (MK.polyToF (polyC K a₀)) = AdjoinRoot.of _ _
        rw [MK.polyToF_C (MK.valid_ofNat a₀Nat), AdjoinRoot.mk_C]
      set rootsW := sd.roots.map fun r => (extField K sd.minpoly).mul (polyC K D_a₀) r
      have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := by
        intro r hr
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact ML.valid_mul hC_Da₀_v (hroots_v r0 hr0)
      have hne_ι : ι (MK.toF D_a₀) ≠ 0 := by
        intro h0; exact hDa₀_nz ((RingHom.injective ι) (by rw [h0, map_zero]))
      have hrootsW_nd : (rootsW.map ML.toF).Nodup := by
        have heq : rootsW.map ML.toF = (sd.roots.map ML.toF).map (fun x => ι (MK.toF D_a₀) * x) := by
          simp only [rootsW, List.map_map]
          apply List.map_congr_left
          intro r0 hr0
          change ML.toF ((extField K sd.minpoly).mul (polyC K D_a₀) r0) = ι (MK.toF D_a₀) * ML.toF r0
          rw [ML.toF_mul hC_Da₀_v (hroots_v r0 hr0), hC_Da₀_eq]
        rw [heq]
        exact hroots_nd.map (mul_right_injective₀ hne_ι)
      have hFmonL_a₀ : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀))) =
          (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
        have hFmonK_a₀ : (MK.bivToF FmonK).map (Polynomial.evalRingHom (MK.toF a₀)) =
            (Polynomial.C (MK.toF D_a₀) ^ df) *
              scaleZEquiv (inv_ne_zero hDa₀_nz) (MK.polyToF (polySqfreePart K fa)) := by
          ext j
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← map_pow,
            Polynomial.coeff_C_mul, scaleZEquiv_coeff, hfa_sq_eq, Polynomial.coeff_C_mul,
            ← hDa₀_eq_lc]
          by_cases hlt : j < df
          · rw [hFmonK_cj j hlt, Polynomial.eval_mul, Polynomial.eval_pow, ← hDa₀_eq]
            have hcj : ((MK.bivToF Fbiv).coeff j).eval (MK.toF a₀) = (MK.polyToF fa).coeff j := by
              rw [hfa_eq, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
            rw [hcj]
            have hpow : MK.toF D_a₀ ^ df * ((MK.toF D_a₀)⁻¹ * (MK.polyToF fa).coeff j *
                ((MK.toF D_a₀)⁻¹) ^ j) = (MK.polyToF fa).coeff j * MK.toF D_a₀ ^ (df - 1 - j) := by
              rw [inv_pow]
              have hne_p : MK.toF D_a₀ ^ j ≠ 0 := pow_ne_zero j hDa₀_nz
              have hsplit : df = (df - 1 - j) + 1 + j := by omega
              conv_lhs => rw [hsplit, pow_add, pow_add, pow_one]
              field_simp [hDa₀_nz, hne_p]
            exact hpow.symm
          · by_cases heq : j = df
            · subst heq
              rw [hFmonK_cdf, Polynomial.eval_one]
              have hcdf : (MK.polyToF fa).coeff df = MK.toF D_a₀ := by
                rw [hDa₀_eq_lc, Polynomial.leadingCoeff, hfa_deg]
              rw [hcdf, inv_pow]
              have hne_p : MK.toF D_a₀ ^ df ≠ 0 := pow_ne_zero df hDa₀_nz
              field_simp [hDa₀_nz, hne_p]
            · have hgt : df < j := by omega
              have h1 : (MK.bivToF FmonK).coeff j = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hFmonK_deg]; exact hgt)
              have h2 : (MK.polyToF fa).coeff j = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfa_deg]; exact hgt)
              rw [h1, h2, Polynomial.eval_zero, mul_zero, zero_mul, mul_zero]
        have hcomm : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀))) =
            ((MK.bivToF FmonK).map (Polynomial.evalRingHom (MK.toF a₀))).map ι := by
          rw [hFmonL_eq, hC_a₀_eq, Polynomial.map_map, Polynomial.map_map]
          congr 1
          refine Polynomial.ringHom_ext' (RingHom.ext fun x => by simp [ι]) (by simp)
        rw [hcomm, hFmonK_a₀, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
        have hsc_map : (scaleZEquiv (inv_ne_zero hDa₀_nz) (MK.polyToF (polySqfreePart K fa))).map ι =
            ((MK.polyToF (polySqfreePart K fa)).map ι).comp
              (Polynomial.C (ι (MK.toF D_a₀))⁻¹ * Polynomial.X) := by
          change ((MK.polyToF (polySqfreePart K fa)).comp _).map ι = _
          rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_inv₀]
        rw [hsc_map, hroots_split]
        have hroots_len : sd.roots.length = df := by
          have h1 := congrArg Polynomial.natDegree hroots_split
          have hsq_deg : (MK.polyToF (polySqfreePart K fa)).natDegree = df := by
            rw [hfa_sq_eq, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hfa_nz)),
              hfa_deg]
          rw [(MK.polySqfreePart_spec hfa_v hfa_nz).2.1.natDegree_map, hsq_deg] at h1
          have h2 := natDegree_prod_X_sub_C (sd.roots.map ML.toF)
          simp only [List.map_map, Function.comp_def, List.length_map] at h2
          rw [← h1] at h2
          exact h2.symm
        have hprod_scale : ∀ (l : List (Poly (FracMPoly n))), (∀ r ∈ l, ML.valid r) →
            Polynomial.C (ι (MK.toF D_a₀)) ^ l.length *
              Polynomial.comp (l.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod
                (Polynomial.C (ι (MK.toF D_a₀))⁻¹ * Polynomial.X) =
            ((l.map fun r => (extField K sd.minpoly).mul (polyC K D_a₀) r).map
              fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons r tl iht =>
              intro hl
              rw [List.length_cons, pow_succ, List.map_cons, List.prod_cons, Polynomial.mul_comp,
                List.map_cons, List.map_cons, List.prod_cons,
                ML.toF_mul hC_Da₀_v (hl r (by simp)), hC_Da₀_eq]
              have hlin : Polynomial.C (ι (MK.toF D_a₀)) *
                  Polynomial.comp (Polynomial.X - Polynomial.C (ML.toF r))
                    (Polynomial.C (ι (MK.toF D_a₀))⁻¹ * Polynomial.X) =
                  Polynomial.X - Polynomial.C (ι (MK.toF D_a₀) * ML.toF r) := by
                rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub,
                  ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne_ι, map_one, one_mul, map_mul]
              calc Polynomial.C (ι (MK.toF D_a₀)) ^ tl.length * Polynomial.C (ι (MK.toF D_a₀)) *
                    (Polynomial.comp (Polynomial.X - Polynomial.C (ML.toF r)) _ *
                      Polynomial.comp (tl.map fun x => Polynomial.X - Polynomial.C (ML.toF x)).prod _)
                  = (Polynomial.C (ι (MK.toF D_a₀)) *
                      Polynomial.comp (Polynomial.X - Polynomial.C (ML.toF r)) _) *
                    (Polynomial.C (ι (MK.toF D_a₀)) ^ tl.length *
                      Polynomial.comp (tl.map fun x => Polynomial.X - Polynomial.C (ML.toF x)).prod _) := by ring
                _ = _ := by rw [hlin, iht (fun x hx => hl x (by simp [hx]))]
        rw [← hroots_len]
        exact hprod_scale sd.roots hroots_v
      -- Step 5: `geomFactor` on `FmonL`:
      set geomFactors := geomFactor (extField K sd.minpoly) FmonL (polyC K a₀) rootsW
      obtain ⟨hgeom_all, hgeom_prod⟩ :=
        ML.geomFactor_spec hFmonL_v hFmonL_mon hFmonL_deg_pos hC_a₀_v hrootsW_v hrootsW_nd hFmonL_a₀
      have hgeom_nd : (geomFactors.map ML.bivToF).Nodup := by
        have hdup_sq : ∀ (l : List (Polynomial (Polynomial L))), ¬ l.Nodup →
            ∃ p ∈ l, p * p ∣ l.prod := by
          intro l
          induction l with
          | nil => intro h; exact absurd List.nodup_nil h
          | cons a tl iht =>
              intro hnd
              rw [List.nodup_cons, not_and_or, not_not] at hnd
              rcases hnd with ha_mem | htl_nd
              · refine ⟨a, by simp, ?_⟩
                rw [List.prod_cons]
                exact mul_dvd_mul_left a (List.dvd_prod ha_mem)
              · obtain ⟨p, hp_mem, hp_dvd⟩ := iht htl_nd
                refine ⟨p, by simp [hp_mem], ?_⟩
                rw [List.prod_cons]
                exact dvd_mul_of_dvd_right hp_dvd a
        by_contra hnd
        obtain ⟨p, hp_mem, hp_dvd⟩ := hdup_sq (geomFactors.map ML.bivToF) hnd
        obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hp_mem
        have hg_sp := hgeom_all g hg_mem
        rw [hgeom_prod] at hp_dvd
        let ev := Polynomial.evalRingHom (ML.toF (polyC K a₀))
        have hsq_ev : ((ML.bivToF g).map ev) * ((ML.bivToF g).map ev) ∣
            (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
          rw [← hFmonL_a₀, ← Polynomial.map_mul]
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
          have hgen_r : ∀ (rs : List L) (q : Polynomial L), q.Monic → 1 ≤ q.natDegree →
              q ∣ (rs.map fun r => Polynomial.X - Polynomial.C r).prod →
              ∃ r₀ ∈ rs, Polynomial.X - Polynomial.C r₀ ∣ q := by
            intro rs
            induction rs with
            | nil =>
                intro q _ hqd hd
                simp at hd
                have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)
                omega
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
        have hlin_ne : (Polynomial.X - Polynomial.C r₀ : Polynomial L) ≠ 0 :=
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
        have heval_prod : ∀ (l : List L), (l.map fun r => Polynomial.X - Polynomial.C r).prod.eval r₀ = 0 →
            r₀ ∈ l := by
          intro l
          induction l with
          | nil => simp
          | cons a tl iht =>
              simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, List.mem_cons]
              rintro (rfl | h)
              · exact Or.inl rfl
              · exact Or.inr (iht h)
        rcases heval0 with h1 | h2
        · have hr1 := heval_prod l₁ h1
          exact (List.nodup_append.mp hnd_split).2.2 r₀ hr1 r₀ (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1 (heval_prod l₂ h2)
      -- Step 6: `groupGalOrbitsAux` on `geomFactors`:
      have hgal_roots : ∀ σ ∈ sd.galElems,
          (MK.polyToF sd.minpoly).eval₂ (AdjoinRoot.of (MK.polyToF sd.minpoly)) (ML.toF σ) = 0 := by
        intro σ hσ
        rw [← Polynomial.eval_map, hgal_split]
        obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hσ
          (f := fun g => Polynomial.X - Polynomial.C (ML.toF g)))
        rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
      have hgeom_closed : ∀ g ∈ geomFactors, ∀ σ ∈ sd.galElems,
          ∃ g' ∈ geomFactors, ML.bivToF (bivGalApply K sd.minpoly σ g) = ML.bivToF g' := by
        intro g hg σ hσ
        have hg_sp := hgeom_all g hg
        have ⟨_, hgσ_eq⟩ := bivGalApply_spec MK hm_v hm_mon (hgal_v σ hσ) (hgal_roots σ hσ) hg_sp.1
        let φ := (adjoinRootEnd (MK.polyToF sd.minpoly) (ML.toF σ) (hgal_roots σ hσ)).toRingHom
        have hFmonL_fix : (ML.bivToF FmonL).map (Polynomial.mapRingHom φ) = ML.bivToF FmonL := by
          rw [hFmonL_eq, Polynomial.map_map, Polynomial.mapRingHom_comp]
          have hcomp : φ.comp ι = ι := RingHom.ext fun a =>
            (adjoinRootEnd (MK.polyToF sd.minpoly) (ML.toF σ) (hgal_roots σ hσ)).commutes a
          rw [hcomp]
        have hg_dvd : ML.bivToF g ∣ ML.bivToF FmonL := by
          rw [← hgeom_prod]; exact List.dvd_prod (List.mem_map_of_mem hg)
        have hgσ_dvd : ML.bivToF (bivGalApply K sd.minpoly σ g) ∣ (geomFactors.map ML.bivToF).prod := by
          rw [hgeom_prod, hgσ_eq, ← hFmonL_fix]
          exact map_dvd (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) hg_dvd
        have hgσ_irred : Irreducible (ML.bivToF (bivGalApply K sd.minpoly σ g)) := by
          rw [hgσ_eq]; exact hg_sp.2.2.2 L φ
        have hgσ_mon : (ML.bivToF (bivGalApply K sd.minpoly σ g)).Monic := by
          rw [hgσ_eq]; exact hg_sp.2.1.map _
        have hprime : Prime (ML.bivToF (bivGalApply K sd.minpoly σ g)) :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp hgσ_irred
        have hex_dvd_list : ∀ (ps : List (Polynomial (Polynomial L))),
            ML.bivToF (bivGalApply K sd.minpoly σ g) ∣ ps.prod →
            ∃ p ∈ ps, ML.bivToF (bivGalApply K sd.minpoly σ g) ∣ p := by
          intro ps
          induction ps with
          | nil => intro hd; exact absurd (isUnit_of_dvd_one hd) hprime.not_isUnit
          | cons a tl iht =>
              intro hd
              rw [List.prod_cons] at hd
              rcases hprime.dvd_or_dvd hd with h1 | h2
              · exact ⟨a, by simp, h1⟩
              · obtain ⟨p, hp, hpd⟩ := iht h2
                exact ⟨p, by simp [hp], hpd⟩
        obtain ⟨p, hp_mem, hp_dvd⟩ := hex_dvd_list (geomFactors.map ML.bivToF) hgσ_dvd
        obtain ⟨g', hg'_mem, rfl⟩ := List.mem_map.mp hp_mem
        have hg'_sp := hgeom_all g' hg'_mem
        have hg'_irred : Irreducible (ML.bivToF g') := by
          have h1 := hg'_sp.2.2.2 L (RingHom.id L)
          have hmr : Polynomial.mapRingHom (RingHom.id L) = RingHom.id (Polynomial L) :=
            RingHom.ext fun _ => Polynomial.map_id
          rwa [hmr, Polynomial.map_id] at h1
        have hassoc := hgσ_irred.associated_of_dvd hg'_irred hp_dvd
        exact ⟨g', hg'_mem, Polynomial.eq_of_monic_of_associated hgσ_mon hg'_sp.2.1 hassoc⟩
      set orbitFactors :=
        groupGalOrbitsAux K sd.minpoly sd.galElems (geomFactors.length + 1) geomFactors
      obtain ⟨horb_all, horb_prod⟩ :=
        groupGalOrbitsAux_spec MK hm_v hm_mon hgal_v hgal_roots hgal_nd hgal_len
          (geomFactors.length + 1) geomFactors
          (fun g hg => by
            have h := hgeom_all g hg
            have hir : Irreducible (ML.bivToF g) := by
              have h1 := h.2.2.2 L (RingHom.id L)
              have hmr : Polynomial.mapRingHom (RingHom.id L) = RingHom.id (Polynomial L) :=
                RingHom.ext fun _ => Polynomial.map_id
              rwa [hmr, Polynomial.map_id] at h1
            exact ⟨h.1, h.2.1, hir⟩)
          hgeom_nd hgeom_closed (Nat.lt_succ_self _)
      -- Step 7: Product of `orbitFactors` in `K[X][Z]` equals `FmonK`:
      have horb_prod_K : (orbitFactors.map MK.bivToF).prod = MK.bivToF FmonK := by
        have hinj : Function.Injective (Polynomial.map (Polynomial.mapRingHom ι)) :=
          Polynomial.map_injective _ (Polynomial.map_injective ι (RingHom.injective ι))
        apply hinj
        rw [Polynomial.map_list_prod, List.map_map]
        exact horb_prod.trans (hgeom_prod.trans hFmonL_eq)
      -- Step 8: Substitute `W = D * Z` back and normalize with `polyMonic F`:
      set D_frac := polyFracToFrac D
      obtain ⟨hDfrac_v, hDfrac_eq⟩ := polyFracToFrac_spec hD_v
      have hDfrac_ne : MF.toF D_frac ≠ 0 := by
        rw [hDfrac_eq, ne_eq, polyToRatFunc_eq_zero_iff]; exact hD_nz
      have hfactor_ok : ∀ gK ∈ orbitFactors,
          let raw : Poly (FracMPoly (n + 1)) :=
            gK.zipIdx.map fun (cX, j) => F.mul (polyFracToFrac cX) (F.pow D_frac j)
          MF.PolyValid (polyMonic F raw) ∧
          (MF.polyToF (polyMonic F raw)).Monic ∧
          Irreducible (MF.polyToF (polyMonic F raw)) ∧
          MF.polyToF (polyMonic F raw) =
            Polynomial.C (MF.toF D_frac ^ (MK.bivToF gK).natDegree)⁻¹ *
              scaleZEquiv hDfrac_ne ((MK.bivToF gK).map (polyToRatFunc n)) := by
        intro gK hgK
        obtain ⟨hgK_v, hgK_mon, hgK_irred⟩ := horb_all gK hgK
        obtain ⟨hraw_v, hraw_eq⟩ := scaleBack_spec hDfrac_v hDfrac_ne gK hgK_v
        have hgK_irred_F : Irreducible ((MK.bivToF gK).map (polyToRatFunc n)) :=
          (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
            (K := RatFunc (RatFuncIter n)) hgK_mon.isPrimitive).mp hgK_irred
        have hsc_irred : Irreducible (scaleZEquiv hDfrac_ne ((MK.bivToF gK).map (polyToRatFunc n))) :=
          (MulEquiv.irreducible_iff (scaleZEquiv hDfrac_ne).toMulEquiv).mpr hgK_irred_F
        have hlc_raw : (MF.polyToF (gK.zipIdx.map fun (cX, j) =>
            F.mul (polyFracToFrac cX) (F.pow D_frac j))).leadingCoeff =
            MF.toF D_frac ^ (MK.bivToF gK).natDegree := by
          rw [hraw_eq, scaleZEquiv_leadingCoeff, (hgK_mon.map _).leadingCoeff, one_mul,
            hgK_mon.natDegree_map]
        have hlc_ne : (MF.toF D_frac ^ (MK.bivToF gK).natDegree) ≠ 0 := pow_ne_zero _ hDfrac_ne
        have hraw_nz : MF.polyToF (gK.zipIdx.map fun (cX, j) =>
            F.mul (polyFracToFrac cX) (F.pow D_frac j)) ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mp (by rw [hlc_raw]; exact hlc_ne)
        have hmon_eq : MF.polyToF (polyMonic F (gK.zipIdx.map fun (cX, j) =>
            F.mul (polyFracToFrac cX) (F.pow D_frac j))) =
            Polynomial.C (MF.toF D_frac ^ (MK.bivToF gK).natDegree)⁻¹ *
              scaleZEquiv hDfrac_ne ((MK.bivToF gK).map (polyToRatFunc n)) := by
          rw [(MF.polyToF_monic hraw_v hraw_nz).1, hlc_raw, hraw_eq]
        refine ⟨MF.polyValid_monic hraw_v, ?_, ?_, hmon_eq⟩
        · rw [hmon_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            ← hraw_eq, hlc_raw, inv_mul_cancel₀ hlc_ne]
        · rw [hmon_eq]; exact irreducible_C_mul (inv_ne_zero hlc_ne) hsc_irred
      refine ⟨?_, fun _ => ?_⟩
      · intro g hg
        obtain ⟨gK, hgK, rfl⟩ := List.mem_map.mp hg
        have h := hfactor_ok gK hgK
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · have hprod_rhs : ((orbitFactors.map fun gK =>
            polyMonic F (gK.zipIdx.map fun (cX, j) =>
              F.mul (polyFracToFrac cX) (F.pow D_frac j))).map MF.polyToF).prod =
            Polynomial.C (MF.toF D_frac ^ df)⁻¹ *
              scaleZEquiv hDfrac_ne ((MK.bivToF FmonK).map (polyToRatFunc n)) := by
          have hmon_list : ∀ (l : List (Poly (Poly (FracMPoly n)))),
              (∀ gK ∈ l, gK ∈ orbitFactors) → (l.map MK.bivToF).prod.Monic := by
            intro l
            induction l with
            | nil => intro _; exact Polynomial.monic_one
            | cons a b ihb =>
                intro hl
                rw [List.map_cons, List.prod_cons]
                exact (horb_all a (hl a (by simp))).2.1.mul
                  (ihb fun x hx => hl x (by simp [hx]))
          have hgen : ∀ (l : List (Poly (Poly (FracMPoly n)))), (∀ gK ∈ l, gK ∈ orbitFactors) →
              ((l.map fun gK => polyMonic F (gK.zipIdx.map fun (cX, j) =>
                F.mul (polyFracToFrac cX) (F.pow D_frac j))).map MF.polyToF).prod =
              Polynomial.C (MF.toF D_frac ^ (l.map MK.bivToF).prod.natDegree)⁻¹ *
                scaleZEquiv hDfrac_ne (((l.map MK.bivToF).prod).map (polyToRatFunc n)) := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons gK tl iht =>
                intro hl
                have h1 := hfactor_ok gK (hl gK (by simp))
                have h2 := iht (fun x hx => hl x (by simp [hx]))
                have hmon_gK := (horb_all gK (hl gK (by simp))).2.1
                have hmon_tl := hmon_list tl (fun x hx => hl x (by simp [hx]))
                simp only [List.map_cons, List.prod_cons, h1.2.2.2, h2, Polynomial.map_mul,
                  map_mul]
                rw [Polynomial.natDegree_mul hmon_gK.ne_zero hmon_tl.ne_zero, pow_add,
                  mul_inv, map_mul]
                ring
          rw [hgen orbitFactors (fun _ h => h), horb_prod_K, hFmonK_deg]
        rw [hprod_rhs]
        ext j
        rw [Polynomial.coeff_C_mul, scaleZEquiv_coeff, Polynomial.coeff_map]
        have hFbiv_j : (polyToRatFunc n) ((MK.bivToF Fbiv).coeff j) =
            mpToF (n + 1) (sf.foldl (fun acc g => mpMul (n + 1) acc g.den) (mpOne (n + 1))) *
              (MF.polyToF sf).coeff j := by
          have h := congrArg (fun p : Polynomial (RatFuncIter (n + 1)) => p.coeff j) hFbiv_map
          simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using h
        have hD_val_eq : MF.toF D_frac =
            mpToF (n + 1) (sf.foldl (fun acc g => mpMul (n + 1) acc g.den) (mpOne (n + 1))) := by
          rw [hDfrac_eq, hD_coeff]
          have h := congrArg (fun p : Polynomial (RatFuncIter (n + 1)) => p.coeff df) hFbiv_map
          simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h
          have hlc_sf : (MF.polyToF sf).coeff df = 1 := by
            rw [← hdf_eq]; exact hsf_mon.leadingCoeff
          rw [hlc_sf, mul_one] at h
          exact h
        by_cases hlt : j < df
        · rw [hFmonK_cj j hlt, map_mul, map_pow, ← hDfrac_eq, hFbiv_j, ← hD_val_eq]
          have hsplit : df = (df - 1 - j) + 1 + j := by omega
          have hne_p : MF.toF D_frac ^ df ≠ 0 := pow_ne_zero df hDfrac_ne
          calc (MF.toF D_frac ^ df)⁻¹ *
                (MF.toF D_frac * (MF.polyToF sf).coeff j * MF.toF D_frac ^ (df - 1 - j) *
                  MF.toF D_frac ^ j)
              = (MF.toF D_frac ^ df)⁻¹ *
                  (MF.toF D_frac ^ ((df - 1 - j) + 1 + j) * (MF.polyToF sf).coeff j) := by
                rw [pow_add, pow_add, pow_one]; ring
            _ = (MF.polyToF sf).coeff j := by
                rw [← hsplit, ← mul_assoc, inv_mul_cancel₀ hne_p, one_mul]
        · by_cases heq : j = df
          · subst heq
            rw [hFmonK_cdf, map_one, one_mul, inv_mul_cancel₀ (pow_ne_zero df hDfrac_ne),
              ← hdf_eq]
            exact hsf_mon.leadingCoeff.symm
          · have hgt : df < j := by omega
            have h1 : (MK.bivToF FmonK).coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hFmonK_deg]; exact hgt)
            have h2 : (MF.polyToF sf).coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdf_eq]; exact hgt)
            rw [h1, h2, map_zero, zero_mul, mul_zero]

/-- **Main Specification of `factorPolyFrac`**:
For every `n : ℕ`, `factorPolyFrac n` is a complete, sound squarefree-part factorizer over
`RatFuncIter n` = `ℚ(x₁, …, x_n)`. -/
theorem factorPolyFrac_spec : ∀ n : ℕ, IsFactorizer (fracMPolyModel n) (factorPolyFrac n)
  | 0 => factorPolyFrac_zero
  | n + 1 => factorPolyFrac_step n (factorPolyFrac_spec n)

/-- **Main Specification of `splittingFieldFrac`**:
Immediate corollary of `splittingFieldGen_spec` and `factorPolyFrac_spec`. -/
theorem splittingFieldFrac_spec (n : ℕ) {f : Poly (FracMPoly n)}
    (hf_v : (fracMPolyModel n).PolyValid f) (hf_nz : (fracMPolyModel n).polyToF f ≠ 0)
    {sd : SplitDataGen (FracMPoly n)} (hsd : splittingFieldFrac n f = sd) :
    let MK := fracMPolyModel n
    let sf := polySqfreePart (fracMPolyField n) f
    ∃ (hm_v : MK.PolyValid sd.minpoly) (hm_irred : Irreducible (MK.polyToF sd.minpoly)),
      haveI : Fact (Irreducible (MK.polyToF sd.minpoly)) := ⟨hm_irred⟩
      let ML := MK.extFieldModel sd.minpoly hm_v
      (MK.polyToF sd.minpoly).Monic ∧
      (∀ r ∈ sd.roots, ML.valid r) ∧
      (MK.polyToF sf).map (AdjoinRoot.of (MK.polyToF sd.minpoly)) =
        (sd.roots.map fun r =>
          (Polynomial.X : Polynomial (AdjoinRoot (MK.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF r)).prod ∧
      (sd.roots.map ML.toF).Nodup ∧
      (∀ g ∈ sd.galElems, ML.valid g) ∧
      (MK.polyToF sd.minpoly).map (AdjoinRoot.of (MK.polyToF sd.minpoly)) =
        (sd.galElems.map fun g =>
          (Polynomial.X : Polynomial (AdjoinRoot (MK.polyToF sd.minpoly))) -
            Polynomial.C (ML.toF g)).prod ∧
      (sd.galElems.map ML.toF).Nodup ∧
      sd.galElems.length = (MK.polyToF sd.minpoly).natDegree ∧
      AdjoinRoot.root (MK.polyToF sd.minpoly) ∈
        Subring.closure
          (Set.range (AdjoinRoot.of (MK.polyToF sd.minpoly)) ∪
            {x | x ∈ sd.roots.map ML.toF}) :=
  (fracMPolyModel n).splittingFieldGen_spec (factorPolyFrac_spec n) hf_v hf_nz hsd

end FODecide.FinFields
