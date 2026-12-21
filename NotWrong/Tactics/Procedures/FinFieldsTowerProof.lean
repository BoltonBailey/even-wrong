/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTower
public import NotWrong.Tactics.Procedures.FinFieldsFuncFieldProof
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Correctness of Generic Rational Function Field & Triangular Tower Factorization

Proves:
1. `ratFuncModel M : CompFieldModel (ratFuncField K) (RatFunc F)` for any `CompFieldModel K F`.
2. `factorPolyRatFunc_spec`: `IsFactorizer (ratFuncModel M) (factorPolyRatFunc K factorK)` for
   any characteristic-0 `CompFieldModel K F` and factorizer `factorK`.
3. `TowerWF`: inductive well-formedness relation pairing a `BaseTower α₀ s` with its
   mathematical function field `F` and `CompFieldModel (B.field K₀) F`, giving immediate
   5-line proofs of `TowerWF.charZero`, `TowerWF.factor_spec`, and `TowerWF.split_spec`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: `ratFuncModel` for `K(X)` over any `CompFieldModel K F` -/

section RatFuncModel

variable {α : Type} {K : CompField α} {F : Type*} [Field F]

/-- Canonical embedding `F[X] →+* RatFunc F`. -/
noncomputable abbrev polyToRF (F : Type*) [Field F] : Polynomial F →+* RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F)

lemma polyToRF_injective : Function.Injective (polyToRF F) :=
  IsFractionRing.injective (Polynomial F) (RatFunc F)

lemma polyToRF_eq_zero_iff (p : Polynomial F) : polyToRF F p = 0 ↔ p = 0 :=
  ⟨fun h => polyToRF_injective (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩

/-- `CompFieldModel` for `ratFuncField K` modeling `RatFunc F`. -/
noncomputable def ratFuncModel (M : CompFieldModel K F) :
    CompFieldModel (ratFuncField K) (RatFunc F) where
  valid x := M.PolyValid x.num ∧ M.PolyValid x.den ∧ M.polyToF x.den ≠ 0
  toF x := polyToRF F (M.polyToF x.num) / polyToRF F (M.polyToF x.den)
  valid_zero := ⟨by intro c hc; simp [ratFuncField, rfZero] at hc,
    M.polyValid_one, by dsimp only [ratFuncField, rfZero]; rw [M.polyToF_one]; exact one_ne_zero⟩
  toF_zero := by simp [ratFuncField, rfZero, CompFieldModel.polyToF]
  valid_one := ⟨M.polyValid_one, M.polyValid_one,
    by dsimp only [ratFuncField, rfOne]; rw [M.polyToF_one]; exact one_ne_zero⟩
  toF_one := by simp [ratFuncField, rfOne, M.polyToF_one]
  valid_add := by
    rintro a b ⟨han, had, had0⟩ ⟨hbn, hbd, hbd0⟩
    change (if polyIsZero K a.num then b
      else if polyIsZero K b.num then a
      else ⟨polyAdd K (polyMul K a.num b.den) (polyMul K b.num a.den),
            polyMul K a.den b.den⟩) |> fun r =>
      M.PolyValid r.num ∧ M.PolyValid r.den ∧ M.polyToF r.den ≠ 0
    split_ifs
    · exact ⟨hbn, hbd, hbd0⟩
    · exact ⟨han, had, had0⟩
    · refine ⟨M.polyValid_add (M.polyValid_mul han hbd) (M.polyValid_mul hbn had),
        M.polyValid_mul had hbd, ?_⟩
      rw [M.polyToF_mul had hbd]
      exact mul_ne_zero had0 hbd0
  toF_add := by
    rintro a b ⟨han, had, had0⟩ ⟨hbn, hbd, hbd0⟩
    have had0' : polyToRF F (M.polyToF a.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp had0
    have hbd0' : polyToRF F (M.polyToF b.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp hbd0
    dsimp only [ratFuncField]
    split_ifs with ha0 hb0
    · have ha_z : M.polyToF a.num = 0 := (M.polyIsZero_iff han).mp ha0
      simp [ha_z]
    · have hb_z : M.polyToF b.num = 0 := (M.polyIsZero_iff hbn).mp hb0
      simp [hb_z]
    · rw [M.polyToF_add (M.polyValid_mul han hbd) (M.polyValid_mul hbn had),
        M.polyToF_mul han hbd, M.polyToF_mul hbn had, M.polyToF_mul had hbd]
      simp only [map_add, map_mul]
      field_simp [had0', hbd0']
  valid_sub := by
    rintro a b ⟨han, had, had0⟩ ⟨hbn, hbd, hbd0⟩
    dsimp only [ratFuncField]
    split_ifs
    · exact ⟨han, had, had0⟩
    · refine ⟨M.polyValid_sub (M.polyValid_mul han hbd) (M.polyValid_mul hbn had),
        M.polyValid_mul had hbd, ?_⟩
      rw [M.polyToF_mul had hbd]
      exact mul_ne_zero had0 hbd0
  toF_sub := by
    rintro a b ⟨han, had, had0⟩ ⟨hbn, hbd, hbd0⟩
    have had0' : polyToRF F (M.polyToF a.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp had0
    have hbd0' : polyToRF F (M.polyToF b.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp hbd0
    dsimp only [ratFuncField]
    split_ifs with hb0
    · have hb_z : M.polyToF b.num = 0 := (M.polyIsZero_iff hbn).mp hb0
      simp [hb_z]
    · rw [M.polyToF_sub (M.polyValid_mul han hbd) (M.polyValid_mul hbn had),
        M.polyToF_mul han hbd, M.polyToF_mul hbn had, M.polyToF_mul had hbd]
      simp only [map_sub, map_mul]
      field_simp [had0', hbd0']
  valid_neg := by
    rintro a ⟨han, had, had0⟩
    exact ⟨M.polyValid_neg han, had, had0⟩
  toF_neg := by
    rintro a ⟨han, _, _⟩
    dsimp only [ratFuncField]
    rw [M.polyToF_neg han, map_neg, neg_div]
  valid_mul := by
    rintro a b ⟨han, had, had0⟩ ⟨hbn, hbd, hbd0⟩
    dsimp only [ratFuncField]
    split_ifs
    · exact ⟨by intro c hc; simp [rfZero] at hc, M.polyValid_one,
        by dsimp only [rfZero]; rw [M.polyToF_one]; exact one_ne_zero⟩
    · refine ⟨M.polyValid_mul han hbn, M.polyValid_mul had hbd, ?_⟩
      rw [M.polyToF_mul had hbd]
      exact mul_ne_zero had0 hbd0
  toF_mul := by
    rintro a b ⟨han, had, _⟩ ⟨hbn, hbd, _⟩
    dsimp only [ratFuncField]
    split_ifs with hab
    · simp only [Bool.or_eq_true] at hab
      rcases hab with ha0 | hb0
      · have ha_z : M.polyToF a.num = 0 := (M.polyIsZero_iff han).mp ha0
        simp [rfZero, CompFieldModel.polyToF, ha_z]
      · have hb_z : M.polyToF b.num = 0 := (M.polyIsZero_iff hbn).mp hb0
        simp [rfZero, CompFieldModel.polyToF, hb_z]
    · rw [M.polyToF_mul han hbn, M.polyToF_mul had hbd]
      simp only [map_mul, div_mul_div_comm]
  valid_inv := by
    rintro a ⟨han, had, _⟩
    dsimp only [ratFuncField]
    split_ifs with ha0
    · exact ⟨by intro c hc; simp [rfZero] at hc, M.polyValid_one,
        by dsimp only [rfZero]; rw [M.polyToF_one]; exact one_ne_zero⟩
    · refine ⟨had, han, ?_⟩
      intro h0
      exact ha0 ((M.polyIsZero_iff han).mpr h0)
  toF_inv := by
    rintro a ⟨han, _, _⟩
    dsimp only [ratFuncField]
    split_ifs with ha0
    · have ha_z : M.polyToF a.num = 0 := (M.polyIsZero_iff han).mp ha0
      simp [rfZero, CompFieldModel.polyToF, ha_z]
    · simp [inv_div]
  isZero_iff := by
    rintro a ⟨han, _, had0⟩
    have had0' : polyToRF F (M.polyToF a.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp had0
    dsimp only [ratFuncField]
    rw [M.polyIsZero_iff han, div_eq_zero_iff, polyToRF_eq_zero_iff]
    exact ⟨Or.inl, fun h => h.resolve_right had0'⟩
  eq_iff := by
    rintro a b ⟨han, had, had0⟩ ⟨hbn, hbd, hbd0⟩
    have had0' : polyToRF F (M.polyToF a.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp had0
    have hbd0' : polyToRF F (M.polyToF b.den) ≠ 0 :=
      mt (polyToRF_eq_zero_iff _).mp hbd0
    dsimp only [ratFuncField]
    rw [M.polyIsZero_iff (M.polyValid_sub (M.polyValid_mul han hbd) (M.polyValid_mul hbn had)),
      M.polyToF_sub (M.polyValid_mul han hbd) (M.polyValid_mul hbn had),
      M.polyToF_mul han hbd, M.polyToF_mul hbn had, sub_eq_zero,
      ← polyToRF_injective.eq_iff, map_mul, map_mul, div_eq_div_iff had0' hbd0']

lemma rfOfPoly_spec (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) :
    (ratFuncModel M).valid (rfOfPoly K p) ∧
    (ratFuncModel M).toF (rfOfPoly K p) = polyToRF F (M.polyToF p) := by
  refine ⟨⟨M.polyValid_trim hp, M.polyValid_one,
    by dsimp only [rfOfPoly]; rw [M.polyToF_one]; exact one_ne_zero⟩, ?_⟩
  simp [ratFuncModel, rfOfPoly, M.polyToF_trim hp, M.polyToF_one]

lemma rfC_spec (M : CompFieldModel K F) {a : α} (ha : M.valid a) :
    (ratFuncModel M).valid (rfC K a) ∧
    (ratFuncModel M).toF (rfC K a) = polyToRF F (Polynomial.C (M.toF a)) := by
  refine ⟨⟨M.polyValid_C ha, M.polyValid_one,
    by dsimp only [rfC]; rw [M.polyToF_one]; exact one_ne_zero⟩, ?_⟩
  simp [ratFuncModel, rfC, M.polyToF_C ha, M.polyToF_one]

lemma rfX_spec (M : CompFieldModel K F) :
    (ratFuncModel M).valid (rfX K) ∧
    (ratFuncModel M).toF (rfX K) = polyToRF F Polynomial.X := by
  refine ⟨⟨M.polyValid_X, M.polyValid_one,
    by dsimp only [rfX]; rw [M.polyToF_one]; exact one_ne_zero⟩, ?_⟩
  simp [ratFuncModel, rfX, M.polyToF_X, M.polyToF_one]

/-! ## Section 2: `rfClearDenom`, `rfEvalBase`, `rfFindGoodBasePtAux` -/

/-- Exact specification of `rfClearDenom.go`: clears all denominators by multiplying by
`pref * ∏_{g ∈ l} g.den`. -/
lemma rfClearDenom_go_exact (M : CompFieldModel K F)
    (l : List (RatFuncPoly α)) (hl : (ratFuncModel M).PolyValid l)
    (pref : Poly α) (hpref_v : M.PolyValid pref) (hpref_ne : M.polyToF pref ≠ 0) :
    let res := rfClearDenom.go K pref l
    M.BivValid res ∧
    res.length = l.length ∧
    (M.bivToF res).map (polyToRF F) =
      Polynomial.C (polyToRF F (M.polyToF pref * (l.map fun g => M.polyToF g.den).prod)) *
        (ratFuncModel M).polyToF l := by
  have hfold : ∀ (r : List (RatFuncPoly α)) (acc : Poly α),
      (ratFuncModel M).PolyValid r → M.PolyValid acc → M.polyToF acc ≠ 0 →
      M.PolyValid (r.foldl (fun a g => polyMul K a g.den) acc) ∧
      M.polyToF (r.foldl (fun a g => polyMul K a g.den) acc) =
        M.polyToF acc * (r.map fun g => M.polyToF g.den).prod := by
    intro r
    induction r with
    | nil => intro acc _ ha _; exact ⟨ha, by simp⟩
    | cons x xs ihx =>
        intro acc hrx ha ha0
        have hx := hrx x (by simp)
        have hxs : (ratFuncModel M).PolyValid xs := fun y hy => hrx y (by simp [hy])
        have ha' : M.PolyValid (polyMul K acc x.den) := M.polyValid_mul ha hx.2.1
        have ha0' : M.polyToF (polyMul K acc x.den) ≠ 0 := by
          rw [M.polyToF_mul ha hx.2.1]; exact mul_ne_zero ha0 hx.2.2
        obtain ⟨hv, heq⟩ := ihx (polyMul K acc x.den) hxs ha' ha0'
        refine ⟨hv, ?_⟩
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, heq, M.polyToF_mul ha hx.2.1]
        ring
  induction l generalizing pref with
  | nil =>
      refine ⟨by intro c hc; simp [rfClearDenom.go] at hc, by simp [rfClearDenom.go],
        by simp [rfClearDenom.go, CompFieldModel.bivToF, CompFieldModel.polyToF]⟩
  | cons c rest ih =>
      obtain ⟨hcn, hcd, hcd0⟩ := hl c (by simp)
      have hrest_v : (ratFuncModel M).PolyValid rest := fun x hx => hl x (by simp [hx])
      obtain ⟨hsuff_v, hsuff_eq⟩ := hfold rest (polyOne K) hrest_v M.polyValid_one
        (by rw [M.polyToF_one]; exact one_ne_zero)
      rw [M.polyToF_one, one_mul] at hsuff_eq
      have hnext_v : M.PolyValid (polyMul K pref c.den) := M.polyValid_mul hpref_v hcd
      have hnext_ne : M.polyToF (polyMul K pref c.den) ≠ 0 := by
        rw [M.polyToF_mul hpref_v hcd]; exact mul_ne_zero hpref_ne hcd0
      obtain ⟨hrec_v, hrec_len, hrec_eq⟩ := ih hrest_v (polyMul K pref c.den) hnext_v hnext_ne
      have hhd_v : M.PolyValid (polyMul K c.num (polyMul K pref
          (rest.foldl (fun acc g => polyMul K acc g.den) (polyOne K)))) :=
        M.polyValid_mul hcn (M.polyValid_mul hpref_v hsuff_v)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [rfClearDenom.go, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hhd_v
        · exact hrec_v x hx'
      · simp [rfClearDenom.go, hrec_len]
      · simp only [rfClearDenom.go, CompFieldModel.bivToF_cons, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, hrec_eq,
          CompFieldModel.polyToF_cons, List.map_cons, List.prod_cons]
        rw [M.polyToF_mul hcn (M.polyValid_mul hpref_v hsuff_v),
          M.polyToF_mul hpref_v hsuff_v, hsuff_eq, M.polyToF_mul hpref_v hcd]
        have hcd0' : polyToRF F (M.polyToF c.den) ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hcd0
        have h1 : polyToRF F (M.polyToF c.num * (M.polyToF pref * (rest.map fun g => M.polyToF g.den).prod)) =
            polyToRF F (M.polyToF pref * (M.polyToF c.den * (rest.map fun g => M.polyToF g.den).prod)) *
              (ratFuncModel M).toF c := by
          simp only [ratFuncModel, map_mul]
          field_simp [hcd0']
        rw [h1, map_mul]
        have h2 : M.polyToF pref * M.polyToF c.den * (rest.map fun g => M.polyToF g.den).prod =
            M.polyToF pref * (M.polyToF c.den * (rest.map fun g => M.polyToF g.den).prod) := by ring
        rw [h2]
        ring

lemma rfClearDenom_spec (M : CompFieldModel K F)
    {f : Poly (RatFuncPoly α)} (hf : (ratFuncModel M).PolyValid f) :
    M.BivValid (rfClearDenom K f) ∧
    (rfClearDenom K f).length = f.length ∧
    ∃ D : Polynomial F, D ≠ 0 ∧
      (M.bivToF (rfClearDenom K f)).map (polyToRF F) =
        Polynomial.C (polyToRF F D) * (ratFuncModel M).polyToF f := by
  have hprod_ne : ∀ r : List (RatFuncPoly α), (ratFuncModel M).PolyValid r →
      (r.map fun g => M.polyToF g.den).prod ≠ 0 := by
    intro r hr
    induction r with
    | nil => simp
    | cons x xs ihx =>
        rw [List.map_cons, List.prod_cons]
        exact mul_ne_zero (hr x (by simp)).2.2 (ihx fun y hy => hr y (by simp [hy]))
  obtain ⟨hv, hlen, heq⟩ := rfClearDenom_go_exact M f hf (polyOne K) M.polyValid_one
    (by rw [M.polyToF_one]; exact one_ne_zero)
  rw [M.polyToF_one, one_mul] at heq
  exact ⟨hv, hlen, _, hprod_ne f hf, heq⟩

lemma rfEvalBase_spec (M : CompFieldModel K F)
    {P : Poly (Poly α)} (hP : M.BivValid P) {a₀ : α} (ha₀ : M.valid a₀) :
    M.PolyValid (rfEvalBase K P a₀) ∧
    M.polyToF (rfEvalBase K P a₀) =
      (M.bivToF P).map (Polynomial.evalRingHom (M.toF a₀)) := by
  have hmap : ∀ l : Poly (Poly α), M.BivValid l →
      M.PolyValid (l.map fun c => polyEval K c a₀) ∧
      M.polyToF (l.map fun c => polyEval K c a₀) =
        (M.bivToF l).map (Polynomial.evalRingHom (M.toF a₀)) := by
    intro l
    induction l with
    | nil =>
        intro _
        exact ⟨by intro c hc; simp at hc,
          by simp [CompFieldModel.bivToF, CompFieldModel.polyToF]⟩
    | cons a rest ih =>
        intro hl
        have ha := hl a (by simp)
        have ⟨hrv, hreq⟩ := ih (fun c hc => hl c (by simp [hc]))
        have ⟨hev_eq, hev_v⟩ := M.polyToF_eval ha ha₀
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hev_v
          · exact hrv c hc'
        · simp only [List.map_cons, CompFieldModel.polyToF_cons, CompFieldModel.bivToF_cons,
            Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
            Polynomial.coe_evalRingHom, hev_eq, hreq]
  obtain ⟨hmv, hmeq⟩ := hmap P hP
  exact ⟨M.polyValid_trim hmv, by rw [rfEvalBase, M.polyToF_trim hmv, hmeq]⟩

lemma rfFindGoodBasePtAux_spec [CharZero F] (M : CompFieldModel K F)
    {Fbiv : Poly (Poly α)} (hF : M.BivValid Fbiv)
    {df : ℕ} (hdf : 2 ≤ df)
    (hdeg : (M.bivToF Fbiv).natDegree = df)
    (hsep : IsCoprime ((M.bivToF Fbiv).map (polyToRF F))
      (Polynomial.derivative ((M.bivToF Fbiv).map (polyToRF F))))
    {fuel start : ℕ}
    (hfuel : (2 * df - 1) * (Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0) +
      (Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0) + 1 ≤ fuel) :
    let k := rfFindGoodBasePtAux K Fbiv df fuel start
    let fa := rfEvalBase K Fbiv (K.ofNat k)
    (M.polyToF fa).natDegree = df ∧ M.polyToF fa ≠ 0 ∧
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
  set lcP : Polynomial F := P.leadingCoeff
  have hlc_ne : lcP ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hlc_dX : lcP.natDegree ≤ dX := hP_dX P.natDegree
  set R : Polynomial F := Polynomial.resultant P (Polynomial.derivative P) df (df - 1)
  have hR_deg : R.natDegree ≤ (2 * df - 1) * dX := by
    have h1 := natDegree_resultant_le P (Polynomial.derivative P) df (df - 1) dX hP_dX hP'_dX
    have h2 : df + (df - 1) = 2 * df - 1 := by omega
    rwa [h2] at h1
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hmap : polyToRF F R = 0 := by rw [hR0, map_zero]
    have hmap_eq : polyToRF F R =
        Polynomial.resultant (P.map (polyToRF F))
          (Polynomial.derivative (P.map (polyToRF F))) df (df - 1) := by
      dsimp only [R]
      rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
    rw [hmap_eq] at hmap
    have hPmap_deg : (P.map (polyToRF F)).natDegree = df := by
      rw [Polynomial.natDegree_map_eq_of_injective polyToRF_injective, hP_deg]
    have hP'map_deg : (Polynomial.derivative (P.map (polyToRF F))).natDegree = df - 1 := by
      rw [Polynomial.natDegree_derivative, hPmap_deg]
    have hne := Polynomial.resultant_ne_zero (P.map (polyToRF F))
      (Polynomial.derivative (P.map (polyToRF F))) hsep
    rw [hPmap_deg, hP'map_deg] at hne
    exact hne hmap
  set bad : Polynomial F := lcP * R
  have hbad_ne : bad ≠ 0 := mul_ne_zero hlc_ne hR_ne
  have hbad_deg : bad.natDegree ≤ (2 * df - 1) * dX + dX := by
    calc (lcP * R).natDegree ≤ lcP.natDegree + R.natDegree := Polynomial.natDegree_mul_le
      _ ≤ dX + (2 * df - 1) * dX := add_le_add hlc_dX hR_deg
      _ = (2 * df - 1) * dX + dX := add_comm _ _
  have hgood_of_ne : ∀ k : ℕ, bad.eval (k : F) ≠ 0 →
      let fa := rfEvalBase K Fbiv (K.ofNat k)
      (polyDeg K fa == df && isSqfreeGen K fa) = true := by
    intro k hk
    have hlc_k : lcP.eval (k : F) ≠ 0 := fun h0 => hk (by simp [bad, h0])
    have hR_k : R.eval (k : F) ≠ 0 := fun h0 => hk (by simp [bad, h0])
    have hofNat_v : M.valid (K.ofNat k) := M.valid_ofNat k
    have hofNat_eq : M.toF (K.ofNat k) = (k : F) := M.toF_ofNat k
    obtain ⟨hfa_v, hfa_eq⟩ := rfEvalBase_spec M hF hofNat_v
    rw [hofNat_eq] at hfa_eq
    set ev := Polynomial.evalRingHom (k : F)
    have hfa_deg : (M.polyToF (rfEvalBase K Fbiv (K.ofNat k))).natDegree = df := by
      rw [hfa_eq]
      have hlc_ev : ev P.leadingCoeff ≠ 0 := by simpa [ev, lcP] using hlc_k
      have hle : (P.map ev).natDegree ≤ df := Polynomial.natDegree_map_le.trans hP_deg.le
      have hge : df ≤ (P.map ev).natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, ← hP_deg, ← Polynomial.leadingCoeff]
        exact hlc_ev
      exact le_antisymm hle hge
    have hfa_nz : M.polyToF (rfEvalBase K Fbiv (K.ofNat k)) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hfa_deg; omega
    have hfa_cop : IsCoprime (M.polyToF (rfEvalBase K Fbiv (K.ofNat k)))
        (Polynomial.derivative (M.polyToF (rfEvalBase K Fbiv (K.ofNat k)))) := by
      rw [hfa_eq]
      have hmap_R : ev R =
          Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)) df (df - 1) := by
        dsimp only [R]
        rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
      have hdeg1 : (P.map ev).natDegree = df := by rw [← hfa_eq]; exact hfa_deg
      have hdeg2 : (Polynomial.derivative (P.map ev)).natDegree = df - 1 := by
        rw [Polynomial.natDegree_derivative, hdeg1]
      have hres_ne : Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)) ≠ 0 := by
        change Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev))
          (P.map ev).natDegree (Polynomial.derivative (P.map ev)).natDegree ≠ 0
        rw [hdeg1, hdeg2, ← hmap_R]
        simpa [ev] using hR_k
      obtain ⟨a, b, _, _, hab⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant (P.map ev) (Polynomial.derivative (P.map ev))
          le_rfl le_rfl (Or.inl (by omega))
      have hunit : IsUnit (Polynomial.C (Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev)))) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hres_ne)
      obtain ⟨u, hu⟩ := hunit.exists_left_inv
      refine ⟨u * a, u * b, ?_⟩
      calc u * a * P.map ev + u * b * Polynomial.derivative (P.map ev)
          = u * (P.map ev * a + Polynomial.derivative (P.map ev) * b) := by ring
        _ = u * Polynomial.C (Polynomial.resultant (P.map ev) (Polynomial.derivative (P.map ev))) := by rw [hab]
        _ = 1 := hu
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [← M.polyToF_natDegree hfa_v, hfa_deg], (isSqfreeGen_iff M hfa_v).mpr ⟨hfa_nz, hfa_cop⟩⟩
  have hret_spec : ∀ fuel' start',
      (∃ j < fuel', bad.eval ((start' + j : ℕ) : F) ≠ 0) →
      let k := rfFindGoodBasePtAux K Fbiv df fuel' start'
      let fa := rfEvalBase K Fbiv (K.ofNat k)
      (polyDeg K fa == df && isSqfreeGen K fa) = true := by
    intro fuel'
    induction fuel' with
    | zero => intro _ ⟨j, hj, _⟩; omega
    | succ f ih =>
        intro s ⟨j, hj, hne⟩
        dsimp only [rfFindGoodBasePtAux]
        split_ifs with hcond
        · exact hcond
        · apply ih (s + 1)
          cases j with
          | zero =>
              exfalso
              have htrue := hgood_of_ne s (by simpa using hne)
              exact hcond htrue
          | succ j' =>
              exact ⟨j', by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hne⟩
  have hex : ∃ j < fuel, bad.eval ((start + j : ℕ) : F) ≠ 0 := by
    by_contra hall
    push Not at hall
    let S : Finset F := (Finset.range fuel).image (fun j => ((start + j : ℕ) : F))
    have hS_card : S.card = fuel := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range fuel
      · intro a b hab
        have h1 : start + a = start + b := Nat.cast_injective hab
        omega
    have hS_sub : S ⊆ bad.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hbad_ne, Polynomial.IsRoot]
      exact hall j (Finset.mem_range.mp hj)
    have hcard_le : S.card ≤ bad.natDegree := by
      calc S.card ≤ bad.roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ bad.roots.card := Multiset.toFinset_card_le _
        _ ≤ bad.natDegree := Polynomial.card_roots' bad
    omega
  have htrue := hret_spec fuel start hex
  simp only [Bool.and_eq_true, beq_iff_eq] at htrue
  have hk_v : M.valid (K.ofNat (rfFindGoodBasePtAux K Fbiv df fuel start)) := M.valid_ofNat _
  have hfa_v : M.PolyValid (rfEvalBase K Fbiv (K.ofNat (rfFindGoodBasePtAux K Fbiv df fuel start))) :=
    (rfEvalBase_spec M hF hk_v).1
  have ⟨hfa_nz, hfa_cop⟩ := (isSqfreeGen_iff M hfa_v).mp htrue.2
  exact ⟨by rw [M.polyToF_natDegree hfa_v]; exact htrue.1, hfa_nz, hfa_cop⟩

/-! ## Section 3: Generic `scaleBack_rf_spec`, `buildFmonK_rf_spec`, and `factorPolyRatFunc_spec` -/

lemma scaleBack_rf_spec (M : CompFieldModel K F)
    {D_rf : RatFuncPoly α}
    (hD_v : (ratFuncModel M).valid D_rf)
    (hD_ne : (ratFuncModel M).toF D_rf ≠ 0)
    (gK : Poly (Poly α)) (hgK_v : M.BivValid gK) :
    let RF := ratFuncField K
    let raw : Poly (RatFuncPoly α) :=
      gK.zipIdx.map fun (cX, j) => RF.mul (rfOfPoly K cX) (RF.pow D_rf j)
    (ratFuncModel M).PolyValid raw ∧
    (ratFuncModel M).polyToF raw =
      scaleZEquiv hD_ne ((M.bivToF gK).map (polyToRF F)) := by
  let MF := ratFuncModel M
  let RF := ratFuncField K
  suffices h : ∀ (l : Poly (Poly α)) (k : ℕ), M.BivValid l →
      let raw : Poly (RatFuncPoly α) :=
        (l.zipIdx k).map fun (cX, j) => RF.mul (rfOfPoly K cX) (RF.pow D_rf j)
      MF.PolyValid raw ∧
      MF.polyToF raw =
        Polynomial.C (MF.toF D_rf ^ k) *
          scaleZEquiv hD_ne ((M.bivToF l).map (polyToRF F)) by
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
      have ⟨hpf_v, hpf_eq⟩ := rfOfPoly_spec M hcX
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
        have hmul_eq : MF.toF (RF.mul (rfOfPoly K cX) (RF.pow D_rf k)) =
            polyToRF F (M.polyToF cX) * MF.toF D_rf ^ k := by
          rw [MF.toF_mul hpf_v hpow_v, hpf_eq, hpow_eq]
        rw [hmul_eq]
        have hC_sc : scaleZEquiv hD_ne (Polynomial.C (polyToRF F (M.polyToF cX))) =
            Polynomial.C (polyToRF F (M.polyToF cX)) := Polynomial.C_comp
        have hX_sc : scaleZEquiv hD_ne Polynomial.X = Polynomial.C (MF.toF D_rf) * Polynomial.X :=
          Polynomial.X_comp
        rw [hC_sc, hX_sc, pow_succ, map_mul, map_mul]
        ring

lemma buildFmonK_rf_spec (M : CompFieldModel K F)
    {Fbiv : Poly (Poly α)} (hF_v : M.BivValid Fbiv)
    {df : ℕ} (hdf : 1 ≤ df) (hF_len : Fbiv.length = df + 1)
    {D : Poly α} (hD_eq : D = Fbiv.getLastD (polyOne K)) :
    let FmonK : Poly (Poly α) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K
        else polyMul K c (polyPow K D (df - 1 - j))
    M.BivValid FmonK ∧
    (M.bivToF FmonK).Monic ∧
    (M.bivToF FmonK).natDegree = df ∧
    ∀ j, (M.bivToF FmonK).coeff j =
      if j = df then 1
      else if j < df then (M.bivToF Fbiv).coeff j * (M.polyToF D) ^ (df - 1 - j)
      else 0 := by
  have hF_ne : Fbiv ≠ [] := by intro h; rw [h] at hF_len; simp at hF_len
  have hD_mem : D ∈ Fbiv := by
    rw [hD_eq, getLastD_eq_getLast hF_ne]; exact List.getLast_mem hF_ne
  have hD_v : M.PolyValid D := hF_v D hD_mem
  set FmonK : Poly (Poly α) :=
    (Fbiv.zipIdx).map fun (c, j) =>
      if j == df then polyOne K
      else polyMul K c (polyPow K D (df - 1 - j))
  have hFmonK_v : M.BivValid FmonK := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨⟨ci, j⟩, hmem, rfl⟩
    have hci_mem : ci ∈ Fbiv := by
      have := List.mem_zipIdx hmem
      have hlt : j < Fbiv.length := by omega
      have hget : Fbiv[j]'hlt = ci := by simpa using this.2.2.symm
      rw [← hget]; exact List.getElem_mem hlt
    dsimp only
    split_ifs
    · exact M.polyValid_one
    · exact M.polyValid_mul (hF_v ci hci_mem) (polyPow_spec M hD_v _).1
  have hbiv_get : ∀ (l : Poly (Poly α)) (j : ℕ),
      (M.bivToF l).coeff j = match l[j]? with | some c => M.polyToF c | none => 0 := by
    intro l
    induction l with
    | nil => intro j; simp [CompFieldModel.bivToF]
    | cons a rest ih =>
        intro j
        cases j with
        | zero => simp [CompFieldModel.bivToF_cons]
        | succ j => simp [CompFieldModel.bivToF_cons, ih j]
  have hcoeff : ∀ j, (M.bivToF FmonK).coeff j =
      if j = df then 1
      else if j < df then (M.bivToF Fbiv).coeff j * (M.polyToF D) ^ (df - 1 - j)
      else 0 := by
    intro j
    have hlen_mon : FmonK.length = df + 1 := by simp [FmonK, hF_len]
    rw [hbiv_get FmonK j, hbiv_get Fbiv j]
    by_cases hj : j < df + 1
    · have hj_len : j < FmonK.length := by omega
      have hj_F : j < Fbiv.length := by omega
      rw [List.getElem?_eq_getElem hj_len, List.getElem?_eq_getElem hj_F]
      have hget_mon : FmonK[j]'hj_len =
          if j == df then polyOne K
          else polyMul K (Fbiv[j]'hj_F) (polyPow K D (df - 1 - j)) := by
        simp [FmonK]
      rw [hget_mon]
      by_cases hjdf : j = df
      · subst hjdf; simp [M.polyToF_one]
      · have hjlt : j < df := by omega
        have hbeq : (j == df) = false := beq_false_of_ne hjdf
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, hjdf, hjlt]
        have hci_v : M.PolyValid (Fbiv[j]'hj_F) := hF_v _ (List.getElem_mem hj_F)
        rw [M.polyToF_mul hci_v (polyPow_spec M hD_v _).1, (polyPow_spec M hD_v _).2]
    · have hj_ge : FmonK.length ≤ j := by omega
      rw [List.getElem?_eq_none hj_ge]
      have hne : j ≠ df := by omega
      have hnotlt : ¬ j < df := by omega
      simp [hne, hnotlt]
  have hdeg_le : (M.bivToF FmonK).natDegree ≤ df := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hcoeff j]
    have h1 : j ≠ df := by omega
    have h2 : ¬ j < df := by omega
    simp [h1, h2]
  have hcoeff_df : (M.bivToF FmonK).coeff df = 1 := by rw [hcoeff df]; simp
  have hdeg_ge : df ≤ (M.bivToF FmonK).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_df]; exact one_ne_zero)
  have hdeg_eq : (M.bivToF FmonK).natDegree = df := le_antisymm hdeg_le hdeg_ge
  have hmon : (M.bivToF FmonK).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_df]
  exact ⟨hFmonK_v, hmon, hdeg_eq, hcoeff⟩

/-- Generic soundness & completeness of `factorPolyRatFunc` over any characteristic-0
`CompFieldModel K F` equipped with a factorizer `factorK` for `F[Y]`. -/
theorem factorPolyRatFunc_spec [CharZero F] (M : CompFieldModel K F)
    {factorK : Poly α → List (Poly α)} (hfac : IsFactorizer M factorK) :
    IsFactorizer (ratFuncModel M) (factorPolyRatFunc K factorK) := by
  let MF := ratFuncModel M
  let RF := ratFuncField K
  intro f hf
  by_cases hf0 : MF.polyToF f = 0
  · have hsf0 : polySqfreePart RF f = [] := by
      unfold polySqfreePart
      have hfz : polyIsZero RF f = true := (MF.polyIsZero_iff hf).mpr hf0
      unfold polyIsZero at hfz
      simp [hfz]
    have hres : factorPolyRatFunc K factorK f = [] := by
      unfold factorPolyRatFunc
      simp [RF, hsf0, polyDeg, polyTrim]
    rw [hres]
    exact ⟨by intro g hg; simp at hg, fun h => absurd hf0 h⟩
  set sf := polySqfreePart RF f
  set df := polyDeg RF sf
  have ⟨hsf_v, hsf_mon, _, _, hsf_sep⟩ := MF.polySqfreePart_spec hf hf0
  by_cases hdf0 : df = 0
  · have hsf_deg0 : (MF.polyToF sf).natDegree = 0 := by
      rw [MF.polyToF_natDegree hsf_v]; exact hdf0
    have hsf_eq1 : MF.polyToF sf = 1 := Polynomial.eq_one_of_monic_natDegree_zero hsf_mon hsf_deg0
    have hres : factorPolyRatFunc K factorK f = [] := by
      unfold factorPolyRatFunc; simp [RF, sf, df, hdf0]
    rw [hres]
    exact ⟨by intro g hg; simp at hg, fun _ => by rw [List.map_nil, List.prod_nil, hsf_eq1]⟩
  · by_cases hdf1 : df = 1
    · have hsf_deg1 : (MF.polyToF sf).natDegree = 1 := by
        rw [MF.polyToF_natDegree hsf_v]; exact hdf1
      have hsf_irred : Irreducible (MF.polyToF sf) :=
        Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hsf_mon.ne_zero, hsf_deg1]; rfl)
      have hres : factorPolyRatFunc K factorK f = [sf] := by
        unfold factorPolyRatFunc
        have h0 : (df == 0) = false := beq_false_of_ne hdf0
        have h1 : (df == 1) = true := beq_iff_eq.mpr hdf1
        simp [RF, sf, df, h0, h1]
      rw [hres]
      refine ⟨?_, fun _ => by simp⟩
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hsf_v, hsf_mon, hsf_irred⟩
    · have hdf2 : 2 ≤ df := by omega
      have hsf_deg : (MF.polyToF sf).natDegree = df := by
        rw [MF.polyToF_natDegree hsf_v]
      have hsf_len : sf.length = df + 1 := (polySqfreePart_length MF hf hf0).trans (by rw [hsf_deg])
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
      set sd := splittingFieldGen K factorK fa
      obtain ⟨hm_v, hm_irred, hm_mon, hroots_v, hroots_split, hroots_nd,
        hgal_v, hgal_split, hgal_nd, hgal_len, _⟩ :=
        M.splittingFieldGen_spec hfac hfa_v hfa_nz (sd := sd) rfl
      set m := sd.minpoly
      haveI : Fact (Irreducible (M.polyToF m)) := ⟨hm_irred⟩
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
          exact (hunit.dvd_mul_left).symm
      set D : Poly α := Fbiv.getLastD (polyOne K)
      have hD_mem : D ∈ Fbiv := by
        change Fbiv.getLastD (polyOne K) ∈ Fbiv
        rw [getLastD_eq_getLast hFbiv_ne]; exact List.getLast_mem hFbiv_ne
      have hD_v : M.PolyValid D := hFbiv_v D hD_mem
      have hD_eq_lc : M.polyToF D = (M.bivToF Fbiv).leadingCoeff := by
        have hbiv_get : ∀ (l : Poly (Poly α)) (j : ℕ) (hj : j < l.length),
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
      have hD_ne : M.polyToF D ≠ 0 := by
        rw [hD_eq_lc]
        exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hFbiv_deg; omega)
      have hD_rf_v : MF.valid (rfOfPoly K D) := (rfOfPoly_spec M hD_v).1
      have hD_rf_eq : MF.toF (rfOfPoly K D) = polyToRF F (M.polyToF D) := (rfOfPoly_spec M hD_v).2
      have hD_rf_ne : MF.toF (rfOfPoly K D) ≠ 0 := by
        rw [hD_rf_eq]; exact mt (polyToRF_eq_zero_iff _).mp hD_ne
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
      set FmonK : Poly (Poly α) :=
        (Fbiv.zipIdx).map fun (c, j) =>
          if j == df then polyOne K
          else polyMul K c (polyPow K D (df - 1 - j))
      obtain ⟨hFmonK_v, hFmonK_mon, hFmonK_deg, hFmonK_coeff⟩ :=
        buildFmonK_rf_spec M hFbiv_v (by omega) hFbiv_len rfl
      have hFmonK_scale :
          scaleZEquiv hD_rf_ne ((M.bivToF FmonK).map (polyToRF F)) =
            Polynomial.C (MF.toF (rfOfPoly K D) ^ df) * MF.polyToF sf := by
        have hD_eq_Dclear : polyToRF F (M.polyToF D) = polyToRF F D_clear := by
          have hlc1 : ((M.bivToF Fbiv).map (polyToRF F)).leadingCoeff =
              polyToRF F (M.bivToF Fbiv).leadingCoeff := by
            rw [Polynomial.leadingCoeff_map_of_injective polyToRF_injective]
          rw [hFbiv_map, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            hsf_mon.leadingCoeff, mul_one] at hlc1
          rw [hD_eq_lc, ← hlc1]
        ext j
        rw [scaleZEquiv_coeff, Polynomial.coeff_map, hFmonK_coeff j, Polynomial.coeff_C_mul]
        by_cases hjdf : j = df
        · subst hjdf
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
            rw [hcoeff_F, ← hD_eq_Dclear]
            have hexp : 1 + (df - 1 - j) + j = df := by omega
            calc polyToRF F (M.polyToF D) * (MF.polyToF sf).coeff j *
                  polyToRF F (M.polyToF D) ^ (df - 1 - j) * polyToRF F (M.polyToF D) ^ j
                = polyToRF F (M.polyToF D) ^ (1 + (df - 1 - j) + j) * (MF.polyToF sf).coeff j := by
                  rw [pow_add, pow_add, pow_one]; ring
              _ = polyToRF F (M.polyToF D) ^ df * (MF.polyToF sf).coeff j := by rw [hexp]
          · simp only [hjdf, hjlt, ↓reduceIte, map_zero, zero_mul]
            have hjgt : (MF.polyToF sf).natDegree < j := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, mul_zero]
      -- Lift FmonK to L[X][Z] and apply geomFactor_spec
      let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
      have hι_inj : Function.Injective ι := ι.injective
      set FmonL : Poly (Poly (Poly α)) := FmonK.map fun cX => cX.map (polyC K)
      obtain ⟨hFmonL_v, hFmonL_eq⟩ := liftBivToExt_spec M hm_v hm_mon FmonK hFmonK_v
      have hFmonL_mon : (ML.bivToF FmonL).Monic := by
        rw [hFmonL_eq]; exact hFmonK_mon.map _
      have hFmonL_deg_pos : 1 ≤ (ML.bivToF FmonL).natDegree := by
        rw [hFmonL_eq, hFmonK_mon.natDegree_map, hFmonK_deg]; omega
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
      set rootsW : List (Poly α) := sd.roots.map fun r => L.mul (polyC K D_a₀) r
      have hrootsW_v : ∀ r ∈ rootsW, ML.valid r := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        exact ML.valid_mul hDa₀_L_v (hroots_v r0 hr0)
      have hrootsW_nodup : (rootsW.map ML.toF).Nodup := by
        have hmapW : rootsW.map ML.toF =
            (sd.roots.map ML.toF).map (fun x => ML.toF (polyC K D_a₀) * x) := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun r hr => ?_
          exact ML.toF_mul hDa₀_L_v (hroots_v r hr)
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
      have hFmonL_eval : (ML.bivToF FmonL).map (Polynomial.evalRingHom (ML.toF (polyC K a₀))) =
          (rootsW.map fun r => Polynomial.X - Polynomial.C (ML.toF r)).prod := by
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
          have hprod : ∀ l : List (Poly α), (∀ r ∈ l, ML.valid r) →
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
      -- Apply geomFactor_spec
      set geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
      obtain ⟨hgeom_all, hgeom_prod⟩ :=
        ML.geomFactor_spec hFmonL_v hFmonL_mon hFmonL_deg_pos ha₀L_v hrootsW_v hrootsW_nodup hFmonL_eval
      -- Nodup of `geomFactors.map ML.bivToF` via specialization at `a₀`:
      have hgeom_nd : (geomFactors.map ML.bivToF).Nodup := by
        have hdup_sq : ∀ (l : List (Polynomial (Polynomial (AdjoinRoot (M.polyToF m))))), ¬ l.Nodup →
            ∃ p ∈ l, p * p ∣ l.prod := by
          intro l
          induction l with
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
        let ev := Polynomial.evalRingHom (ML.toF (polyC K a₀))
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
        have hnd_split := hrootsW_nodup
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
        · exact (List.nodup_append.mp hnd_split).2.2 r₀ (heval_prod l₁ h1) r₀ (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1 (heval_prod l₂ h2)
      -- Apply groupGalOrbitsAux_spec
      have hgal_roots : ∀ σ ∈ sd.galElems,
          (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m)) (ML.toF σ) = 0 := by
        intro σ hσ
        rw [← Polynomial.eval_map, hgal_split]
        obtain ⟨w, hw⟩ := List.dvd_prod (List.mem_map_of_mem hσ
          (f := fun g => Polynomial.X - Polynomial.C (ML.toF g)))
        rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
      have hgeom_closed : ∀ g ∈ geomFactors, ∀ σ ∈ sd.galElems,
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
          intro ps
          induction ps with
          | nil => intro h; exact absurd (isUnit_of_dvd_one h) hprime.not_unit
          | cons a tl iht =>
              intro h
              rw [List.prod_cons] at h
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
      set orbitFactors :=
        groupGalOrbitsAux K m sd.galElems (geomFactors.length + 1) geomFactors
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
      -- Substitute W = D * Z back and make monic
      set D_rf := rfOfPoly K D
      set res := orbitFactors.map fun gK =>
        let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
          RF.mul (rfOfPoly K cX) (RF.pow D_rf j)
        polyMonic RF raw
      have hres_eq : factorPolyRatFunc K factorK f = res := by
        unfold factorPolyRatFunc
        have h0 : (df == 0) = false := beq_false_of_ne hdf0
        have h1 : (df == 1) = false := beq_false_of_ne hdf1
        simp only [RF, sf, df, h0, h1, Bool.false_eq_true, ↓reduceIte,
          Fbiv, maxDegX, a₀Nat, a₀, fa, sd, m, L, D, FmonK, D_a₀, rootsW, FmonL,
          geomFactors, orbitFactors, D_rf, res]
      rw [hres_eq]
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
      have hres_factors : ∀ g ∈ res, MF.PolyValid g ∧ (MF.polyToF g).Monic ∧ Irreducible (MF.polyToF g) := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨gK, hgK, rfl⟩
        have h := hfactor_ok gK hgK
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      have hres_prod_eq : (res.map MF.polyToF).prod = MF.polyToF sf := by
        have hprod_aux : ∀ l : List (Poly (Poly α)), (∀ gK ∈ l, gK ∈ orbitFactors) →
            ((l.map fun gK => polyMonic RF ((gK.zipIdx).map fun (cX, j) =>
              RF.mul (rfOfPoly K cX) (RF.pow D_rf j))).map MF.polyToF).prod =
            Polynomial.C ((MF.toF D_rf ^ (l.map fun gK => (M.bivToF gK).natDegree).sum)⁻¹) *
              scaleZEquiv hD_rf_ne (((l.map M.bivToF).prod).map (polyToRF F)) := by
          intro l
          induction l with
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
            intro l
            induction l with
            | nil => intro _; simp
            | cons gK rest ih =>
                intro hl
                have hgK_m := hl gK (by simp)
                have hrest_m : ((rest.map M.bivToF).prod).Monic := by
                  have hgen : ∀ r : List (Poly (Poly α)), (∀ x ∈ r, (M.bivToF x).Monic) →
                      ((r.map M.bivToF).prod).Monic := by
                    intro r
                    induction r with
                    | nil => intro _; exact Polynomial.monic_one
                    | cons a as iha =>
                        intro hr
                        rw [List.map_cons, List.prod_cons]
                        exact (hr a (by simp)).mul (iha fun x hx => hr x (by simp [hx]))
                  exact hgen rest (fun x hx => hl x (by simp [hx]))
                rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
                  Polynomial.natDegree_mul hgK_m.ne_zero hrest_m.ne_zero,
                  ih (fun x hx => hl x (by simp [hx]))]
          rw [← hnat orbitFactors (fun g hg => (horb_all g hg).2.1), horb_prod_K, hFmonK_deg]
        rw [hprod_aux orbitFactors (fun _ h => h), hsum_deg, horb_prod_K, hFmonK_scale,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero df hD_rf_ne), map_one, one_mul]
      exact ⟨hres_factors, fun _ => hres_prod_eq⟩

end RatFuncModel

/-! ## Section 4: `TowerWF` and Immediate Induction for `BaseTower` -/

/-- Inductive well-formedness relation pairing a `BaseTower α₀ s` with its mathematical
function field `F` and `CompFieldModel (B.field K₀) F`. -/
inductive TowerWF {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) :
    {n : ℕ} → {s : TowerShape n} → (B : BaseTower α₀ s) →
    (F : Type) → [Field F] → CompFieldModel (B.field K₀) F → Prop
  | base : TowerWF M₀ .base F₀ M₀
  | free {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M) :
      TowerWF M₀ (.free B) (RatFunc F) (ratFuncModel M)
  | alg {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M)
      {g : Poly (s.Elem α₀)} (hg_v : M.PolyValid g) (hg_mon : (M.polyToF g).Monic)
      (hg_irred : Irreducible (M.polyToF g)) (hg_sep : (M.polyToF g).Separable)
      (frobPow : ℕ) :
      haveI : Fact (Irreducible (M.polyToF g)) := ⟨hg_irred⟩
      TowerWF M₀ (.alg B g frobPow) (AdjoinRoot (M.polyToF g)) (M.extFieldModel g hg_v)

theorem TowerWF.charZero {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀] [CharZero F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F}
    (hB : TowerWF M₀ B F M) : CharZero F := by
  induction hB with
  | base => infer_instance
  | free _ ih =>
      haveI := ih
      infer_instance
  | @alg _ _ _ F' _ M' _ g _ _ hg_irred _ _ ih =>
      haveI := ih
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      exact charZero_of_injective_algebraMap (R := F') (AdjoinRoot.of (M'.polyToF g)).injective

theorem TowerWF.factor_spec {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀] [CharZero F₀]
    {M₀ : CompFieldModel K₀ F₀} {factorK₀ : Poly α₀ → List (Poly α₀)}
    (hfac₀ : IsFactorizer M₀ factorK₀)
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F}
    (hB : TowerWF M₀ B F M) :
    IsFactorizer M (B.factor K₀ factorK₀) := by
  induction hB with
  | base => exact hfac₀
  | free hB ih =>
      haveI := hB.charZero
      exact factorPolyRatFunc_spec _ ih
  | @alg _ _ B' F' _ M' hB g hg_v hg_mon hg_irred _ _ ih =>
      haveI := hB.charZero
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      haveI : CharZero (AdjoinRoot (M'.polyToF g)) :=
        charZero_of_injective_algebraMap (R := F') (AdjoinRoot.of (M'.polyToF g)).injective
      let ME := M'.extFieldModel g hg_v
      let E := extField (B'.field K₀) g
      intro f hf
      change (∀ h ∈ (let sf := polySqfreePart E f
          if polyDeg E sf == 0 then []
          else factorPolyExtGen (B'.field K₀) (B'.factor K₀ factorK₀) g sf),
        ME.PolyValid h ∧ (ME.polyToF h).Monic ∧ Irreducible (ME.polyToF h)) ∧
        (ME.polyToF f ≠ 0 →
          ((let sf := polySqfreePart E f
            if polyDeg E sf == 0 then []
            else factorPolyExtGen (B'.field K₀) (B'.factor K₀ factorK₀) g sf).map ME.polyToF).prod =
          ME.polyToF (polySqfreePart E f))
      set sf := polySqfreePart E f
      by_cases hdeg0 : (polyDeg E sf == 0) = true
      · simp only [hdeg0, ↓reduceIte]
        refine ⟨by intro h hh; simp at hh, fun hf0 => ?_⟩
        have ⟨hsf_v, hsf_mon, _, _, _⟩ := ME.polySqfreePart_spec hf hf0
        have hdeg_sf : (ME.polyToF sf).natDegree = 0 := by
          rw [ME.polyToF_natDegree hsf_v]; exact beq_iff_eq.mp hdeg0
        rw [List.map_nil, List.prod_nil, Polynomial.eq_one_of_monic_natDegree_zero hsf_mon hdeg_sf]
      · simp only [hdeg0, Bool.false_eq_true, ↓reduceIte]
        have hsf_zero_of_f0 : ME.polyToF f = 0 → sf = [] := by
          intro hf0
          have hfz : polyIsZero E f = true := (ME.polyIsZero_iff hf).mpr hf0
          unfold polyIsZero at hfz
          simp only [sf, polySqfreePart, hfz, ↓reduceIte]
        have hf0 : ME.polyToF f ≠ 0 := by
          intro h0
          have hsf_nil : sf = [] := hsf_zero_of_f0 h0
          exact hdeg0 (by simp [hsf_nil, polyDeg, polyTrim])
        have ⟨hsf_v, hsf_mon, _, _, hsf_sep⟩ := ME.polySqfreePart_spec hf hf0
        have hsf_ne : ME.polyToF sf ≠ 0 := hsf_mon.ne_zero
        have ⟨hmem, hprod⟩ :=
          M'.factorPolyExtGen_spec (B'.factor K₀ factorK₀) ih hg_v hg_mon hsf_v hsf_ne hsf_sep
        refine ⟨hmem, fun _ => ?_⟩
        rw [hprod]
        have ⟨hm_eq, _⟩ := ME.polyToF_monic hsf_v hsf_ne
        rw [hm_eq, hsf_mon.leadingCoeff, inv_one, map_one, one_mul]

end FODecide.FinFields
