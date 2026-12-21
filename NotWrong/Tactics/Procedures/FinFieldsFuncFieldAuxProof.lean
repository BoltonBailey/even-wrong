/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsRatFuncModel
public import NotWrong.Tactics.Procedures.FinFieldsSplitMainProof
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.SeparableDegree

/-!
# Auxiliary Function-Field Factorization Proofs

Proves the key building blocks for `factorPolyFrac_spec`:
1. `evalBivAtBase_spec` and `findGoodBasePtAux_spec` (via `Polynomial.resultant` degree bounds).
2. `bivMul_spec`, `bivEq_spec`, and `bivGalApply_spec`.
3. `fixed_field_of_galElems`: any element of `AdjoinRoot m` fixed by all `deg m` distinct roots
   in `galElems` lies in the base field `F`.
4. `groupGalOrbitsAux_spec`: grouping geometrically irreducible factors in `L[X][Z]` into
   `Gal(L/K)`-orbits produces valid, monic, **irreducible** factors in `K[X][Z]`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: `evalBivAtBase_spec` and `findGoodBasePtAux_spec` -/

lemma evalBivAtBase_spec {n : ℕ} {F : Poly (Poly (FracMPoly n))}
    (hF : (fracMPolyModel n).BivValid F) {a₀ : FracMPoly n}
    (ha₀ : (fracMPolyModel n).valid a₀) :
    (fracMPolyModel n).PolyValid (evalBivAtBase F a₀) ∧
    (fracMPolyModel n).polyToF (evalBivAtBase F a₀) =
      ((fracMPolyModel n).bivToF F).map (Polynomial.evalRingHom ((fracMPolyModel n).toF a₀)) := by
  have hmap : ∀ l : Poly (Poly (FracMPoly n)), (fracMPolyModel n).BivValid l →
      (fracMPolyModel n).PolyValid (l.map fun c => polyEval (fracMPolyField n) c a₀) ∧
      (fracMPolyModel n).polyToF (l.map fun c => polyEval (fracMPolyField n) c a₀) =
        ((fracMPolyModel n).bivToF l).map (Polynomial.evalRingHom ((fracMPolyModel n).toF a₀)) := by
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
        have ⟨hev_eq, hev_v⟩ := (fracMPolyModel n).polyToF_eval ha ha₀
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hev_v
          · exact hrv c hc'
        · simp only [List.map_cons, CompFieldModel.polyToF_cons, CompFieldModel.bivToF_cons,
            Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
            Polynomial.coe_evalRingHom, hev_eq, hreq]
  obtain ⟨hmv, hmeq⟩ := hmap F hF
  exact ⟨(fracMPolyModel n).polyValid_trim hmv,
    by rw [evalBivAtBase, (fracMPolyModel n).polyToF_trim hmv, hmeq]⟩

lemma natDegree_resultant_le {K : Type*} [Field K] (P Q : Polynomial (Polynomial K))
    (m n dX : ℕ)
    (hP : ∀ j, (P.coeff j).natDegree ≤ dX)
    (hQ : ∀ j, (Q.coeff j).natDegree ≤ dX) :
    (Polynomial.resultant P Q m n).natDegree ≤ (m + n) * dX := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have h1 : ((Equiv.Perm.sign σ : ℤ) •
      ∏ i : Fin (m + n), Polynomial.sylvester P Q m n (σ i) i).natDegree ≤
      (∏ i : Fin (m + n), Polynomial.sylvester P Q m n (σ i) i).natDegree := by
    rw [zsmul_eq_mul]
    have hdeg_c : ((Equiv.Perm.sign σ : ℤ) : Polynomial K).natDegree = 0 := by
      rw [← Polynomial.C_eq_intCast]; exact Polynomial.natDegree_C _
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  refine h1.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin (m + n), (Polynomial.sylvester P Q m n (σ i) i).natDegree
      ≤ ∑ _i : Fin (m + n), dX := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Polynomial.sylvester, Matrix.of_apply]
        refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) i
        · simp only [Fin.addCases_left]
          split_ifs
          · exact hQ _
          · simp
        · simp only [Fin.addCases_right]
          split_ifs
          · exact hP _
          · simp
    _ = (m + n) * dX := by simp

lemma foldl_max_polyDeg_ge {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (l : Poly (Poly α)) (hl : M.BivValid l) (init : ℕ) :
    init ≤ l.foldl (fun acc c => max acc (polyDeg K c)) init ∧
    ∀ c ∈ l, (M.polyToF c).natDegree ≤ l.foldl (fun acc c => max acc (polyDeg K c)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, by intro c hc; simp at hc⟩
  | cons a rest ih =>
      have ha := hl a (by simp)
      have hrest : M.BivValid rest := fun c hc => hl c (by simp [hc])
      obtain ⟨hge, hall⟩ := ih hrest (max init (polyDeg K a))
      refine ⟨(le_max_left _ _).trans hge, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [M.polyToF_natDegree ha]
        exact (le_max_right _ _).trans hge
      · exact hall c hc'

lemma bivToF_coeff_natDegree_le {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) (l : Poly (Poly α)) (dX : ℕ)
    (h : ∀ c ∈ l, (M.polyToF c).natDegree ≤ dX) (j : ℕ) :
    ((M.bivToF l).coeff j).natDegree ≤ dX := by
  induction l generalizing j with
  | nil => simp [CompFieldModel.bivToF]
  | cons a rest ih =>
      cases j with
      | zero =>
          simp only [CompFieldModel.bivToF_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
            Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero]
          exact h a (by simp)
      | succ j =>
          simp only [CompFieldModel.bivToF_cons, Polynomial.coeff_add,
            Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
          exact ih (fun c hc => h c (by simp [hc])) j

lemma isSqfreeGen_iff {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {p : Poly α} (hp : M.PolyValid p) :
    isSqfreeGen K p = true ↔
      M.polyToF p ≠ 0 ∧ IsCoprime (M.polyToF p) (Polynomial.derivative (M.polyToF p)) := by
  unfold isSqfreeGen
  dsimp only
  have htv := M.polyValid_trim hp
  have hteq := M.polyToF_trim hp
  by_cases hempty : (polyTrim K p).isEmpty = true
  · simp only [hempty, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    have hnil : polyTrim K p = [] := List.isEmpty_iff.mp hempty
    intro hne
    exfalso
    exact hne (by rw [← hteq, hnil]; rfl)
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    have hne : M.polyToF p ≠ 0 := by
      intro h0
      have htr_ne : polyTrim K p ≠ [] := fun hnil => by rw [hnil] at hempty; simp at hempty
      have hlast := M.polyTrim_getLast_ne_zero hp htr_ne
      -- `polyToF (polyTrim K p) = 0`, contradicting `getLast ≠ 0`!
      have htr0 : M.polyToF (polyTrim K p) = 0 := by rw [hteq, h0]
      have hlast_eq : M.toF ((polyTrim K p).getLast htr_ne) =
          (M.polyToF (polyTrim K p)).coeff ((polyTrim K p).length - 1) := by
        rw [M.polyToF_coeff]
        have hlt : (polyTrim K p).length - 1 < (polyTrim K p).length :=
          Nat.sub_lt (List.length_pos_of_ne_nil htr_ne) Nat.one_pos
        rw [List.getElem?_eq_getElem hlt, List.getLast_eq_getElem]
      rw [htr0, Polynomial.coeff_zero] at hlast_eq
      exact hlast hlast_eq
    have hdv := M.polyValid_deriv htv
    have hdeq : M.polyToF (polyDeriv K (polyTrim K p)) = Polynomial.derivative (M.polyToF p) := by
      rw [M.polyToF_deriv htv, hteq]
    obtain ⟨hgv, hgdvd1, hgdvd2, hguniv, hgmon⟩ := M.polyGcd_spec htv hdv
    rw [hteq] at hgdvd1 hguniv
    rw [hdeq] at hgdvd2 hguniv
    rw [← M.polyToF_natDegree hgv]
    constructor
    · intro hdeg0
      refine ⟨hne, ?_⟩
      have hg1 : M.polyToF (polyGcd K (polyTrim K p) (polyDeriv K (polyTrim K p))) = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (hgmon (Or.inl (by rw [hteq]; exact hne))) hdeg0
      have hext := M.polyExtGcd_spec htv hdv
      rcases hpg : polyExtGcd K (polyTrim K p) (polyDeriv K (polyTrim K p)) with ⟨g, u, v⟩
      rw [hpg] at hext
      obtain ⟨_, _, _, hbez, hda, hdb, _, _⟩ := hext
      have hdvd_g : M.polyToF g ∣
          M.polyToF (polyGcd K (polyTrim K p) (polyDeriv K (polyTrim K p))) :=
        hguniv _ (by rw [← hteq]; exact hda) (by rw [← hdeq]; exact hdb)
      rw [hg1] at hdvd_g
      obtain ⟨w, hw⟩ := (isUnit_of_dvd_one hdvd_g).exists_left_inv
      refine ⟨w * M.polyToF u, w * M.polyToF v, ?_⟩
      rw [← hdeq, ← hteq]
      calc w * M.polyToF u * M.polyToF (polyTrim K p) +
            w * M.polyToF v * M.polyToF (polyDeriv K (polyTrim K p))
          = w * (M.polyToF u * M.polyToF (polyTrim K p) +
              M.polyToF v * M.polyToF (polyDeriv K (polyTrim K p))) := by ring
        _ = w * M.polyToF g := by rw [hbez]
        _ = 1 := hw
    · rintro ⟨_, hcop⟩
      have hdvd1 : M.polyToF (polyGcd K (polyTrim K p) (polyDeriv K (polyTrim K p))) ∣ 1 := by
        obtain ⟨a, b, hab⟩ := hcop
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right hgdvd1 a) (dvd_mul_of_dvd_right hgdvd2 b)
      exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)

/-- Specification of `findGoodBasePtAux`: if `Fbiv ∈ (FracMPoly n)[x_0][Z]` has `Z`-degree `df ≥ 2`,
`X`-degree `≤ maxDegX`, and its image in `(RatFuncIter (n + 1))[Z]` is squarefree, then
`findGoodBasePtAux Fbiv df (2 * df * (maxDegX + 1) + 4) 0` finds a natural number `a₀Nat` such that
`Fbiv(a₀Nat, Z)` has `Z`-degree `df` and is squarefree in `(RatFuncIter n)[Z]`. -/
theorem findGoodBasePtAux_spec {n : ℕ} {Fbiv : Poly (Poly (FracMPoly n))}
    (hF_v : (fracMPolyModel n).BivValid Fbiv)
    {df maxDegX : ℕ} (hdf : 2 ≤ df)
    (hF_deg : ((fracMPolyModel n).bivToF Fbiv).natDegree = df)
    (hF_xDeg : ∀ j, (((fracMPolyModel n).bivToF Fbiv).coeff j).natDegree ≤ maxDegX)
    (hF_sqfree : IsCoprime (((fracMPolyModel n).bivToF Fbiv).map (polyToRatFunc n))
      (Polynomial.derivative (((fracMPolyModel n).bivToF Fbiv).map (polyToRatFunc n)))) :
    let a₀Nat := findGoodBasePtAux Fbiv df (2 * df * (maxDegX + 1) + 4) 0
    let fa := evalBivAtBase Fbiv ((fracMPolyField n).ofNat a₀Nat)
    ((fracMPolyModel n).polyToF fa).natDegree = df ∧
    ((fracMPolyModel n).polyToF fa) ≠ 0 ∧
    IsCoprime ((fracMPolyModel n).polyToF fa) (Polynomial.derivative ((fracMPolyModel n).polyToF fa)) := by
  classical
  let M := fracMPolyModel n
  let P := M.bivToF Fbiv
  have hP_deg : P.natDegree = df := hF_deg
  let D : Polynomial (RatFuncIter n) := P.coeff df
  have hD_ne : D ≠ 0 := by
    have : D = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hP_deg]
    rw [this, Polynomial.leadingCoeff_ne_zero]
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  let R : Polynomial (RatFuncIter n) := Polynomial.resultant P (Polynomial.derivative P) df (df - 1)
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hmap : polyToRatFunc n R = 0 := by rw [hR0, map_zero]
    have hmap_eq : polyToRatFunc n R =
        Polynomial.resultant (P.map (polyToRatFunc n))
          (Polynomial.derivative (P.map (polyToRatFunc n))) df (df - 1) := by
      dsimp only [R]
      rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
    rw [hmap_eq] at hmap
    have hdeg_map : (P.map (polyToRatFunc n)).natDegree = df := by
      rw [Polynomial.natDegree_map_eq_of_injective (polyToRatFunc_injective n), hP_deg]
    have hdeg_deriv : (Polynomial.derivative (P.map (polyToRatFunc n))).natDegree = df - 1 := by
      rw [Polynomial.natDegree_derivative, hdeg_map]
    have hne := Polynomial.resultant_ne_zero (P.map (polyToRatFunc n))
      (Polynomial.derivative (P.map (polyToRatFunc n))) hF_sqfree
    rw [hdeg_map, hdeg_deriv] at hne
    exact hne hmap
  have hDR_ne : D * R ≠ 0 := mul_ne_zero hD_ne hR_ne
  have hR_deg : R.natDegree ≤ (df + (df - 1)) * maxDegX := by
    refine natDegree_resultant_le P (Polynomial.derivative P) df (df - 1) maxDegX hF_xDeg fun j => ?_
    rw [Polynomial.coeff_derivative]
    have hnat : ((j + 1 : ℕ) : Polynomial (RatFuncIter n)).natDegree = 0 := by
      rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
    calc (P.coeff (j + 1) * ((j : Polynomial (RatFuncIter n)) + 1)).natDegree
        ≤ (P.coeff (j + 1)).natDegree + ((j : Polynomial (RatFuncIter n)) + 1).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ maxDegX + 0 := by
          have h1 : ((j : Polynomial (RatFuncIter n)) + 1) = ((j + 1 : ℕ) : Polynomial (RatFuncIter n)) := by push_cast; rfl
          rw [h1, hnat]
          exact add_le_add (hF_xDeg (j + 1)) le_rfl
      _ = maxDegX := add_zero _
  have hDR_deg : (D * R).natDegree ≤ 2 * df * maxDegX := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hD_deg : D.natDegree ≤ maxDegX := hF_xDeg df
    have hmul : (df + (df - 1)) * maxDegX + maxDegX = 2 * df * maxDegX := by
      calc (df + (df - 1)) * maxDegX + maxDegX
          = (df + (df - 1) + 1) * maxDegX := by ring
        _ = (2 * df) * maxDegX := by congr 1; omega
    omega
  -- Existence of a good `k < 2 * df * (maxDegX + 1) + 4` with `(D * R).eval (k : K) ≠ 0`:
  have hex_good : ∃ k < 2 * df * (maxDegX + 1) + 4,
      (D * R).eval (k : RatFuncIter n) ≠ 0 := by
    by_contra hall
    push_neg at hall
    let S : Finset (RatFuncIter n) :=
      (Finset.range (2 * df * (maxDegX + 1) + 4)).image (Nat.cast : ℕ → RatFuncIter n)
    have hcard_S : S.card = 2 * df * (maxDegX + 1) + 4 := by
      change ((Finset.range (2 * df * (maxDegX + 1) + 4)).image (Nat.cast : ℕ → RatFuncIter n)).card = _
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : S.val ⊆ (D * R).roots := by
      intro x hx
      have hx' : x ∈ (Finset.range (2 * df * (maxDegX + 1) + 4)).image (Nat.cast : ℕ → RatFuncIter n) := hx
      rw [Finset.mem_image] at hx'
      obtain ⟨k, hk, rfl⟩ := hx'
      rw [Polynomial.mem_roots hDR_ne, Polynomial.IsRoot]
      exact hall k (Finset.mem_range.mp hk)
    have hle : S.card ≤ (D * R).natDegree := by
      calc S.card = S.val.card := rfl
        _ ≤ (D * R).roots.card := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
        _ ≤ (D * R).natDegree := Polynomial.card_roots' _
    have hlt_deg : 2 * df * maxDegX < 2 * df * (maxDegX + 1) + 4 := by
      calc 2 * df * maxDegX < 2 * df * maxDegX + 2 * df + 4 := by omega
        _ = 2 * df * (maxDegX + 1) + 4 := by ring
    omega
  -- For any `k` with `(D * R).eval k ≠ 0`, `evalBivAtBase Fbiv (ofNat k)` passes the test!
  have hgood_passes : ∀ k : ℕ, (D * R).eval (k : RatFuncIter n) ≠ 0 →
      let fa := evalBivAtBase Fbiv ((fracMPolyField n).ofNat k)
      polyDeg (fracMPolyField n) fa == df && isSqfreeGen (fracMPolyField n) fa = true := by
    intro k hk
    rw [Polynomial.eval_mul] at hk
    have hDk : D.eval (k : RatFuncIter n) ≠ 0 := left_ne_zero_of_mul hk
    have hRk : R.eval (k : RatFuncIter n) ≠ 0 := right_ne_zero_of_mul hk
    have hof_v := M.valid_ofNat k
    have hof_eq := M.toF_ofNat k
    obtain ⟨hfa_v, hfa_eq⟩ := evalBivAtBase_spec hF_v hof_v
    rw [hof_eq] at hfa_eq
    have hfa_deg : (M.polyToF (evalBivAtBase Fbiv ((fracMPolyField n).ofNat k))).natDegree = df := by
      rw [hfa_eq]
      apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans hP_deg.le
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        exact hDk
    have hfa_ne : M.polyToF (evalBivAtBase Fbiv ((fracMPolyField n).ofNat k)) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hfa_deg; omega
    have hfa_cop : IsCoprime (M.polyToF (evalBivAtBase Fbiv ((fracMPolyField n).ofNat k)))
        (Polynomial.derivative (M.polyToF (evalBivAtBase Fbiv ((fracMPolyField n).ofNat k)))) := by
      rw [hfa_eq]
      set Pk := P.map (Polynomial.evalRingHom (k : RatFuncIter n))
      have hres_k : Polynomial.resultant Pk (Polynomial.derivative Pk) df (df - 1) ≠ 0 := by
        have heq : Polynomial.resultant Pk (Polynomial.derivative Pk) df (df - 1) =
            (Polynomial.evalRingHom (k : RatFuncIter n)) R := by
          dsimp only [R, Pk]
          rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
        rw [heq]; exact hRk
      have hPk_deg : Pk.natDegree = df := by rw [← hfa_eq]; exact hfa_deg
      have hPk'_deg : (Polynomial.derivative Pk).natDegree = df - 1 := by
        rw [Polynomial.natDegree_derivative, hPk_deg]
      have hres_ne : Polynomial.resultant Pk (Polynomial.derivative Pk) ≠ 0 := by
        simpa [hPk_deg, hPk'_deg] using hres_k
      obtain ⟨a, b, _, _, hab⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant Pk (Polynomial.derivative Pk)
          le_rfl le_rfl (Or.inl (by omega))
      have hunit : IsUnit (Polynomial.C (Polynomial.resultant Pk (Polynomial.derivative Pk))) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hres_ne)
      obtain ⟨u, hu⟩ := hunit.exists_left_inv
      refine ⟨u * a, u * b, ?_⟩
      calc u * a * Pk + u * b * Polynomial.derivative Pk
          = u * (Pk * a + Polynomial.derivative Pk * b) := by ring
        _ = u * Polynomial.C (Polynomial.resultant Pk (Polynomial.derivative Pk)) := by rw [hab]
        _ = 1 := hu
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [← M.polyToF_natDegree hfa_v]; exact hfa_deg,
      (isSqfreeGen_iff M hfa_v).mpr ⟨hfa_ne, hfa_cop⟩⟩
  -- Induction on `fuel` for `findGoodBasePtAux`:
  have haux : ∀ (fuel k : ℕ),
      (∃ j < fuel, (D * R).eval ((k + j : ℕ) : RatFuncIter n) ≠ 0) →
      let r := findGoodBasePtAux Fbiv df fuel k
      let fa := evalBivAtBase Fbiv ((fracMPolyField n).ofNat r)
      polyDeg (fracMPolyField n) fa == df && isSqfreeGen (fracMPolyField n) fa = true := by
    intro fuel
    induction fuel with
    | zero => rintro k ⟨j, hj, _⟩; omega
    | succ fuel ih =>
        intro k ⟨j, hj, hj_ne⟩
        unfold findGoodBasePtAux
        dsimp only
        by_cases htest : (polyDeg (fracMPolyField n)
            (evalBivAtBase Fbiv ((fracMPolyField n).ofNat k)) == df &&
            isSqfreeGen (fracMPolyField n)
              (evalBivAtBase Fbiv ((fracMPolyField n).ofNat k))) = true
        · simp only [htest, ↓reduceIte]; exact htest
        · simp only [htest, Bool.false_eq_true, ↓reduceIte]
          have hj_ne0 : j ≠ 0 := by
            intro h0; subst h0
            simp only [add_zero] at hj_ne
            exact htest (hgood_passes k hj_ne)
          exact ih (k + 1) ⟨j - 1, by omega, by
            have : k + 1 + (j - 1) = k + j := by omega
            rw [this]; exact hj_ne⟩
  obtain ⟨k, hk_lt, hk_ne⟩ := hex_good
  have hres := haux (2 * df * (maxDegX + 1) + 4) 0 ⟨k, hk_lt, by simpa using hk_ne⟩
  rw [Bool.and_eq_true, beq_iff_eq] at hres
  have hfa_v := (evalBivAtBase_spec hF_v
    (M.valid_ofNat (findGoodBasePtAux Fbiv df (2 * df * (maxDegX + 1) + 4) 0))).1
  rw [← M.polyToF_natDegree hfa_v] at hres
  have ⟨hne, hcop⟩ := (isSqfreeGen_iff M hfa_v).mp hres.2
  exact ⟨hres.1, hne, hcop⟩

/-! ## Section 2: `bivMul_spec`, `bivEq_spec`, and `bivGalApply_spec` -/

lemma bivMul_spec {α : Type} {E : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel E F) {p q : Poly (Poly α)}
    (hp : M.BivValid p) (hq : M.BivValid q) :
    M.BivValid (bivMul E p q) ∧ M.bivToF (bivMul E p q) = M.bivToF p * M.bivToF q := by
  have hadd : ∀ x y : Poly (Poly α), M.BivValid x → M.BivValid y →
      M.BivValid (bivMul.addBiv E x y) ∧
      M.bivToF (bivMul.addBiv E x y) = M.bivToF x + M.bivToF y := by
    intro x
    induction x with
    | nil => intro y _ hy; cases y <;> exact ⟨hy, by simp [bivMul.addBiv, CompFieldModel.bivToF]⟩
    | cons a xs ih =>
        intro y hx hy
        cases y with
        | nil => exact ⟨hx, by simp [bivMul.addBiv, CompFieldModel.bivToF]⟩
        | cons b ys =>
            obtain ⟨htv, hteq⟩ := ih ys (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc]))
            have hab_v := M.polyValid_add (hx a (by simp)) (hy b (by simp))
            have hab_eq := M.polyToF_add (hx a (by simp)) (hy b (by simp))
            refine ⟨?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hab_v
              · exact htv c hc'
            · simp only [bivMul.addBiv, CompFieldModel.bivToF_cons, hab_eq, hteq, map_add]
              ring
  suffices h : ∀ l₁ l₂ : Poly (Poly α), M.BivValid l₁ → M.BivValid l₂ →
      M.BivValid (bivMul.go E l₁ l₂) ∧ M.bivToF (bivMul.go E l₁ l₂) = M.bivToF l₁ * M.bivToF l₂ from
    h p q hp hq
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ _ _
      exact ⟨by intro c hc; simp [bivMul.go] at hc, by simp [bivMul.go, CompFieldModel.bivToF]⟩
  | cons a rest ih =>
      intro l₂ hl₁ hl₂
      have ha := hl₁ a (by simp)
      obtain ⟨hrv, hreq⟩ := ih l₂ (fun c hc => hl₁ c (by simp [hc])) hl₂
      have hscale : M.BivValid (l₂.map (polyMul E a)) ∧
          M.bivToF (l₂.map (polyMul E a)) = Polynomial.C (M.polyToF a) * M.bivToF l₂ := by
        clear hrv hreq ih hl₁
        induction l₂ with
        | nil => exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.bivToF]⟩
        | cons b ys ihy =>
            have hb := hl₂ b (by simp)
            obtain ⟨hyv, hyeq⟩ := ihy (fun c hc => hl₂ c (by simp [hc]))
            refine ⟨?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact M.polyValid_mul ha hb
              · exact hyv c hc'
            · simp only [List.map_cons, CompFieldModel.bivToF_cons, M.polyToF_mul ha hb, hyeq, map_mul]
              ring
      have htail_v : M.BivValid ([] :: bivMul.go E rest l₂) := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · intro d hd; simp at hd
        · exact hrv c hc'
      obtain ⟨hav, haeq⟩ := hadd _ _ hscale.1 htail_v
      refine ⟨hav, ?_⟩
      simp only [bivMul.go, haeq, hscale.2, CompFieldModel.bivToF_cons, CompFieldModel.polyToF_nil,
        map_zero, zero_add, hreq]
      ring

lemma bivEq_spec {α : Type} {E : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel E F) {p q : Poly (Poly α)}
    (hp : M.BivValid p) (hq : M.BivValid q) :
    bivEq E p q = true ↔ M.bivToF p = M.bivToF q := by
  suffices h : ∀ l₁ l₂ : Poly (Poly α), M.BivValid l₁ → M.BivValid l₂ →
      (bivEq.go E l₁ l₂ = true ↔ M.bivToF l₁ = M.bivToF l₂) from h p q hp hq
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ _ hl₂
      induction l₂ with
      | nil => simp [bivEq.go]
      | cons b ys ihy =>
          have hb := hl₂ b (by simp)
          have hys : M.BivValid ys := fun c hc => hl₂ c (by simp [hc])
          simp only [bivEq.go, Bool.and_eq_true, M.polyIsZero_iff hb, ihy hys,
            CompFieldModel.bivToF_nil, CompFieldModel.bivToF_cons]
          constructor
          · rintro ⟨hb0, hys0⟩; rw [hb0, map_zero, zero_add, ← hys0, mul_zero]
          · intro h0
            have hc0 := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 0) h0
            simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
              Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero] at hc0
            refine ⟨hc0.symm, ?_⟩
            rw [← hc0, map_zero, zero_add] at h0
            exact ((mul_eq_zero.mp h0.symm).resolve_left Polynomial.X_ne_zero).symm
  | cons a xs ih =>
      intro l₂ hl₁ hl₂
      have ha := hl₁ a (by simp)
      have hxs : M.BivValid xs := fun c hc => hl₁ c (by simp [hc])
      cases l₂ with
      | nil =>
          simp only [bivEq.go, Bool.and_eq_true, M.polyIsZero_iff ha,
            ih [] hxs (by intro c hc; simp at hc),
            CompFieldModel.bivToF_nil, CompFieldModel.bivToF_cons]
          constructor
          · rintro ⟨ha0, hxs0⟩; rw [ha0, map_zero, zero_add, hxs0, mul_zero]
          · intro h0
            have hc0 := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 0) h0
            simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
              Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero] at hc0
            refine ⟨hc0, ?_⟩
            rw [hc0, map_zero, zero_add] at h0
            exact (mul_eq_zero.mp h0).resolve_left Polynomial.X_ne_zero
      | cons b ys =>
          have hb := hl₂ b (by simp)
          have hys : M.BivValid ys := fun c hc => hl₂ c (by simp [hc])
          simp only [bivEq.go, Bool.and_eq_true, M.polyEq_iff ha hb, ih ys hxs hys,
            CompFieldModel.bivToF_cons]
          constructor
          · rintro ⟨hab, hxy⟩; rw [hab, hxy]
          · intro h
            have hc0 := congrArg (fun p : Polynomial (Polynomial F) => p.coeff 0) h
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero,
              Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero] at hc0
            refine ⟨hc0, ?_⟩
            rw [hc0] at h
            have h' : Polynomial.X * M.bivToF xs = Polynomial.X * M.bivToF ys := add_left_cancel h
            exact mul_left_cancel₀ Polynomial.X_ne_zero h'

/-- `F`-algebra endomorphism of `AdjoinRoot m` sending `AdjoinRoot.root m ↦ r`. -/
noncomputable def adjoinRootEnd {F : Type*} [Field F] (m : Polynomial F)
    (r : AdjoinRoot m) (hr : Polynomial.eval₂ (AdjoinRoot.of m) r m = 0) :
    AdjoinRoot m →ₐ[F] AdjoinRoot m :=
  AdjoinRoot.liftAlgHom m (Algebra.ofId F (AdjoinRoot m)) r hr

lemma adjoinRootEnd_root {F : Type*} [Field F] (m : Polynomial F)
    (r : AdjoinRoot m) (hr : Polynomial.eval₂ (AdjoinRoot.of m) r m = 0) :
    adjoinRootEnd m r hr (AdjoinRoot.root m) = r :=
  AdjoinRoot.liftAlgHom_root ..

lemma adjoinRootEnd_mk {F : Type*} [Field F] (m : Polynomial F)
    (r : AdjoinRoot m) (hr : Polynomial.eval₂ (AdjoinRoot.of m) r m = 0) (p : Polynomial F) :
    adjoinRootEnd m r hr (AdjoinRoot.mk m p) = Polynomial.aeval r p :=
  AdjoinRoot.liftAlgHom_mk ..

lemma bivGalApply_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {σ : Poly α} (hσ_v : (M.extFieldModel m hm_v).valid σ)
    (hσ_root : (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m))
      ((M.extFieldModel m hm_v).toF σ) = 0)
    {P : Poly (Poly (Poly α))} (hP : (M.extFieldModel m hm_v).BivValid P) :
    let ML := M.extFieldModel m hm_v
    let φ : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m) :=
      (adjoinRootEnd (M.polyToF m) (ML.toF σ) hσ_root).toRingHom
    ML.BivValid (bivGalApply K m σ P) ∧
    ML.bivToF (bivGalApply K m σ P) = (ML.bivToF P).map (Polynomial.mapRingHom φ) := by
  let ML := M.extFieldModel m hm_v
  let φ : AdjoinRoot (M.polyToF m) →+* AdjoinRoot (M.polyToF m) :=
    (adjoinRootEnd (M.polyToF m) (ML.toF σ) hσ_root).toRingHom
  have hcoeff : ∀ c : Poly α, ML.valid c →
      ML.valid (polyMod K (polyComp K c σ) m) ∧
      ML.toF (polyMod K (polyComp K c σ) m) = φ (ML.toF c) := by
    intro c hc
    have hcomp_v := M.polyValid_comp hc.1 hσ_v.1
    obtain ⟨hmod_v, hmod_eq, hmod_deg⟩ := M.polyMod_spec hcomp_v hm_v hm_mon.ne_zero
    refine ⟨⟨hmod_v, hmod_deg⟩, ?_⟩
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyMod K (polyComp K c σ) m)) =
      adjoinRootEnd (M.polyToF m) (ML.toF σ) hσ_root (AdjoinRoot.mk (M.polyToF m) (M.polyToF c))
    have hmk_mod : AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyMod K (polyComp K c σ) m)) =
        AdjoinRoot.mk (M.polyToF m) (M.polyToF (polyComp K c σ)) := by
      rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
      obtain ⟨q, hq⟩ := hmod_eq
      exact ⟨-q, by linear_combination -hq⟩
    rw [hmk_mod, M.polyToF_comp hc.1 hσ_v.1, adjoinRootEnd_mk]
    refine Polynomial.induction_on' (M.polyToF c) (fun p q hp hq => ?_) (fun k a => ?_)
    · simp only [Polynomial.add_comp, map_add, hp, hq]
    · simp only [Polynomial.monomial_comp, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        Polynomial.aeval_monomial, AdjoinRoot.algebraMap_eq]
      rfl
  have hpoly : ∀ p : Poly (Poly α), ML.PolyValid p →
      ML.PolyValid (p.map fun c => polyMod K (polyComp K c σ) m) ∧
      ML.polyToF (p.map fun c => polyMod K (polyComp K c σ) m) = (ML.polyToF p).map φ := by
    intro p
    induction p with
    | nil => intro _; exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.polyToF]⟩
    | cons a rest ih =>
        intro hp
        obtain ⟨hav, haeq⟩ := hcoeff a (hp a (by simp))
        obtain ⟨hrv, hreq⟩ := ih (fun c hc => hp c (by simp [hc]))
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hav
          · exact hrv c hc'
        · simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
            Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, haeq, hreq]
  induction P with
  | nil => exact ⟨by intro c hc; simp [bivGalApply] at hc, by simp [bivGalApply, CompFieldModel.bivToF]⟩
  | cons a rest ih =>
      obtain ⟨hav, haeq⟩ := hpoly a (hP a (by simp))
      obtain ⟨hrv, hreq⟩ := ih (fun c hc => hP c (by simp [hc]))
      refine ⟨?_, ?_⟩
      · intro c hc
        simp only [bivGalApply, List.map_cons, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hav
        · exact hrv c hc'
      · change ML.bivToF ((a.map fun c => polyMod K (polyComp K c σ) m) :: bivGalApply K m σ rest) =
          (ML.bivToF (a :: rest)).map (Polynomial.mapRingHom φ)
        rw [CompFieldModel.bivToF_cons, CompFieldModel.bivToF_cons, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_mapRingHom,
          haeq, hreq]

/-! ## Section 3: Fixed Field of `Gal(L / F)` and `groupGalOrbitsAux_spec` -/

/-- If `x ∈ AdjoinRoot m` is fixed by every `F`-algebra automorphism coming from the `deg m`
distinct roots `galElems` of `m` in `AdjoinRoot m`, then `x` lies in the base field `F`. -/
theorem fixed_field_of_galElems {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {galElems : List (Poly α)}
    (hgal_v : ∀ σ ∈ galElems, (M.extFieldModel m hm_v).valid σ)
    (hgal_roots : ∀ σ ∈ galElems, (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m))
      ((M.extFieldModel m hm_v).toF σ) = 0)
    (hgal_nodup : (galElems.map (M.extFieldModel m hm_v).toF).Nodup)
    (hgal_len : galElems.length = (M.polyToF m).natDegree)
    (x : AdjoinRoot (M.polyToF m))
    (hfixed : ∀ (σ : Poly α) (hσ : σ ∈ galElems),
      adjoinRootEnd (M.polyToF m) ((M.extFieldModel m hm_v).toF σ) (hgal_roots σ hσ) x = x) :
    ∃ c : F, AdjoinRoot.of (M.polyToF m) c = x := by
  classical
  let L := AdjoinRoot (M.polyToF m)
  let ML := M.extFieldModel m hm_v
  have hpb := AdjoinRoot.powerBasis hm_mon.ne_zero
  haveI : FiniteDimensional F L := hpb.finite
  have hx_int : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let μ := minpoly F x
  have hμ_mon : μ.Monic := minpoly.monic hx_int
  have hμ_irred : Irreducible μ := minpoly.irreducible hx_int
  by_cases hdeg1 : μ.natDegree ≤ 1
  · have hμ_pos : 1 ≤ μ.natDegree := by
      by_contra h0
      have h0' : μ.natDegree = 0 := by omega
      have h1 : μ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hμ_mon h0'
      have haev : Polynomial.aeval x μ = 0 := minpoly.aeval F x
      rw [h1, map_one] at haev
      exact one_ne_zero haev
    have hμ_eq : μ = Polynomial.X - Polynomial.C (-μ.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1
      have hc1 : μ.coeff 1 = 1 := by
        have : μ.natDegree = 1 := by omega
        rw [← this]; exact hμ_mon.leadingCoeff
      rw [hc1, map_one, one_mul] at h1
      conv_lhs => rw [h1]
      rw [map_neg, sub_neg_eq_add]
    have haev : Polynomial.aeval x μ = 0 := minpoly.aeval F x
    rw [hμ_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    exact ⟨-μ.coeff 0, haev.symm⟩
  · exfalso
    let Ω := AlgebraicClosure F
    let ι : L →ₐ[F] Ω := IsAlgClosed.lift (R := F) (S := L) (M := Ω)
    let rs : List Ω := galElems.map (fun σ => ι (ML.toF σ))
    have hrs_nodup : rs.Nodup := by
      have : rs = (galElems.map ML.toF).map ι := by simp [rs]
      rw [this]; exact hgal_nodup.map ι.injective
    have hrs_roots : ∀ r ∈ rs, r ∈ ((M.polyToF m).map (algebraMap F Ω)).roots := by
      intro r hr
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr
      rw [Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
      have h1 := congrArg ι (hgal_roots σ hσ)
      rw [map_zero, ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def,
        ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def] at h1
      exact h1
    have hsub_rs : (rs : Multiset Ω) ≤ ((M.polyToF m).map (algebraMap F Ω)).roots :=
      (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hrs_nodup)).mpr hrs_roots
    have hcard_le : ((M.polyToF m).map (algebraMap F Ω)).roots.card ≤ rs.length := by
      calc ((M.polyToF m).map (algebraMap F Ω)).roots.card
          ≤ ((M.polyToF m).map (algebraMap F Ω)).natDegree := Polynomial.card_roots' _
        _ = (M.polyToF m).natDegree := hm_mon.natDegree_map _
        _ = rs.length := by simp [rs, hgal_len]
    have hroots_eq : (rs : Multiset Ω) = ((M.polyToF m).map (algebraMap F Ω)).roots :=
      Multiset.eq_of_le_of_card_le hsub_rs (by simpa using hcard_le)
    have hall_hom : ∀ ψ : L →ₐ[F] Ω, ψ x = ι x := by
      intro ψ
      have hroot_ψ : (M.polyToF m).eval₂ (algebraMap F Ω) (ψ (AdjoinRoot.root (M.polyToF m))) = 0 := by
        rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq,
          AdjoinRoot.mk_self, map_zero]
      have hmem_rs : ψ (AdjoinRoot.root (M.polyToF m)) ∈ rs := by
        have hmem : ψ (AdjoinRoot.root (M.polyToF m)) ∈
            ((M.polyToF m).map (algebraMap F Ω)).roots := by
          rw [Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
          exact hroot_ψ
        rw [← hroots_eq] at hmem
        exact hmem
      obtain ⟨σ, hσ, hσ_eq⟩ := List.mem_map.mp hmem_rs
      have hψ_eq : ψ = ι.comp (adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)) := by
        apply AdjoinRoot.algHom_ext
        rw [AlgHom.comp_apply, adjoinRootEnd_root]
        exact hσ_eq.symm
      rw [hψ_eq, AlgHom.comp_apply, hfixed σ hσ]
    have hm_sep : (M.polyToF m).Separable := by
      rw [← Polynomial.separable_map (algebraMap F Ω)]
      have hm_splits_Ω : ((M.polyToF m).map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
      have hm_prod : (M.polyToF m).map (algebraMap F Ω) =
          (rs.map fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C r).prod := by
        have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (Polynomial.Splits.natDegree_eq_card_roots hm_splits_Ω).symm
        rw [(hm_mon.map (algebraMap F Ω)).leadingCoeff, map_one, one_mul, ← hroots_eq] at h1
        simpa using h1.symm
      rw [hm_prod]
      have hsep_list : ∀ l : List Ω, l.Nodup →
          (l.map fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C r).prod.Separable := by
        intro l; induction l with
        | nil => intro _; exact Polynomial.separable_one
        | cons a as ih =>
            intro hnd
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.prod_cons]
            refine (Polynomial.separable_X_sub_C (x := a)).mul (ih hnd.2) ?_
            have hcop_list : ∀ bs : List Ω, a ∉ bs →
                IsCoprime ((Polynomial.X : Polynomial Ω) - Polynomial.C a)
                  (bs.map fun r => (Polynomial.X : Polynomial Ω) - Polynomial.C r).prod := by
              intro bs; induction bs with
              | nil => intro _; exact isCoprime_one_right
              | cons b bs' ihb =>
                  intro hnot
                  rw [List.map_cons, List.prod_cons]
                  refine IsCoprime.mul_right ?_ (ihb fun h => hnot (List.mem_cons_of_mem b h))
                  have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => hnot (h ▸ List.mem_cons_self))
                  exact ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, by
                    calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
                          -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
                        = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
                            rw [map_sub]; ring
                      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hba, map_one]⟩
            exact hcop_list as hnd.1
      exact hsep_list rs hrs_nodup
    have hroot_sep : IsSeparable F (AdjoinRoot.root (M.polyToF m)) := by
      have hmp_root : minpoly F (AdjoinRoot.root (M.polyToF m)) = M.polyToF m :=
        (minpoly.eq_of_irreducible_of_monic hm_fact.out
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hm_mon).symm
      change (minpoly F (AdjoinRoot.root (M.polyToF m))).Separable
      rw [hmp_root]
      exact hm_sep
    haveI : Algebra.IsSeparable F
        (IntermediateField.adjoin F ({AdjoinRoot.root (M.polyToF m)} : Set L)) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F L).mpr hroot_sep
    have hx_mem : x ∈ IntermediateField.adjoin F ({AdjoinRoot.root (M.polyToF m)} : Set L) := by
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
      refine Polynomial.induction_on' P (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
        (fun k c => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (pow_mem (IntermediateField.mem_adjoin_simple_self F _) k)
    have hμ_sep : μ.Separable := IntermediateField.isSeparable_of_mem_isSeparable F L hx_mem
    have hμ_splits : (μ.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
    have hμ_roots_nd : (μ.map (algebraMap F Ω)).roots.Nodup :=
      Polynomial.nodup_roots hμ_sep.map
    have hμ_roots_card : (μ.map (algebraMap F Ω)).roots.card = μ.natDegree := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hμ_splits, hμ_mon.natDegree_map]
    have hιx_mem : ι x ∈ (μ.map (algebraMap F Ω)).roots := by
      rw [Polynomial.mem_roots (hμ_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval F x, map_zero]
    have hex_y : ∃ y ∈ (μ.map (algebraMap F Ω)).roots, y ≠ ι x := by
      by_contra h
      push_neg at h
      have hsub : (μ.map (algebraMap F Ω)).roots ≤ {ι x} :=
        (Multiset.le_iff_subset hμ_roots_nd).mpr fun y hy => by
          rw [Multiset.mem_singleton]; exact h y hy
      have hle := Multiset.card_le_card hsub
      rw [hμ_roots_card, Multiset.card_singleton] at hle
      omega
    obtain ⟨y, hy_mem, hy_ne⟩ := hex_y
    have hy_aeval : Polynomial.aeval y μ = 0 := by
      rw [Polynomial.mem_roots (hμ_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.aeval_def] at hy_mem
      exact hy_mem
    let Kx := IntermediateField.adjoin F ({x} : Set L)
    have hx_Kx : x ∈ Kx := IntermediateField.mem_adjoin_simple_self F x
    have hmp_gen : minpoly F (IntermediateField.adjoin.powerBasis hx_int).gen = μ := by
      rw [IntermediateField.adjoin.powerBasis_gen hx_int]
      exact (minpoly.eq_of_irreducible_of_monic hμ_irred
        (by
          apply (algebraMap Kx L).injective
          rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
          exact minpoly.aeval F x)
        hμ_mon).symm
    let e : AdjoinRoot μ ≃ₐ[F] Kx :=
      AdjoinRoot.equiv' μ (IntermediateField.adjoin.powerBasis hx_int)
        (by rw [hmp_gen, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
        (by
          rw [IntermediateField.adjoin.powerBasis_gen hx_int]
          apply (algebraMap Kx L).injective
          rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
          exact minpoly.aeval F x)
    let ψ₀ : Kx →ₐ[F] Ω :=
      (AdjoinRoot.liftAlgHom μ (Algebra.ofId F Ω) y hy_aeval).comp e.symm.toAlgHom
    have hψ₀_x : ψ₀ ⟨x, hx_Kx⟩ = y := by
      have he_root : e (AdjoinRoot.root μ) = ⟨x, hx_Kx⟩ := by
        simp [e, AdjoinRoot.equiv', IntermediateField.adjoin.powerBasis_gen]
        rfl
      calc ψ₀ ⟨x, hx_Kx⟩
          = AdjoinRoot.liftAlgHom μ (Algebra.ofId F Ω) y hy_aeval (e.symm (e (AdjoinRoot.root μ))) := by
              rw [he_root]; rfl
        _ = AdjoinRoot.liftAlgHom μ (Algebra.ofId F Ω) y hy_aeval (AdjoinRoot.root μ) := by
              rw [e.symm_apply_apply]
        _ = y := AdjoinRoot.liftAlgHom_root ..
    let _ : Algebra Kx Ω := ψ₀.toRingHom.toAlgebra
    let ψ_Kx : L →ₐ[Kx] Ω := IsAlgClosed.lift (R := Kx) (S := L) (M := Ω)
    let ψ : L →ₐ[F] Ω := ψ_Kx.restrictScalars F
    have hψ_x : ψ x = y := by
      have : ψ (algebraMap Kx L ⟨x, hx_Kx⟩) = ψ₀ ⟨x, hx_Kx⟩ := ψ_Kx.commutes ⟨x, hx_Kx⟩
      exact this.trans hψ₀_x
    exact hy_ne (hψ_x.symm.trans (hall_hom ψ))

/-- Helper: if `c ∈ AdjoinRoot m` lies in `Set.range (AdjoinRoot.of m)` and `c = toL a` for a
valid (reduced) `a : Poly α`, then `M.toF (polyCoeff K a 0) = c`. -/
lemma extModel_eq_of_coeff0 {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {a : Poly α} (ha : (M.extFieldModel m hm_v).valid a)
    {c : F} (hc : (M.extFieldModel m hm_v).toF a = AdjoinRoot.of (M.polyToF m) c) :
    M.toF (polyCoeff K a 0) = c := by
  have hm_irred := hm_fact.out
  have hdvd : M.polyToF m ∣ M.polyToF a - Polynomial.C c := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, AdjoinRoot.mk_C]
    exact sub_eq_zero.mpr hc
  have hsub0 : M.polyToF a - Polynomial.C c = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg_lt : (M.polyToF a - Polynomial.C c).natDegree < (M.polyToF m).natDegree := by
      have hm_pos : 0 < (M.polyToF m).natDegree := by
        by_contra h0
        have h0' : (M.polyToF m).natDegree = 0 := by omega
        exact hm_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0']; exact isUnit_one)
      rcases ha.2 with ha0 | hlt
      · rw [ha0, zero_sub, Polynomial.natDegree_neg, Polynomial.natDegree_C]; exact hm_pos
      · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hlt (by simp [hm_pos]))
    omega
  have ha_eq : M.polyToF a = Polynomial.C c := sub_eq_zero.mp hsub0
  have hc0 : M.toF (polyCoeff K a 0) = (M.polyToF a).coeff 0 := by
    cases a with
    | nil => simp [polyCoeff, M.toF_zero, CompFieldModel.polyToF]
    | cons x _ => simp [polyCoeff, CompFieldModel.polyToF_cons]
  rw [hc0, ha_eq, Polynomial.coeff_C_zero]

/-- If a `Nodup` list of monic prime polynomials over a domain all divide `Q`, then their product
divides `Q`. -/
lemma list_prod_dvd_of_nodup_monic_prime {R : Type*} [CommRing R] [IsDomain R]
    (ps : List (Polynomial R)) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Monic ∧ Prime p)
    {Q : Polynomial R} (hdvd : ∀ p ∈ ps, p ∣ Q) : ps.prod ∣ Q := by
  induction ps generalizing Q with
  | nil => simp
  | cons p qs ih =>
      have ⟨hp_m, hp_pr⟩ := hpr p (by simp)
      obtain ⟨w, hw⟩ := hdvd p (by simp)
      rw [List.prod_cons, hw]
      refine mul_dvd_mul_left p (ih (List.nodup_cons.mp hnd).2
        (fun q hq => hpr q (by simp [hq])) fun q hq => ?_)
      have ⟨hq_m, hq_pr⟩ := hpr q (by simp [hq])
      have hq_not_p : ¬ (q ∣ p) := fun hqp => by
        have hassoc := hq_pr.irreducible.associated_of_dvd hp_pr.irreducible hqp
        exact (List.nodup_cons.mp hnd).1 ((Polynomial.eq_of_monic_of_associated hq_m hp_m hassoc) ▸ hq)
      have hq_pw : q ∣ p * w := by rw [← hw]; exact hdvd q (by simp [hq])
      exact (hq_pr.dvd_or_dvd hq_pw).resolve_left hq_not_p

/-- **Main Specification of `groupGalOrbitsAux`**:
Groups a `Nodup` list `fs` of monic irreducible polynomials in `L[X][Z]` closed under `Gal(L/K)`
into `Gal(L/K)`-orbits, producing valid, monic, **irreducible** polynomials in `K[X][Z]` whose
product over `L[X][Z]` equals `(fs.map ML.bivToF).prod`. -/
theorem groupGalOrbitsAux_spec {α : Type} {K : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K F) {m : Poly α} (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] (hm_mon : (M.polyToF m).Monic)
    {galElems : List (Poly α)}
    (hgal_v : ∀ σ ∈ galElems, (M.extFieldModel m hm_v).valid σ)
    (hgal_roots : ∀ σ ∈ galElems, (M.polyToF m).eval₂ (AdjoinRoot.of (M.polyToF m))
      ((M.extFieldModel m hm_v).toF σ) = 0)
    (hgal_nodup : (galElems.map (M.extFieldModel m hm_v).toF).Nodup)
    (hgal_len : galElems.length = (M.polyToF m).natDegree) :
    let ML := M.extFieldModel m hm_v
    let ι : F →+* AdjoinRoot (M.polyToF m) := AdjoinRoot.of (M.polyToF m)
    ∀ (fuel : ℕ) (fs : List (Poly (Poly (Poly α)))),
      (∀ g ∈ fs, ML.BivValid g ∧ (ML.bivToF g).Monic ∧ Irreducible (ML.bivToF g)) →
      (fs.map ML.bivToF).Nodup →
      (∀ g ∈ fs, ∀ σ ∈ galElems, ∃ g' ∈ fs, ML.bivToF (bivGalApply K m σ g) = ML.bivToF g') →
      fs.length < fuel →
      let out := groupGalOrbitsAux K m galElems fuel fs
      (∀ gK ∈ out, M.BivValid gK ∧ (M.bivToF gK).Monic ∧ Irreducible (M.bivToF gK)) ∧
      ((out.map fun gK => (M.bivToF gK).map (Polynomial.mapRingHom ι)).prod =
        (fs.map ML.bivToF).prod) := by
  classical
  let ML := M.extFieldModel m hm_v
  let L := AdjoinRoot (M.polyToF m)
  let ι : F →+* L := AdjoinRoot.of (M.polyToF m)
  have hφ_aut : ∀ (σ : Poly α) (hσ : σ ∈ galElems),
      ∃ e : L ≃ₐ[F] L,
        e.toAlgHom = adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ) := by
    intro σ hσ
    let φ := adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)
    have hpb := AdjoinRoot.powerBasis hm_mon.ne_zero
    have : FiniteDimensional F L := hpb.finite
    have hbij : Function.Bijective φ :=
      ⟨φ.injective, LinearMap.surjective_of_injective (f := φ.toLinearMap) φ.injective⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, rfl⟩
  have hid_mem : ∃ σ₀ ∈ galElems, ML.toF σ₀ = AdjoinRoot.root (M.polyToF m) := by
    have hsub : ((galElems.map ML.toF) : Multiset L) ≤ ((M.polyToF m).map ι).roots := by
      refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hgal_nodup)).mpr fun r hr => ?_
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr
      rw [Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
      exact hgal_roots σ hσ
    have hcard : ((M.polyToF m).map ι).roots.card ≤ (galElems.map ML.toF).length := by
      calc ((M.polyToF m).map ι).roots.card
          ≤ ((M.polyToF m).map ι).natDegree := Polynomial.card_roots' _
        _ = (M.polyToF m).natDegree := hm_mon.natDegree_map _
        _ = (galElems.map ML.toF).length := by simp [hgal_len]
    have heq := Multiset.eq_of_le_of_card_le hsub (by simpa using hcard)
    have hmem : AdjoinRoot.root (M.polyToF m) ∈ (galElems.map ML.toF : Multiset L) := by
      rw [heq, Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
      exact AdjoinRoot.eval₂_root _
    obtain ⟨σ₀, hσ₀, hσ₀_eq⟩ := List.mem_map.mp hmem
    exact ⟨σ₀, hσ₀, hσ₀_eq⟩
  have hcomp_mem : ∀ (σ₁ : Poly α) (hσ₁ : σ₁ ∈ galElems) (σ₂ : Poly α) (hσ₂ : σ₂ ∈ galElems),
      ∃ (σ₃ : Poly α) (hσ₃ : σ₃ ∈ galElems),
        adjoinRootEnd (M.polyToF m) (ML.toF σ₃) (hgal_roots σ₃ hσ₃) =
        (adjoinRootEnd (M.polyToF m) (ML.toF σ₁) (hgal_roots σ₁ hσ₁)).comp
        (adjoinRootEnd (M.polyToF m) (ML.toF σ₂) (hgal_roots σ₂ hσ₂)) := by
    intro σ₁ hσ₁ σ₂ hσ₂
    let ψ := (adjoinRootEnd (M.polyToF m) (ML.toF σ₁) (hgal_roots σ₁ hσ₁)).comp
      (adjoinRootEnd (M.polyToF m) (ML.toF σ₂) (hgal_roots σ₂ hσ₂))
    have hsub : ((galElems.map ML.toF) : Multiset L) ≤ ((M.polyToF m).map ι).roots := by
      refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hgal_nodup)).mpr fun r hr => ?_
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hr
      rw [Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
      exact hgal_roots σ hσ
    have hcard : ((M.polyToF m).map ι).roots.card ≤ (galElems.map ML.toF).length := by
      calc ((M.polyToF m).map ι).roots.card
          ≤ ((M.polyToF m).map ι).natDegree := Polynomial.card_roots' _
        _ = (M.polyToF m).natDegree := hm_mon.natDegree_map _
        _ = (galElems.map ML.toF).length := by simp [hgal_len]
    have heq := Multiset.eq_of_le_of_card_le hsub (by simpa using hcard)
    have hmem : ψ (AdjoinRoot.root (M.polyToF m)) ∈ (galElems.map ML.toF : Multiset L) := by
      rw [heq, Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
        show ι = algebraMap F L from rfl, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    obtain ⟨σ₃, hσ₃, hσ₃_eq⟩ := List.mem_map.mp hmem
    refine ⟨σ₃, hσ₃, ?_⟩
    apply AdjoinRoot.algHom_ext
    rw [adjoinRootEnd_root]
    exact hσ₃_eq
  dsimp only
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel ih =>
      intro fs hfs hnodup hclosed hfuel
      cases fs with
      | nil => exact ⟨by intro g hg; simp [groupGalOrbitsAux] at hg, by simp [groupGalOrbitsAux]⟩
      | cons f rest =>
          unfold groupGalOrbitsAux
          dsimp only
          have hf := hfs f (by simp)
          set conjs := galElems.foldl (fun acc σ =>
            let fσ := bivGalApply K m σ f
            if acc.any (bivEq (extField K m) fσ) then acc else fσ :: acc) []
          have hconjs_inv : ∀ (l : List (Poly α)), (∀ σ ∈ l, σ ∈ galElems) →
              ∀ (acc : List (Poly (Poly (Poly α)))),
                (∀ h ∈ acc, ML.BivValid h ∧ (ML.bivToF h).Monic ∧ Irreducible (ML.bivToF h) ∧
                  ∃ g ∈ f :: rest, ML.bivToF h = ML.bivToF g) →
                (acc.map ML.bivToF).Nodup →
                (∀ h ∈ acc, ∃ σ ∈ galElems, ML.bivToF h = ML.bivToF (bivGalApply K m σ f)) →
                let res := l.foldl (fun acc σ =>
                  let fσ := bivGalApply K m σ f
                  if acc.any (bivEq (extField K m) fσ) then acc else fσ :: acc) acc
                (∀ h ∈ res, ML.BivValid h ∧ (ML.bivToF h).Monic ∧ Irreducible (ML.bivToF h) ∧
                  ∃ g ∈ f :: rest, ML.bivToF h = ML.bivToF g) ∧
                (res.map ML.bivToF).Nodup ∧
                (∀ h ∈ res, ∃ σ ∈ galElems, ML.bivToF h = ML.bivToF (bivGalApply K m σ f)) ∧
                (∀ h ∈ acc, h ∈ res) ∧
                (∀ σ ∈ l, ∃ h ∈ res, ML.bivToF h = ML.bivToF (bivGalApply K m σ f)) := by
            intro l
            induction l with
            | nil =>
                intro _ acc hacc hnd horb
                exact ⟨hacc, hnd, horb, fun _ hh => hh, fun _ h => by simp at h⟩
            | cons σ tl ihl =>
                intro hl acc hacc hnd horb
                have hσ := hl σ (by simp)
                have htl : ∀ τ ∈ tl, τ ∈ galElems := fun τ hτ => hl τ (by simp [hτ])
                have ⟨hfσ_v, _⟩ := bivGalApply_spec M hm_v hm_mon
                  (hgal_v σ hσ) (hgal_roots σ hσ) hf.1
                obtain ⟨g', hg'_mem, hg'_eq⟩ := hclosed f (by simp) σ hσ
                have hg' := hfs g' hg'_mem
                have hfσ_mon : (ML.bivToF (bivGalApply K m σ f)).Monic := by
                  rw [hg'_eq]; exact hg'.2.1
                have hfσ_irred : Irreducible (ML.bivToF (bivGalApply K m σ f)) := by
                  rw [hg'_eq]; exact hg'.2.2
                simp only [List.foldl_cons]
                by_cases hany : acc.any (bivEq (extField K m) (bivGalApply K m σ f)) = true
                · simp only [hany, ↓reduceIte]
                  obtain ⟨h0, hh0_acc, hh0_eq⟩ := List.any_eq_true.mp hany
                  have hh0_biv : ML.bivToF (bivGalApply K m σ f) = ML.bivToF h0 :=
                    (bivEq_spec ML hfσ_v (hacc h0 hh0_acc).1).mp hh0_eq
                  obtain ⟨r1, r2, r3, r4, r5⟩ := ihl htl acc hacc hnd horb
                  refine ⟨r1, r2, r3, r4, fun τ hτ => ?_⟩
                  rcases List.mem_cons.mp hτ with rfl | hτ'
                  · exact ⟨h0, r4 h0 hh0_acc, hh0_biv.symm⟩
                  · exact r5 τ hτ'
                · simp only [hany, Bool.false_eq_true, ↓reduceIte]
                  have hnot_mem : ML.bivToF (bivGalApply K m σ f) ∉ acc.map ML.bivToF := by
                    intro hmem
                    obtain ⟨h0, hh0_acc, hh0_eq⟩ := List.mem_map.mp hmem
                    have hbe := (bivEq_spec ML hfσ_v (hacc h0 hh0_acc).1).mpr hh0_eq.symm
                    exact hany (List.any_eq_true.mpr ⟨h0, hh0_acc, hbe⟩)
                  have hacc' : ∀ h ∈ bivGalApply K m σ f :: acc,
                      ML.BivValid h ∧ (ML.bivToF h).Monic ∧ Irreducible (ML.bivToF h) ∧
                        ∃ g ∈ f :: rest, ML.bivToF h = ML.bivToF g := by
                    intro h hh
                    rcases List.mem_cons.mp hh with rfl | hh'
                    · exact ⟨hfσ_v, hfσ_mon, hfσ_irred, g', hg'_mem, hg'_eq⟩
                    · exact hacc h hh'
                  have hnd' : ((bivGalApply K m σ f :: acc).map ML.bivToF).Nodup :=
                    List.nodup_cons.mpr ⟨hnot_mem, hnd⟩
                  have horb' : ∀ h ∈ bivGalApply K m σ f :: acc,
                      ∃ τ ∈ galElems, ML.bivToF h = ML.bivToF (bivGalApply K m τ f) := by
                    intro h hh
                    rcases List.mem_cons.mp hh with rfl | hh'
                    · exact ⟨σ, hσ, rfl⟩
                    · exact horb h hh'
                  obtain ⟨r1, r2, r3, r4, r5⟩ := ihl htl _ hacc' hnd' horb'
                  refine ⟨r1, r2, r3, fun h hh => r4 h (by simp [hh]), fun τ hτ => ?_⟩
                  rcases List.mem_cons.mp hτ with rfl | hτ'
                  · exact ⟨bivGalApply K m τ f, r4 _ (by simp), rfl⟩
                  · exact r5 τ hτ'
          obtain ⟨hconjs_v, hconjs_nd, hconjs_orb, _, hconjs_all⟩ :=
            hconjs_inv galElems (fun _ h => h) [] (by intro _ h; simp at h) List.nodup_nil
              (by intro _ h; simp at h)
          have hf_in_conjs : ∃ h ∈ conjs, ML.bivToF h = ML.bivToF f := by
            obtain ⟨σ₀, hσ₀, hσ₀_eq⟩ := hid_mem
            obtain ⟨h, hh_c, hh_eq⟩ := hconjs_all σ₀ hσ₀
            refine ⟨h, hh_c, hh_eq.trans ?_⟩
            rw [(bivGalApply_spec M hm_v hm_mon (hgal_v σ₀ hσ₀) (hgal_roots σ₀ hσ₀) hf.1).2]
            have hφ_id : (adjoinRootEnd (M.polyToF m) (ML.toF σ₀) (hgal_roots σ₀ hσ₀)).toRingHom =
                RingHom.id L := by
              have h1 : adjoinRootEnd (M.polyToF m) (ML.toF σ₀) (hgal_roots σ₀ hσ₀) =
                  AlgHom.id F L := by
                apply AdjoinRoot.algHom_ext
                rw [adjoinRootEnd_root, AlgHom.id_apply, hσ₀_eq]
              exact congrArg AlgHom.toRingHom h1
            rw [hφ_id]
            have hmr : Polynomial.mapRingHom (RingHom.id L) = RingHom.id (Polynomial L) :=
              RingHom.ext fun _ => Polynomial.map_id
            rw [hmr, Polynomial.map_id]
          set orbitProdL := conjs.foldl (bivMul (extField K m)) [polyOne (extField K m)]
          have horbProd_spec : ML.BivValid orbitProdL ∧
              ML.bivToF orbitProdL = (conjs.map ML.bivToF).prod := by
            have hfold : ∀ (l : List (Poly (Poly (Poly α)))) (acc : Poly (Poly (Poly α))),
                (∀ h ∈ l, ML.BivValid h) → ML.BivValid acc →
                ML.BivValid (l.foldl (bivMul (extField K m)) acc) ∧
                ML.bivToF (l.foldl (bivMul (extField K m)) acc) =
                  ML.bivToF acc * (l.map ML.bivToF).prod := by
              intro l
              induction l with
              | nil => intro acc _ hacc; exact ⟨hacc, by simp⟩
              | cons a tl ihl =>
                  intro acc hl hacc
                  obtain ⟨hmv, hmeq⟩ := bivMul_spec ML hacc (hl a (by simp))
                  obtain ⟨hv, heq⟩ := ihl _ (fun h hh => hl h (by simp [hh])) hmv
                  refine ⟨hv, ?_⟩
                  simp only [List.foldl_cons, List.map_cons, List.prod_cons, heq, hmeq]
                  ring
            have h1_v : ML.BivValid [polyOne (extField K m)] := by
              intro c hc; simp only [List.mem_singleton] at hc; subst c
              intro d hd; simp only [polyOne, List.mem_singleton] at hd; subst d; exact ML.valid_one
            have h1_eq : ML.bivToF [polyOne (extField K m)] = 1 := by
              simp [CompFieldModel.bivToF, polyOne, CompFieldModel.polyToF, ML.toF_one]
            obtain ⟨hv, heq⟩ := hfold conjs [polyOne (extField K m)]
              (fun h hh => (hconjs_v h hh).1) h1_v
            exact ⟨hv, by rw [heq, h1_eq, one_mul]⟩
          have horbProd_fixed : ∀ (σ : Poly α) (hσ : σ ∈ galElems),
              let φ := (adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)).toRingHom
              (ML.bivToF orbitProdL).map (Polynomial.mapRingHom φ) = ML.bivToF orbitProdL := by
            intro σ hσ φ
            rw [horbProd_spec.2, Polynomial.map_list_prod, List.map_map]
            have hperm : (conjs.map (Polynomial.map (Polynomial.mapRingHom φ) ∘ ML.bivToF)).Perm
                (conjs.map ML.bivToF) := by
              obtain ⟨e, he⟩ := hφ_aut σ hσ
              have he_inj : Function.Injective φ := by
                have : φ = e.toAlgHom.toRingHom := (congrArg AlgHom.toRingHom he).symm
                rw [this]; exact e.injective
              have hφ_inj : Function.Injective (Polynomial.map (Polynomial.mapRingHom φ)) :=
                Polynomial.map_injective _ (Polynomial.map_injective _ he_inj)
              have hnd_lhs : (conjs.map (Polynomial.map (Polynomial.mapRingHom φ) ∘ ML.bivToF)).Nodup := by
                rw [← List.map_map]
                exact hconjs_nd.map hφ_inj
              have hsub_l : ∀ x ∈ conjs.map (Polynomial.map (Polynomial.mapRingHom φ) ∘ ML.bivToF),
                  x ∈ conjs.map ML.bivToF := by
                intro x hx
                obtain ⟨h, hh_c, rfl⟩ := List.mem_map.mp hx
                obtain ⟨τ, hτ, hτ_eq⟩ := hconjs_orb h hh_c
                obtain ⟨σ₃, hσ₃, hσ₃_eq⟩ := hcomp_mem σ hσ τ hτ
                obtain ⟨h', hh'_c, hh'_eq⟩ := hconjs_all σ₃ hσ₃
                refine List.mem_map.mpr ⟨h', hh'_c, ?_⟩
                simp only [Function.comp_apply, hτ_eq]
                rw [(bivGalApply_spec M hm_v hm_mon (hgal_v τ hτ) (hgal_roots τ hτ) hf.1).2,
                  Polynomial.map_map, Polynomial.mapRingHom_comp]
                have hring : φ.comp (adjoinRootEnd (M.polyToF m) (ML.toF τ) (hgal_roots τ hτ)).toRingHom =
                    (adjoinRootEnd (M.polyToF m) (ML.toF σ₃) (hgal_roots σ₃ hσ₃)).toRingHom :=
                  (congrArg AlgHom.toRingHom hσ₃_eq).symm
                rw [hring, ← (bivGalApply_spec M hm_v hm_mon (hgal_v σ₃ hσ₃)
                  (hgal_roots σ₃ hσ₃) hf.1).2, ← hh'_eq]
              have hlen_eq : (conjs.map (Polynomial.map (Polynomial.mapRingHom φ) ∘ ML.bivToF)).length =
                  (conjs.map ML.bivToF).length := by simp
              have hsub_m : (↑(conjs.map (Polynomial.map (Polynomial.mapRingHom φ) ∘ ML.bivToF)) :
                  Multiset (Polynomial (Polynomial L))) ≤ ↑(conjs.map ML.bivToF) :=
                (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd_lhs)).mpr
                  (fun x hx => Multiset.mem_coe.mpr (hsub_l x (Multiset.mem_coe.mp hx)))
              exact Multiset.coe_eq_coe.mp (Multiset.eq_of_le_of_card_le hsub_m (by simpa [hlen_eq]))
            exact hperm.prod_eq
          set orbitProdK : Poly (Poly α) := orbitProdL.map fun cX =>
            polyTrim K (cX.map fun c => polyCoeff K c 0)
          have horbK_spec : M.BivValid orbitProdK ∧
              (M.bivToF orbitProdK).map (Polynomial.mapRingHom ι) = ML.bivToF orbitProdL := by
            have hcoeff_fix : ∀ j k : ℕ,
                ∀ (σ : Poly α) (hσ : σ ∈ galElems),
                  adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)
                    (((ML.bivToF orbitProdL).coeff j).coeff k) =
                  ((ML.bivToF orbitProdL).coeff j).coeff k := by
              intro j k σ hσ
              have h := congrArg (fun P => (P.coeff j).coeff k) (horbProd_fixed σ hσ)
              simpa [Polynomial.coeff_map] using h
            have hlist : ∀ (l : Poly (Poly (Poly α))), ML.BivValid l →
                (∀ cX ∈ l, ∀ c ∈ cX, ∃ a : F, ι a = ML.toF c) →
                M.BivValid (l.map fun cX => polyTrim K (cX.map fun c => polyCoeff K c 0)) ∧
                (M.bivToF (l.map fun cX => polyTrim K (cX.map fun c => polyCoeff K c 0))).map
                  (Polynomial.mapRingHom ι) = ML.bivToF l := by
              intro l
              induction l with
              | nil => intro _ _; exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.bivToF]⟩
              | cons cX tl ihtl =>
                  intro hl hfix
                  have hcX_v := hl cX (by simp)
                  have hsub_poly : ∀ (p : Poly (Poly α)), ML.PolyValid p →
                      (∀ c ∈ p, ∃ a : F, ι a = ML.toF c) →
                      M.PolyValid (p.map fun c => polyCoeff K c 0) ∧
                      (M.polyToF (p.map fun c => polyCoeff K c 0)).map ι = ML.polyToF p := by
                    intro p
                    induction p with
                    | nil => intro _ _; exact ⟨by intro c hc; simp at hc, by simp [CompFieldModel.polyToF]⟩
                    | cons c rest ihr =>
                        intro hp hfc
                        have hc_v := hp c (by simp)
                        obtain ⟨a, ha⟩ := hfc c (by simp)
                        obtain ⟨hrv, hreq⟩ := ihr (fun d hd => hp d (by simp [hd]))
                          (fun d hd => hfc d (by simp [hd]))
                        refine ⟨?_, ?_⟩
                        · intro d hd
                          rcases List.mem_cons.mp hd with rfl | hd'
                          · cases c with
                            | nil => exact M.valid_zero
                            | cons x _ => exact hc_v.1 x (by simp)
                          · exact hrv d hd'
                        · simp only [List.map_cons, CompFieldModel.polyToF_cons, Polynomial.map_add,
                            Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, hreq]
                          rw [extModel_eq_of_coeff0 M hm_v hm_mon hc_v ha.symm, ha]
                  obtain ⟨hpv, hpeq⟩ := hsub_poly cX hcX_v (hfix cX (by simp))
                  obtain ⟨hrv, hreq⟩ := ihtl (fun x hx => hl x (by simp [hx]))
                    (fun x hx => hfix x (by simp [hx]))
                  refine ⟨?_, ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact M.polyValid_trim hpv
                    · exact hrv x hx'
                  · simp only [List.map_cons, CompFieldModel.bivToF_cons, Polynomial.map_add,
                      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
                      Polynomial.coe_mapRingHom, M.polyToF_trim hpv, hpeq, hreq]
            have hall_in_F : ∀ cX ∈ orbitProdL, ∀ c ∈ cX, ∃ a : F, ι a = ML.toF c := by
              have hbiv_get : ∀ (l : Poly (Poly (Poly α))) (j : ℕ) (hj : j < l.length),
                  (ML.bivToF l).coeff j = ML.polyToF l[j] := by
                intro l
                induction l with
                | nil => intro j hj; simp at hj
                | cons a rest ihr =>
                    intro j hj
                    cases j with
                    | zero => simp [CompFieldModel.bivToF_cons]
                    | succ j => simp [CompFieldModel.bivToF_cons, ihr j (by simpa using hj)]
              have hpoly_get : ∀ (p : Poly (Poly α)) (k : ℕ) (hk : k < p.length),
                  (ML.polyToF p).coeff k = ML.toF p[k] := by
                intro p
                induction p with
                | nil => intro k hk; simp at hk
                | cons a rest ihr =>
                    intro k hk
                    cases k with
                    | zero => simp [CompFieldModel.polyToF_cons]
                    | succ k => simp [CompFieldModel.polyToF_cons, ihr k (by simpa using hk)]
              intro cX hcX c hc
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcX
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
              rw [← hpoly_get _ k hk, ← hbiv_get _ j hj]
              exact fixed_field_of_galElems M hm_v hm_mon hgal_v hgal_roots hgal_nodup
                hgal_len _ (hcoeff_fix j k)
            exact hlist orbitProdL horbProd_spec.1 hall_in_F
          have hι_inj : Function.Injective ι := RingHom.injective ι
          have horbK_mon : (M.bivToF orbitProdK).Monic := by
            have hmonL : (ML.bivToF orbitProdL).Monic := by
              rw [horbProd_spec.2]
              have hprod_mon : ∀ (ps : List (Polynomial (Polynomial L))),
                  (∀ p ∈ ps, p.Monic) → ps.prod.Monic := by
                intro ps
                induction ps with
                | nil => intro _; exact Polynomial.monic_one
                | cons p qs ihq =>
                    intro hps
                    rw [List.prod_cons]
                    exact (hps p (by simp)).mul (ihq fun q hq => hps q (by simp [hq]))
              exact hprod_mon _ fun p hp => by
                obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp; exact (hconjs_v h hh).2.1
            rw [← horbK_spec.2] at hmonL
            have hinj : Function.Injective (Polynomial.mapRingHom ι) :=
              Polynomial.map_injective ι hι_inj
            rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective hinj] at hmonL
            exact hinj (by rw [hmonL, map_one])
          have horbK_irred : Irreducible (M.bivToF orbitProdK) := by
            have hinj : Function.Injective (Polynomial.mapRingHom ι) :=
              Polynomial.map_injective ι hι_inj
            have hnot_unit : ¬ IsUnit (M.bivToF orbitProdK) := by
              intro hu
              have huL : IsUnit (ML.bivToF orbitProdL) := by
                rw [← horbK_spec.2]; exact hu.map (Polynomial.mapRingHom (Polynomial.mapRingHom ι))
              obtain ⟨h, hh, _⟩ := hf_in_conjs
              have hdvd : ML.bivToF h ∣ ML.bivToF orbitProdL := by
                rw [horbProd_spec.2]; exact List.dvd_prod (List.mem_map_of_mem hh)
              exact (hconjs_v h hh).2.2.1.not_isUnit (isUnit_of_dvd_unit hdvd huL)
            refine ⟨hnot_unit, fun A B hAB => ?_⟩
            by_contra hneither
            push_neg at hneither
            obtain ⟨hA_nu, hB_nu⟩ := hneither
            have hlc_AB : A.leadingCoeff * B.leadingCoeff = 1 := by
              rw [← Polynomial.leadingCoeff_mul, ← hAB]; exact horbK_mon.leadingCoeff
            have hA_deg_pos : 1 ≤ A.natDegree := by
              by_contra h0
              have h0' : A.natDegree = 0 := by omega
              have hA_eq : A = Polynomial.C A.leadingCoeff := by
                rw [Polynomial.leadingCoeff, h0']; exact Polynomial.eq_C_of_natDegree_eq_zero h0'
              have huA : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc_AB⟩
              exact hA_nu (by rw [hA_eq]; exact Polynomial.isUnit_C.mpr huA)
            have hB_deg_pos : 1 ≤ B.natDegree := by
              by_contra h0
              have h0' : B.natDegree = 0 := by omega
              have hB_eq : B = Polynomial.C B.leadingCoeff := by
                rw [Polynomial.leadingCoeff, h0']; exact Polynomial.eq_C_of_natDegree_eq_zero h0'
              have huB : IsUnit B.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨_, hlc_AB⟩
              exact hB_nu (by rw [hB_eq]; exact Polynomial.isUnit_C.mpr huB)
            set AL := A.map (Polynomial.mapRingHom ι)
            set BL := B.map (Polynomial.mapRingHom ι)
            have hAB_L : (conjs.map ML.bivToF).prod = AL * BL := by
              rw [← horbProd_spec.2, ← horbK_spec.2, hAB, Polynomial.map_mul]
            have hAL_deg : 1 ≤ AL.natDegree := by
              rwa [Polynomial.natDegree_map_eq_of_injective hinj]
            have hBL_deg : 1 ≤ BL.natDegree := by
              rwa [Polynomial.natDegree_map_eq_of_injective hinj]
            have hall_prime : ∀ h ∈ conjs, Prime (ML.bivToF h) := fun h hh =>
              UniqueFactorizationMonoid.irreducible_iff_prime.mp (hconjs_v h hh).2.2.1
            have hex_dvd_A : ∃ h₁ ∈ conjs, ML.bivToF h₁ ∣ AL := by
              by_contra hnone
              push_neg at hnone
              have hall_B : ∀ h ∈ conjs, ML.bivToF h ∣ BL := fun h hh =>
                ((hall_prime h hh).dvd_or_dvd (by
                  rw [← hAB_L]; exact List.dvd_prod (List.mem_map_of_mem hh))).resolve_left (hnone h hh)
              have hprod_dvd_B : (conjs.map ML.bivToF).prod ∣ BL :=
                list_prod_dvd_of_nodup_monic_prime (conjs.map ML.bivToF) hconjs_nd
                  (fun p hp => by
                    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
                    exact ⟨(hconjs_v h hh).2.1, hall_prime h hh⟩)
                  (fun p hp => by
                    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp; exact hall_B h hh)
              rw [hAB_L] at hprod_dvd_B
              obtain ⟨w, hw⟩ := hprod_dvd_B
              have hBL_ne : BL ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hBL_deg; omega
              have h1 : AL * w = 1 := mul_left_cancel₀ hBL_ne (by linear_combination -hw)
              have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨w, h1⟩)
              omega
            obtain ⟨h₁, hh₁_c, hh₁_dvd⟩ := hex_dvd_A
            have hall_A : ∀ h ∈ conjs, ML.bivToF h ∣ AL := by
              intro h hh
              obtain ⟨τ₁, hτ₁, hτ₁_eq⟩ := hconjs_orb h₁ hh₁_c
              obtain ⟨τ₂, hτ₂, hτ₂_eq⟩ := hconjs_orb h hh
              obtain ⟨e₁, he₁⟩ := hφ_aut τ₁ hτ₁
              obtain ⟨e₂, he₂⟩ := hφ_aut τ₂ hτ₂
              let ψ : L →ₐ[F] L := e₂.toAlgHom.comp e₁.symm.toAlgHom
              have hψ_A : AL.map (Polynomial.mapRingHom ψ.toRingHom) = AL := by
                simp only [AL, Polynomial.map_map, Polynomial.mapRingHom_comp]
                have hcomp : ψ.toRingHom.comp ι = ι := RingHom.ext fun a => ψ.commutes a
                rw [hcomp]
              have hψ_h : (ML.bivToF h₁).map (Polynomial.mapRingHom ψ.toRingHom) = ML.bivToF h := by
                rw [hτ₁_eq, hτ₂_eq,
                  (bivGalApply_spec M hm_v hm_mon (hgal_v τ₁ hτ₁) (hgal_roots τ₁ hτ₁) hf.1).2,
                  (bivGalApply_spec M hm_v hm_mon (hgal_v τ₂ hτ₂) (hgal_roots τ₂ hτ₂) hf.1).2,
                  Polynomial.map_map, Polynomial.mapRingHom_comp]
                have hring : ψ.toRingHom.comp (adjoinRootEnd (M.polyToF m) (ML.toF τ₁)
                    (hgal_roots τ₁ hτ₁)).toRingHom =
                    (adjoinRootEnd (M.polyToF m) (ML.toF τ₂) (hgal_roots τ₂ hτ₂)).toRingHom := by
                  refine RingHom.ext fun z => ?_
                  have hz1 : (adjoinRootEnd (M.polyToF m) (ML.toF τ₁) (hgal_roots τ₁ hτ₁)) z = e₁ z :=
                    congrArg (fun f : L →ₐ[F] L => f z) he₁.symm
                  have hz2 : (adjoinRootEnd (M.polyToF m) (ML.toF τ₂) (hgal_roots τ₂ hτ₂)) z = e₂ z :=
                    congrArg (fun f : L →ₐ[F] L => f z) he₂.symm
                  change e₂ (e₁.symm ((adjoinRootEnd (M.polyToF m) (ML.toF τ₁) (hgal_roots τ₁ hτ₁)) z)) = _
                  rw [hz1, e₁.symm_apply_apply]
                  exact hz2.symm
                rw [hring]
              have hmap_dvd := map_dvd (Polynomial.mapRingHom (Polynomial.mapRingHom ψ.toRingHom)) hh₁_dvd
              rw [Polynomial.coe_mapRingHom, hψ_h, hψ_A] at hmap_dvd
              exact hmap_dvd
            have hprod_dvd_A : (conjs.map ML.bivToF).prod ∣ AL :=
              list_prod_dvd_of_nodup_monic_prime (conjs.map ML.bivToF) hconjs_nd
                (fun p hp => by
                  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
                  exact ⟨(hconjs_v h hh).2.1, hall_prime h hh⟩)
                (fun p hp => by
                  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp; exact hall_A h hh)
            rw [hAB_L] at hprod_dvd_A
            obtain ⟨w, hw⟩ := hprod_dvd_A
            have hAL_ne : AL ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hAL_deg; omega
            have h1 : BL * w = 1 := mul_left_cancel₀ hAL_ne (by linear_combination -hw)
            have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨w, h1⟩)
            omega
          set remaining := rest.filter fun g => !conjs.any (bivEq (extField K m) g)
          have hrem_mem_iff : ∀ g ∈ rest, g ∈ remaining ↔ ML.bivToF g ∉ conjs.map ML.bivToF := by
            intro g hg
            simp only [remaining, List.mem_filter, hg, true_and, Bool.not_eq_true',
              Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists, not_and]
            constructor
            · intro h hmem
              obtain ⟨c, hc, hceq⟩ := List.mem_map.mp hmem
              exact h c hc ((bivEq_spec ML (hfs g (by simp [hg])).1 (hconjs_v c hc).1).mpr hceq.symm)
            · intro h c hc hbe
              exact h (List.mem_map.mpr ⟨c, hc, ((bivEq_spec ML (hfs g (by simp [hg])).1 (hconjs_v c hc).1).mp hbe).symm⟩)
          have hrem_v : ∀ g ∈ remaining, ML.BivValid g ∧ (ML.bivToF g).Monic ∧ Irreducible (ML.bivToF g) :=
            fun g hg => hfs g (by simp [(List.mem_filter.mp hg).1])
          have hrem_nd : (remaining.map ML.bivToF).Nodup :=
            ((List.nodup_cons.mp hnodup).2).sublist ((List.filter_sublist).map _)
          have hrem_closed : ∀ g ∈ remaining, ∀ σ ∈ galElems,
              ∃ g' ∈ remaining, ML.bivToF (bivGalApply K m σ g) = ML.bivToF g' := by
            intro g hg σ hσ
            have hg_rest := (List.mem_filter.mp hg).1
            obtain ⟨g', hg'_mem, hg'_eq⟩ := hclosed g (by simp [hg_rest]) σ hσ
            have hg'_not_conjs : ML.bivToF g' ∉ conjs.map ML.bivToF := by
              intro hmem
              obtain ⟨h, hh_c, hh_eq⟩ := List.mem_map.mp hmem
              obtain ⟨τ, hτ, hτ_eq⟩ := hconjs_orb h hh_c
              obtain ⟨eσ, heσ⟩ := hφ_aut σ hσ
              obtain ⟨eτ, heτ⟩ := hφ_aut τ hτ
              let ψ : L →ₐ[F] L := eσ.symm.toAlgHom.comp eτ.toAlgHom
              have hsub : ((galElems.map ML.toF) : Multiset L) ≤ ((M.polyToF m).map ι).roots := by
                refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hgal_nodup)).mpr fun r hr => ?_
                obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
                rw [Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
                exact hgal_roots ρ hρ
              have hcard : ((M.polyToF m).map ι).roots.card ≤ (galElems.map ML.toF).length := by
                calc ((M.polyToF m).map ι).roots.card
                    ≤ ((M.polyToF m).map ι).natDegree := Polynomial.card_roots' _
                  _ = (M.polyToF m).natDegree := hm_mon.natDegree_map _
                  _ = (galElems.map ML.toF).length := by simp [hgal_len]
              have heq_r := Multiset.eq_of_le_of_card_le hsub (by simpa using hcard)
              have hmem_r : ψ (AdjoinRoot.root (M.polyToF m)) ∈ (galElems.map ML.toF : Multiset L) := by
                rw [heq_r, Polynomial.mem_roots (hm_mon.map _).ne_zero, Polynomial.IsRoot,
                  Polynomial.eval_map, show ι = algebraMap F L from rfl, ← Polynomial.aeval_def,
                  Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
              obtain ⟨σ', hσ', hσ'_eq⟩ := List.mem_map.mp hmem_r
              have hψ_eq : ψ = adjoinRootEnd (M.polyToF m) (ML.toF σ') (hgal_roots σ' hσ') := by
                apply AdjoinRoot.algHom_ext
                rw [adjoinRootEnd_root]
                exact hσ'_eq.symm
              obtain ⟨h0, hh0_c, hh0_eq⟩ := hconjs_all σ' hσ'
              have hg_eq_h0 : ML.bivToF g = ML.bivToF h0 := by
                have h1 : (ML.bivToF g).map (Polynomial.mapRingHom eσ.toRingHom) =
                    (ML.bivToF f).map (Polynomial.mapRingHom eτ.toRingHom) := by
                  have htmp := hg'_eq.trans (hh_eq.symm.trans hτ_eq)
                  rw [(bivGalApply_spec M hm_v hm_mon (hgal_v σ hσ) (hgal_roots σ hσ)
                    (hfs g (by simp [hg_rest])).1).2,
                    (bivGalApply_spec M hm_v hm_mon (hgal_v τ hτ) (hgal_roots τ hτ) hf.1).2] at htmp
                  have hringσ : (adjoinRootEnd (M.polyToF m) (ML.toF σ) (hgal_roots σ hσ)).toRingHom =
                      eσ.toRingHom := (congrArg AlgHom.toRingHom heσ).symm
                  have hringτ : (adjoinRootEnd (M.polyToF m) (ML.toF τ) (hgal_roots τ hτ)).toRingHom =
                      eτ.toRingHom := (congrArg AlgHom.toRingHom heτ).symm
                  rwa [hringσ, hringτ] at htmp
                have h2 := congrArg (Polynomial.map (Polynomial.mapRingHom eσ.symm.toRingHom)) h1
                simp only [Polynomial.map_map, Polynomial.mapRingHom_comp] at h2
                have hlhs : (eσ.symm.toRingHom.comp eσ.toRingHom) = RingHom.id L :=
                  RingHom.ext fun z => eσ.symm_apply_apply z
                have hrhs : (eσ.symm.toRingHom.comp eτ.toRingHom) =
                    (adjoinRootEnd (M.polyToF m) (ML.toF σ') (hgal_roots σ' hσ')).toRingHom :=
                  congrArg AlgHom.toRingHom hψ_eq
                rw [hlhs, hrhs] at h2
                have hmr : Polynomial.mapRingHom (RingHom.id L) = RingHom.id (Polynomial L) :=
                  RingHom.ext fun _ => Polynomial.map_id
                rw [hmr, Polynomial.map_id] at h2
                rw [h2, ← (bivGalApply_spec M hm_v hm_mon (hgal_v σ' hσ') (hgal_roots σ' hσ') hf.1).2,
                  ← hh0_eq]
              exact ((hrem_mem_iff g hg_rest).mp hg) (hg_eq_h0 ▸ List.mem_map_of_mem hh0_c)
            have hg'_rest : g' ∈ rest := by
              rcases List.mem_cons.mp hg'_mem with rfl | hg'_r
              · exfalso
                obtain ⟨h0, hh0_c, hh0_eq⟩ := hf_in_conjs
                exact hg'_not_conjs (hh0_eq ▸ List.mem_map_of_mem hh0_c)
              · exact hg'_r
            exact ⟨g', (hrem_mem_iff g' hg'_rest).mpr hg'_not_conjs, hg'_eq⟩
          have hrem_len : remaining.length < fuel := by
            have hle : remaining.length ≤ rest.length := List.length_filter_le _ _
            simp only [List.length_cons] at hfuel
            omega
          obtain ⟨hih_v, hih_prod⟩ := ih remaining hrem_v hrem_nd hrem_closed hrem_len
          refine ⟨?_, ?_⟩
          · intro gK hgK
            rcases List.mem_cons.mp hgK with rfl | hgK'
            · exact ⟨horbK_spec.1, horbK_mon, horbK_irred⟩
            · exact hih_v gK hgK'
          · change ((orbitProdK :: groupGalOrbitsAux K m galElems fuel remaining).map
                fun gK => (M.bivToF gK).map (Polynomial.mapRingHom ι)).prod =
              ((f :: rest).map ML.bivToF).prod
            rw [List.map_cons, List.prod_cons, horbK_spec.2, horbProd_spec.2, hih_prod]
            have hperm : (conjs.map ML.bivToF ++ remaining.map ML.bivToF).Perm ((f :: rest).map ML.bivToF) := by
              have hdisj : List.Disjoint (conjs.map ML.bivToF) (remaining.map ML.bivToF) := by
                intro x hx1 hx2
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx2
                exact ((hrem_mem_iff g (List.mem_filter.mp hg).1).mp hg) hx1
              have hnd_app : (conjs.map ML.bivToF ++ remaining.map ML.bivToF).Nodup :=
                List.nodup_append.mpr ⟨hconjs_nd, hrem_nd, fun x hx1 y hx2 hxy => hdisj (hxy ▸ hx1) hx2⟩
              refine (List.perm_ext_iff_of_nodup hnd_app hnodup).mpr fun x => ?_
              simp only [List.mem_append]
              constructor
              · rintro (hx | hx)
                · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
                  obtain ⟨g, hg, hge⟩ := (hconjs_v h hh).2.2.2
                  exact List.mem_map.mpr ⟨g, hg, hge.symm⟩
                · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
                  exact List.mem_map_of_mem (by simp [(List.mem_filter.mp hg).1])
              · intro hx
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
                rcases List.mem_cons.mp hg with rfl | hg'
                · left
                  obtain ⟨h, hh, hheq⟩ := hf_in_conjs
                  exact List.mem_map.mpr ⟨h, hh, hheq⟩
                · by_cases hc : ML.bivToF g ∈ conjs.map ML.bivToF
                  · exact Or.inl hc
                  · exact Or.inr (List.mem_map_of_mem ((hrem_mem_iff g hg').mpr hc))
            rw [← List.prod_append, hperm.prod_eq]

end FODecide.FinFields
