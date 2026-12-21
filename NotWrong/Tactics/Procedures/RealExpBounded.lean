/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpDim1

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Abhyankar's Inequality, Residue Lifting, and Linear-Dependence Reduction for Khovanskii Points

This module builds the next algebraic/valuation-theoretic steps toward `IsPolySysEC mwFullAxioms`:
1. **`abhyankar_alg_indep`**: Full Abhyankar inequality for `V = convexHullSubring hM hN ι`:
   if `t : Fin p → V` have `resEmb(M)`-algebraically independent residues in `ResField hM hN ι`,
   and `u : Fin m → N` are nonzero and valuation-independent over `V^×`, then
   `Sum.elim (fun j => (t j).1) u : Fin p ⊕ Fin m → N` is `M`-algebraically independent in `N`.
2. **`khovanskii_res_lift_of_mem_range`**: If `b ∈ V^n` solves `P(b, e^b) = 0` and every
   `res(b j)` lies in `Set.range (resEmb hM hN ι)`, then `P` has an exact solution `c ∈ M^n`.
3. **`khovanskii_not_all_unbounded`**: No Khovanskii point `b* ∈ N^n` (`n ≥ 1`) over `M` has
   all `n` coordinates `ℚ`-linearly independent modulo `V`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section AbhyankarAndResLift

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]

/-- If `x ∈ V` has nonzero residue in `ResField hM hN ι`, then `x ≠ 0` and `x⁻¹ ∈ V`. -/
lemma inv_mem_convexHull_of_res_ne_zero (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) (x : convexHullSubring hM hN ι) :
    letI := mwField hN
    Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) x ≠ 0 →
    x.1 ≠ 0 ∧ x.1⁻¹ ∈ convexHullSubring hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hne
  have hnot_m : x ∉ infinitesimalIdeal hM hN ι := fun hm =>
    hne (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hx0 : x.1 ≠ 0 := by
    intro h0; apply hnot_m
    intro c hc
    rw [h0, abs_zero, ← emb_zero hM hN ι]
    exact emb_lt hM hN ι hc
  refine ⟨hx0, ?_⟩
  by_contra hnot_inv
  exact hnot_m (mem_infinitesimal_of_inv_not_mem_convexHull hM hN ι x.2 hnot_inv)

/-- **Full Abhyankar's Inequality** for `V = convexHullSubring hM hN ι`:
if `t : Fin p → V` have `resEmb(M)`-algebraically independent residues in `ResField hM hN ι`,
and `u : Fin m → N` are nonzero and valuation-independent over `V^×`, then
`Sum.elim (fun j => (t j).1) u : Fin p ⊕ Fin m → N` is `M`-algebraically independent in `N`. -/
theorem abhyankar_alg_indep (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {p m : ℕ}
    (t : Fin p → convexHullSubring hM hN ι) (u : Fin m → N) :
    letI := mwField hM; letI := mwField hN
    AlgebraicIndependent (resEmb hM hN ι).fieldRange
      (fun j => Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) (t j)) →
    (∀ i, u i ≠ 0) →
    (∀ a : Fin m → ℤ,
      (∏ i : Fin m, (u i) ^ (a i)) ∈ convexHullSubring hM hN ι →
      (∏ i : Fin m, (u i) ^ (a i))⁻¹ ∈ convexHullSubring hM hN ι →
      a = 0) →
    AlgebraicIndependent (embRingHom hM hN ι).fieldRange
      (Sum.elim (fun j => (t j).1) u) := by
  classical
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro ht_ind hu_ne hval_ind
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  let Cres : Subfield (ResField hM hN ι) := (resEmb hM hN ι).fieldRange
  let V := convexHullSubring hM hN ι
  let mId := infinitesimalIdeal hM hN ι
  let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk mId
  -- Map `C →+* V` and `C →+* Cres`
  have hC_sub_V : ∀ c : C, c.1 ∈ V := fun c => by
    obtain ⟨a, ha⟩ := c.2; rw [← ha]; exact emb_mem_convexHull hM hN ι a
  let CtoV : C →+* V :=
    { toFun := fun c => ⟨c.1, hC_sub_V c⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC_to_Cres : ∀ c : C, mkV (CtoV c) ∈ Cres := fun c => by
    obtain ⟨a, ha⟩ := c.2
    refine ⟨a, ?_⟩
    change mkV ⟨ι a, emb_mem_convexHull hM hN ι a⟩ = mkV ⟨c.1, hC_sub_V c⟩
    congr 1; exact Subtype.ext ha
  let CtoCres : C →+* Cres :=
    { toFun := fun c => ⟨mkV (CtoV c), hC_to_Cres c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (by change mkV (CtoV (a * b)) = mkV (CtoV a) * mkV (CtoV b); rw [map_mul, map_mul])
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (by change mkV (CtoV (a + b)) = mkV (CtoV a) + mkV (CtoV b); rw [map_add, map_add]) }
  have hCtoCres_inj : Function.Injective CtoCres := RingHom.injective CtoCres
  rw [algebraicIndependent_iff]
  intro P hP0
  by_contra hPne
  -- Rewrite `P : MvPolynomial (Fin p ⊕ Fin m) C` as a polynomial in `Fin m` with coeffs in `MvPolynomial (Fin p) C`
  let eqv : MvPolynomial (Fin p ⊕ Fin m) C ≃ₐ[C] MvPolynomial (Fin m) (MvPolynomial (Fin p) C) :=
    (MvPolynomial.renameEquiv C (Equiv.sumComm (Fin p) (Fin m))).trans
      (MvPolynomial.sumAlgEquiv C (Fin m) (Fin p))
  let Q : MvPolynomial (Fin m) (MvPolynomial (Fin p) C) := eqv P
  have hQne : Q ≠ 0 := fun h0 => hPne (eqv.injective (h0.trans (map_zero eqv).symm))
  have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  -- For each `β ∈ Q.support`, evaluate `Q.coeff β` at `t` inside `V`
  let evT_V : MvPolynomial (Fin p) C →+* V := MvPolynomial.eval₂Hom CtoV t
  have hevT_res : ∀ f : MvPolynomial (Fin p) C, f ≠ 0 →
      mkV (evT_V f) ≠ 0 := by
    intro f hf
    have hcomp : mkV (evT_V f) =
        MvPolynomial.aeval (fun j => mkV (t j)) (MvPolynomial.map CtoCres f) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      dsimp only [evT_V]
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
      rfl
    rw [hcomp]
    intro h0
    have hmap0 := (algebraicIndependent_iff.mp ht_ind) (MvPolynomial.map CtoCres f) h0
    apply hf
    exact MvPolynomial.map_injective CtoCres hCtoCres_inj (hmap0.trans (map_zero _).symm)
  -- Define `term β := (evT_V (Q.coeff β)).1 * ∏ i, (u i)^(β i)`
  let term : (Fin m →₀ ℕ) → N := fun β =>
    (evT_V (Q.coeff β)).1 * ∏ i : Fin m, (u i) ^ (β i)
  have hsum0 : ∑ β ∈ Q.support, term β = 0 := by
    have hev_eq : MvPolynomial.aeval (Sum.elim (fun j => (t j).1) u) P =
        ∑ β ∈ Q.support, term β := by
      have h1 : P = eqv.symm Q := (eqv.symm_apply_apply P).symm
      rw [h1]
      have hsymm : ∀ R : MvPolynomial (Fin m) (MvPolynomial (Fin p) C),
          MvPolynomial.aeval (Sum.elim (fun j => (t j).1) u) (eqv.symm R) =
          MvPolynomial.eval₂ (MvPolynomial.aeval (fun j => (t j).1)).toRingHom u R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C f =>
            simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            induction f using MvPolynomial.induction_on with
            | C c => simp [eqv]
            | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
            | mul_X f₁ j ih₁ =>
                simp only [map_mul, ih₁]
                congr 1
                have hX : eqv.symm (MvPolynomial.C (MvPolynomial.X j)) = MvPolynomial.X (Sum.inl j) := by
                  apply eqv.injective
                  simp [eqv, MvPolynomial.sumAlgEquiv_X_inr]
                rw [hX, MvPolynomial.aeval_X, Sum.elim_inl, MvPolynomial.aeval_X]
        | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X r₁ i ih₁ =>
            rw [map_mul, map_mul, MvPolynomial.eval₂_mul, ih₁, MvPolynomial.eval₂_X]
            congr 1
            have hX : eqv.symm (MvPolynomial.X i) = MvPolynomial.X (Sum.inr i) := by
              apply eqv.injective
              simp [eqv, MvPolynomial.sumAlgEquiv_X_inl]
            rw [hX, MvPolynomial.aeval_X, Sum.elim_inr]
      rw [hsymm Q, MvPolynomial.eval₂_eq]
      refine Finset.sum_congr rfl fun β _ => ?_
      dsimp only [term]
      congr 1
      · have hev_sub : ∀ f : MvPolynomial (Fin p) C,
            (evT_V f).1 = MvPolynomial.aeval (fun j => (t j).1) f := by
          intro f
          induction f using MvPolynomial.induction_on with
          | C c => simp [evT_V, CtoV]; rfl
          | add f₁ f₂ ih₁ ih₂ =>
              rw [map_add, map_add]; exact congr_arg₂ (· + ·) ih₁ ih₂
          | mul_X f₁ j ih₁ =>
              rw [map_mul, map_mul, MvPolynomial.aeval_X]
              exact congr_arg₂ (· * ·) ih₁ (by dsimp only [evT_V]; rw [MvPolynomial.eval₂Hom_X'])
        exact (hev_sub (Q.coeff β)).symm
      · rw [← Finset.prod_subset (Finset.subset_univ β.support)]
        intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [← hev_eq]; exact hP0
  -- Pick `β₀ ∈ Q.support` maximizing `|term β|`
  obtain ⟨β₀, hβ₀_mem, hβ₀_max⟩ := Q.support.exists_max_image (fun β => |term β|) hsupp_ne
  have hQβ₀_ne : Q.coeff β₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hβ₀_mem
  have hβ₀_unit := inv_mem_convexHull_of_res_ne_zero hM hN ι (evT_V (Q.coeff β₀))
    (hevT_res (Q.coeff β₀) hQβ₀_ne)
  have hT₀_ne : term β₀ ≠ 0 :=
    mul_ne_zero hβ₀_unit.1 (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu_ne i))
  have hT₀_abs_pos : (0 : N) < |term β₀| := abs_pos.mpr hT₀_ne
  have hdiv0 : 1 + ∑ β ∈ Q.support.erase β₀, term β / term β₀ = 0 := by
    have h1 := congr_arg (· / term β₀) hsum0
    rw [zero_div, Finset.sum_div, ← Finset.add_sum_erase _ _ hβ₀_mem, div_self hT₀_ne] at h1
    exact h1
  -- Show each `term β / term β₀` (`β ≠ β₀`) lies in `mId`
  have hratio_m : ∀ β ∈ Q.support.erase β₀,
      ∃ hV : term β / term β₀ ∈ V, ⟨term β / term β₀, hV⟩ ∈ mId := by
    intro β hβ_er
    have hβ_ne : β ≠ β₀ := (Finset.mem_erase.mp hβ_er).1
    have hβ_mem : β ∈ Q.support := (Finset.mem_erase.mp hβ_er).2
    have hle1 : |term β / term β₀| ≤ 1 := by
      rw [abs_div, div_le_one hT₀_abs_pos]
      exact hβ₀_max β hβ_mem
    have hV : term β / term β₀ ∈ V := ⟨1, by rwa [emb_one hM hN ι]⟩
    refine ⟨hV, ?_⟩
    have hQβ_ne : Q.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ_mem
    have hβ_unit := inv_mem_convexHull_of_res_ne_zero hM hN ι (evT_V (Q.coeff β))
      (hevT_res (Q.coeff β) hQβ_ne)
    have hTβ_ne : term β ≠ 0 :=
      mul_ne_zero hβ_unit.1 (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu_ne i))
    apply mem_infinitesimal_of_inv_not_mem_convexHull hM hN ι hV
    intro hinv_V
    -- `term β / term β₀ = (c_β / c_{β₀}) * ∏ u_i^{β_i - β₀_i}`
    let a : Fin m → ℤ := fun i => (β i : ℤ) - (β₀ i : ℤ)
    have hane : a ≠ 0 := by
      intro h0; apply hβ_ne; ext i
      have hi : (β i : ℤ) - (β₀ i : ℤ) = 0 := congr_fun h0 i
      exact_mod_cast sub_eq_zero.mp hi
    have hprod_eq : term β / term β₀ =
        ((evT_V (Q.coeff β)).1 * (evT_V (Q.coeff β₀)).1⁻¹) * ∏ i : Fin m, (u i) ^ (a i) := by
      dsimp only [term, a]
      rw [mul_div_mul_comm, div_eq_mul_inv]
      congr 1
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hu_ne i), zpow_natCast, zpow_natCast]
    have hprod_V : (∏ i : Fin m, (u i) ^ (a i)) ∈ V := by
      have hmul : ((evT_V (Q.coeff β₀)).1 * (evT_V (Q.coeff β)).1⁻¹) * (term β / term β₀) =
          ∏ i : Fin m, (u i) ^ (a i) := by
        rw [hprod_eq]; field_simp [hβ_unit.1, hβ₀_unit.1]
      rw [← hmul]
      exact V.mul_mem (V.mul_mem (evT_V (Q.coeff β₀)).2 hβ_unit.2) hV
    have hprod_inv_V : (∏ i : Fin m, (u i) ^ (a i))⁻¹ ∈ V := by
      have hmul : ((evT_V (Q.coeff β)).1 * (evT_V (Q.coeff β₀)).1⁻¹) * (term β / term β₀)⁻¹ =
          (∏ i : Fin m, (u i) ^ (a i))⁻¹ := by
        rw [hprod_eq, mul_inv]; field_simp [hβ_unit.1, hβ₀_unit.1]
      rw [← hmul]
      exact V.mul_mem (V.mul_mem (evT_V (Q.coeff β)).2 hβ₀_unit.2) hinv_V
    exact hane (hval_ind a hprod_V hprod_inv_V)
  -- Sum of infinitesimals is infinitesimal, contradicting `1 + sum = 0`!
  have hsum_m : ∀ (S : Finset (Fin m →₀ ℕ)),
      (∀ β ∈ S, ∃ hV : term β / term β₀ ∈ V, ⟨term β / term β₀, hV⟩ ∈ mId) →
      ∃ hV : (∑ β ∈ S, term β / term β₀) ∈ V, ⟨∑ β ∈ S, term β / term β₀, hV⟩ ∈ mId := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨V.zero_mem, mId.zero_mem⟩
    | @insert β S hβ ih =>
        intro hS
        obtain ⟨hV1, hm1⟩ := hS β (Finset.mem_insert_self β S)
        obtain ⟨hV2, hm2⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
        refine ⟨by rw [Finset.sum_insert hβ]; exact V.add_mem hV1 hV2, ?_⟩
        have hsum_add : (⟨∑ x ∈ insert β S, term x / term β₀,
            by rw [Finset.sum_insert hβ]; exact V.add_mem hV1 hV2⟩ : V) =
            ⟨term β / term β₀, hV1⟩ + ⟨∑ x ∈ S, term x / term β₀, hV2⟩ :=
          Subtype.ext (Finset.sum_insert hβ)
        rw [hsum_add]
        exact mId.add_mem hm1 hm2
  obtain ⟨hsumV, hsum_inf⟩ := hsum_m (Q.support.erase β₀) hratio_m
  have hone_inf : (1 : V) ∈ mId := by
    have hneg : (⟨∑ β ∈ Q.support.erase β₀, term β / term β₀, hsumV⟩ : V) = -1 := by
      apply Subtype.ext
      change ∑ β ∈ Q.support.erase β₀, term β / term β₀ = -1
      linarith
    have h1 := mId.neg_mem hsum_inf
    rw [hneg, neg_neg] at h1
    exact h1
  have hlt : |(1 : N)| < ι (1 : M) := hone_inf 1 zero_lt_one
  rw [abs_one, emb_one hM hN ι] at hlt
  exact lt_irrefl (1 : N) hlt

/-- **Residue Lifting (when residues lie in `M`)**:
If `b ∈ V^n` solves `P(b, e^b) = 0` in `N`, and every `res(b j)` lies in `Set.range (resEmb hM hN ι)`,
then `P` has an exact solution `c ∈ M^n`. -/
theorem polySys_sol_of_res_in_M (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n r : ℕ}
    (P : letI := mwField hM; Fin r → MvPolynomial (Fin (n + n)) M)
    (b : Fin n → convexHullSubring hM hN ι) :
    letI := mwField hM; letI := mwField hN
    (∀ j : Fin n, ∃ c : M,
      Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) (b j) = resEmb hM hN ι c) →
    (∀ i : Fin r, aeval (expLiftRing (mExp (M := N)) n (fun j => (b j).1))
      (MvPolynomial.map (embRingHom hM hN ι) (P i)) = 0) →
    ∃ c : Fin n → M, ∀ i : Fin r, aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro hres hb0
  choose c hc using hres
  refine ⟨c, fun i => ?_⟩
  let V := convexHullSubring hM hN ι
  let mId := infinitesimalIdeal hM hN ι
  let mkV : V →+* ResField hM hN ι := Ideal.Quotient.mk mId
  -- Show `resEmb (P_i(c, e^c)) = 0`, then use injectivity of `resEmb`!
  have hres0 : resEmb hM hN ι (aeval (expLiftRing (mExp (M := M)) n c) (P i)) = 0 := by
    -- Lift `expLiftRing (mExp (M := N)) n (fun j => (b j).1)` to `V`
    let bLiftV : Fin (n + n) → V := fun k =>
      if h : k.1 < n then b ⟨k.1, h⟩
      else ⟨mExp (b ⟨k.1 - n, by omega⟩).1, mExp_mem_convexHull hM hN ι (b ⟨k.1 - n, by omega⟩).2⟩
    have hbLift_val : ∀ k, (bLiftV k).1 = expLiftRing (mExp (M := N)) n (fun j => (b j).1) k := by
      intro k; dsimp only [bLiftV, expLiftRing]; split_ifs <;> rfl
    have hbLift_res : ∀ k, mkV (bLiftV k) =
        resEmb hM hN ι (expLiftRing (mExp (M := M)) n c k) := by
      intro k; dsimp only [bLiftV, expLiftRing]
      split_ifs with h
      · exact hc ⟨k.1, h⟩
      · rw [← resExp_mk, hc ⟨k.1 - n, by omega⟩, resExp_emb]
    -- Map `M →+* V` via `emb`
    let MtoV : M →+* V :=
      { toFun := fun a => ⟨embRingHom hM hN ι a, emb_mem_convexHull hM hN ι a⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a₁ a₂ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a₁ a₂ => Subtype.ext (map_add _ _ _) }
    have hmk_MtoV : mkV.comp MtoV = resEmb hM hN ι := rfl
    have hevalV : (MvPolynomial.eval₂Hom MtoV bLiftV (P i)).1 =
        aeval (expLiftRing (mExp (M := N)) n (fun j => (b j).1))
          (MvPolynomial.map (embRingHom hM hN ι) (P i)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      induction P i using MvPolynomial.induction_on with
      | C a => simp [MtoV]
      | add p q ihp ihq =>
          rw [map_add, MvPolynomial.eval₂_add]; exact congr_arg₂ (· + ·) ihp ihq
      | mul_X p k ihp =>
          rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
          exact congr_arg₂ (· * ·) ihp (by rw [MvPolynomial.eval₂Hom_X', hbLift_val])
    have hV0 : MvPolynomial.eval₂Hom MtoV bLiftV (P i) = 0 :=
      Subtype.ext (hevalV.trans (hb0 i))
    have hmk0 : mkV (MvPolynomial.eval₂Hom MtoV bLiftV (P i)) = 0 := by
      rw [hV0, map_zero]
    rw [← hmk0]
    rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    congr 1
    funext k; exact (hbLift_res k).symm
  exact (RingHom.injective (resEmb hM hN ι)) (hres0.trans (map_zero _).symm)

/-- **Maximal Valuation-Rank Impossibility**:
If `b* : Fin n → N` (`n ≥ 1`) is a Khovanskii point over `M`, then its coordinates `b*_0, …, b*_{n-1}`
cannot all be `ℚ`-linearly independent modulo `V = convexHullSubring hM hN ι`. -/
theorem khovanskii_not_all_unbounded (hM : ModelsMW M) (hN : ModelsMW N)
    (ι : M ↪[ringUnaryLang] N) {n : ℕ} (hn : 0 < n)
    (bstar : Fin n → N)
    (Q : letI := mwField hM; Fin n → MvPolynomial (Fin (n + n)) M) :
    letI := mwField hM; letI := mwField hN
    (∀ i : Fin n, aeval (expLiftRing (mExp (M := N)) n bstar)
      (MvPolynomial.map (embRingHom hM hN ι) (Q i)) = 0) →
    (expSysJacRing (mExp (M := N)) n
      (fun i => MvPolynomial.map (embRingHom hM hN ι) (Q i)) bstar).det ≠ 0 →
    ¬ (∀ q : Fin n → ℚ, (∑ i : Fin n, (q i : N) * bstar i) ∈ convexHullSubring hM hN ι → q = 0) := by
  classical
  letI := mwField hM; letI := mwField hN
  intro hQ0 hJdet hlin
  obtain ⟨w, ⟨q, hw_eq⟩, hw_notV, hind⟩ := unbounded_val_indep hM hN ι hn bstar hlin
  -- `w` is a `ℚ`-linear combination of `bstar`, so `C(w, e^{bstar}) ⊆ C(bstar, e^{bstar})`!
  -- By Steinitz exchange / `khovanskii_trdeg_le`, `trdeg_C(bstar, e^{bstar}) ≤ n`,
  -- whereas `w, e^{bstar_0}, ..., e^{bstar_{n-1}}` are `n + 1` `C`-algebraically independent elements!
  let C : Subfield N := (embRingHom hM hN ι).fieldRange
  -- Extend `{w, e^{bstar}}` or apply `khovanskii_trdeg_le` via an algebraic basis of `Fin n ⊕ Fin n`!
  -- Actually: `w = ∑ (q i) * bstar i`, so some `bstar j` (with `q j ≠ 0`) can replace `w`?
  -- Wait: if we replace `w` by `bstar j` in `{w, e^{bstar}}`? Better: `bstar_0, ..., bstar_{n-1}`
  -- span `w` over `C`, so if EVERY `bstar j` were algebraic over `C(e^{bstar})`, then `w` would be
  -- algebraic over `C(e^{bstar})`, contradicting `hind`!
  -- Therefore SOME `bstar j₀` is transcendental over `C(e^{bstar})`!
  -- Combined with `e^{bstar}` being `C`-algebraically independent (of card `n`),
  -- `{bstar j₀, e^{bstar_0}, ..., e^{bstar_{n-1}}}` is `C`-algebraically independent of card `n + 1`!
  have hex_j : ∃ j₀ : Fin n,
      AlgebraicIndependent C (Fin.cons (bstar j₀) (fun i : Fin n => mExp (bstar i))) := by
    by_contra hno
    push Not at hno
    -- Since `e^{bstar}` is `C`-algebraically independent (tail of `hind`),
    -- `¬ AlgebraicIndependent C (Fin.cons (bstar j) (e^{bstar}))` means `bstar j` is algebraic over `E := C(e^{bstar})`!
    let E : Subfield N := Subfield.closure ((C : Set N) ∪ Set.range (fun i : Fin n => mExp (bstar i)))
    have hCE : C ≤ E := fun a ha => Subfield.subset_closure (Or.inl ha)
    have he_ind : AlgebraicIndependent C (fun i : Fin n => mExp (bstar i)) :=
      hind.comp Fin.succ (Fin.succ_injective n)
    have hbj_alg : ∀ j : Fin n, IsAlgebraic E (bstar j) := by
      intro j
      have hdep := hno j
      rw [algebraicIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨P, hP0, hPne⟩ := hdep
      -- View `P : MvPolynomial (Fin (n + 1)) C` as a univariate polynomial in `X 0` over `E`!
      let eqv := MvPolynomial.finSuccEquiv C n
      let qP : Polynomial (MvPolynomial (Fin n) C) := eqv P
      have hqP_ne : qP ≠ 0 := fun h0 => hPne (eqv.injective (h0.trans (map_zero eqv).symm))
      let evE : MvPolynomial (Fin n) C →+* E :=
        MvPolynomial.eval₂Hom (Subfield.inclusion hCE)
          (fun i => ⟨mExp (bstar i), Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩)
      have hevE_inj : Function.Injective evE := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        have hcoe : ∀ g : MvPolynomial (Fin n) C,
            (evE g).1 = MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) g := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C a =>
              dsimp only [evE]; rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]; rfl
          | add p₁ p₂ ih₁ ih₂ =>
              rw [map_add, map_add, Subring.coe_add, ih₁, ih₂]
          | mul_X p₁ i ih₁ =>
              rw [map_mul, map_mul, Subring.coe_mul, ih₁, MvPolynomial.aeval_X]
              dsimp only [evE]; rw [MvPolynomial.eval₂Hom_X']
        have hval : MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) f = 0 := by
          rw [← hcoe f, hf, ZeroMemClass.coe_zero]
        exact algebraicIndependent_iff.mp he_ind f hval
      let R : Polynomial E := qP.map evE
      have hR_ne : R ≠ 0 := fun h0 => hqP_ne (Polynomial.map_injective evE hevE_inj (h0.trans (Polynomial.map_zero evE).symm))
      refine ⟨R, hR_ne, ?_⟩
      -- `aeval (bstar j) R = aeval (Fin.cons (bstar j) (e^{bstar})) P = 0`!
      have hX0 : (MvPolynomial.finSuccEquiv C n).symm Polynomial.X = MvPolynomial.X 0 := by
        apply (MvPolynomial.finSuccEquiv C n).injective
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
      have hCX : ∀ i : Fin n, (MvPolynomial.finSuccEquiv C n).symm (Polynomial.C (MvPolynomial.X i)) =
          MvPolynomial.X i.succ := fun i => by
        apply (MvPolynomial.finSuccEquiv C n).injective
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
      have hCC : ∀ c : C, (MvPolynomial.finSuccEquiv C n).symm (Polynomial.C (MvPolynomial.C c)) =
          MvPolynomial.C c := fun c => (MvPolynomial.finSuccEquiv C n).symm.commutes c
      have hf_eq : ∀ f : MvPolynomial (Fin n) C,
          (evE f).1 = MvPolynomial.aeval (Fin.cons (bstar j) (fun i : Fin n => mExp (bstar i)))
            ((MvPolynomial.finSuccEquiv C n).symm (Polynomial.C f)) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c =>
            rw [hCC, MvPolynomial.aeval_C]
            dsimp only [evE]; rw [MvPolynomial.eval₂Hom_C]; rfl
        | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add, map_add, map_add, map_add]; exact congr_arg₂ (· + ·) ih₁ ih₂
        | mul_X p₁ i ih₁ =>
            rw [map_mul, map_mul, map_mul, map_mul, hCX, MvPolynomial.aeval_X, Fin.cons_succ]
            exact congr_arg₂ (· * ·) ih₁ (by dsimp only [evE]; rw [MvPolynomial.eval₂Hom_X'])
      have hevR : Polynomial.aeval (bstar j) R =
          MvPolynomial.aeval (Fin.cons (bstar j) (fun i : Fin n => mExp (bstar i))) P := by
        have h1 : P = eqv.symm qP := (eqv.symm_apply_apply P).symm
        rw [h1]
        dsimp only [R]
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        induction qP using Polynomial.induction_on with
        | C f =>
            simp only [Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply, eqv]
            exact hf_eq f
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial k f _ =>
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_C,
              Polynomial.eval₂_X_pow, map_mul, map_mul, map_pow, map_pow, hX0, MvPolynomial.aeval_X,
              Fin.cons_zero]
            simp only [RingHom.coe_comp, Function.comp_apply]
            exact congr_arg (· * bstar j ^ (k + 1)) (hf_eq f)
      rw [hevR]; exact hP0
    -- Since every `bstar j` is algebraic over `E`, `w = ∑ (q j : N) * bstar j` is algebraic over `E`!
    have hw_alg : IsAlgebraic E w := by
      rw [hw_eq, isAlgebraic_iff_isIntegral]
      refine Finset.sum_induction _ (fun x => IsIntegral E x)
        (fun _ _ ha hb => ha.add hb) isIntegral_zero fun i _ => ?_
      have hqi : IsIntegral E ((q i : N)) := by
        have hmem : (q i : N) ∈ E := hCE ⟨(q i : M), map_ratCast (embRingHom hM hN ι) (q i)⟩
        exact isIntegral_algebraMap (x := (⟨(q i : N), hmem⟩ : E))
      exact hqi.mul (isAlgebraic_iff_isIntegral.mp (hbj_alg i))
    -- Contradiction: `w` is transcendental over `E = C(e^{bstar})` by `hind`!
    obtain ⟨R, hR_ne, hR0⟩ := hw_alg
    -- Every element of `E` is a ratio of two polynomials in `e^{bstar}` over `C`.
    let E_frac : Subfield N :=
      { carrier := { x : N | ∃ p q : MvPolynomial (Fin n) C,
          MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) q ≠ 0 ∧
          x * MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) q =
            MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) p }
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro x y ⟨px, qx, hqx, hx⟩ ⟨py, qy, hqy, hy⟩
          refine ⟨px * qy + py * qx, qx * qy, by rw [map_mul]; exact mul_ne_zero hqx hqy, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul, add_mul]
          linear_combination (MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) qy) * hx +
            (MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) qx) * hy
        neg_mem' := by
          rintro x ⟨px, qx, hqx, hx⟩
          exact ⟨-px, qx, hqx, by rw [map_neg, neg_mul, hx]⟩
        mul_mem' := by
          rintro x y ⟨px, qx, hqx, hx⟩ ⟨py, qy, hqy, hy⟩
          refine ⟨px * py, qx * qy, by rw [map_mul]; exact mul_ne_zero hqx hqy, ?_⟩
          rw [map_mul, map_mul]
          linear_combination (y * MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) qy) * hx +
            (MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) px) * hy
        inv_mem' := by
          rintro x ⟨px, qx, hqx, hx⟩
          by_cases hx0 : x = 0
          · subst hx0; rw [inv_zero]; exact ⟨0, 1, by simp, by simp⟩
          · have hpx_ne : MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) px ≠ 0 := by
              rw [← hx]; exact mul_ne_zero hx0 hqx
            refine ⟨qx, px, hpx_ne, ?_⟩
            rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul] }
    have hE_le : E ≤ E_frac := by
      rw [Subfield.closure_le]
      rintro x (hxC | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C ⟨x, hxC⟩, 1, by simp, by rw [map_one, mul_one, MvPolynomial.aeval_C]; rfl⟩
      · exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
    have hE_frac : ∀ a : E, ∃ p q : MvPolynomial (Fin n) C,
        MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) q ≠ 0 ∧
        a.1 * MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) q =
          MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) p := fun a => hE_le a.2
    choose numR denR hden_ne hfrac_eq using fun k : ℕ => hE_frac (R.coeff k)
    let D : MvPolynomial (Fin n) C := ∏ k ∈ R.support, denR k
    have hD_ne : MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) D ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun k _ => hden_ne k
    let cPoly : ℕ → MvPolynomial (Fin n) C := fun k =>
      if k ∈ R.support then numR k * ∏ j ∈ R.support.erase k, denR j else 0
    have hcPoly_ev : ∀ k ∈ R.support,
        MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) (cPoly k) =
        (R.coeff k).1 * MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) D := by
      intro k hk
      simp only [cPoly, hk, ↓reduceIte, map_mul, map_prod, D]
      rw [← Finset.mul_prod_erase R.support (fun j => MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) (denR j)) hk,
        ← mul_assoc, hfrac_eq k]
    let Qpoly : Polynomial (MvPolynomial (Fin n) C) :=
      ∑ k ∈ R.support, Polynomial.monomial k (cPoly k)
    have hQpoly_ne : Qpoly ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr hR_ne
      intro h0
      have hc0 : Qpoly.coeff k₀ = 0 := by rw [h0, Polynomial.coeff_zero]
      have hqk : Qpoly.coeff k₀ = cPoly k₀ := by
        dsimp only [Qpoly]
        rw [← Polynomial.lcoeff_apply (R := MvPolynomial (Fin n) C), map_sum]
        rw [Finset.sum_eq_single k₀]
        · exact Polynomial.coeff_monomial_same k₀ (cPoly k₀)
        · intro k _ hkne; exact Polynomial.coeff_monomial_of_ne (cPoly k) (Ne.symm hkne)
        · intro hnot; exact absurd hk₀ hnot
      rw [hqk] at hc0
      have hev0 : MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) (cPoly k₀) = 0 := by
        rw [hc0, map_zero]
      rw [hcPoly_ev k₀ hk₀] at hev0
      have hRk₀_ne : (R.coeff k₀).1 ≠ 0 := fun h =>
        (Polynomial.mem_support_iff.mp hk₀) (Subtype.ext h)
      exact mul_ne_zero hRk₀_ne hD_ne hev0
    let P_w : MvPolynomial (Fin (n + 1)) C := (MvPolynomial.finSuccEquiv C n).symm Qpoly
    have hPw_ne : P_w ≠ 0 := fun h0 => hQpoly_ne ((MvPolynomial.finSuccEquiv C n).symm.injective
      (h0.trans (map_zero _).symm))
    have hPw_ev : MvPolynomial.aeval (Fin.cons w (fun i : Fin n => mExp (bstar i))) P_w = 0 := by
      dsimp only [P_w, Qpoly]
      rw [map_sum, map_sum]
      have hterm : ∀ k ∈ R.support,
          MvPolynomial.aeval (Fin.cons w (fun i : Fin n => mExp (bstar i)))
            ((MvPolynomial.finSuccEquiv C n).symm (Polynomial.monomial k (cPoly k))) =
          ((R.coeff k).1 * w ^ k) * MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) D := by
        intro k hk
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hX0 : (MvPolynomial.finSuccEquiv C n).symm Polynomial.X = MvPolynomial.X 0 := by
          apply (MvPolynomial.finSuccEquiv C n).injective
          rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
        have hCX : ∀ i : Fin n, (MvPolynomial.finSuccEquiv C n).symm (Polynomial.C (MvPolynomial.X i)) =
            MvPolynomial.X i.succ := fun i => by
          apply (MvPolynomial.finSuccEquiv C n).injective
          rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
        have hCC : ∀ c : C, (MvPolynomial.finSuccEquiv C n).symm (Polynomial.C (MvPolynomial.C c)) =
            MvPolynomial.C c := fun c => by
          exact (MvPolynomial.finSuccEquiv C n).symm.commutes c
        have hX : MvPolynomial.aeval (Fin.cons w (fun i : Fin n => mExp (bstar i)))
            ((MvPolynomial.finSuccEquiv C n).symm Polynomial.X) = w := by
          rw [hX0, MvPolynomial.aeval_X, Fin.cons_zero]
        have hC : ∀ f : MvPolynomial (Fin n) C,
            MvPolynomial.aeval (Fin.cons w (fun i : Fin n => mExp (bstar i)))
              ((MvPolynomial.finSuccEquiv C n).symm (Polynomial.C f)) =
            MvPolynomial.aeval (fun i : Fin n => mExp (bstar i)) f := by
          intro f
          induction f using MvPolynomial.induction_on with
          | C c => rw [hCC, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | mul_X f₁ i ih₁ =>
              rw [map_mul, map_mul, map_mul, map_mul, ih₁, hCX, MvPolynomial.aeval_X,
                Fin.cons_succ, MvPolynomial.aeval_X]
        rw [hX, hC, hcPoly_ev k hk]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hR0' : ∑ k ∈ R.support, (R.coeff k).1 * w ^ k = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] at hR0
        exact hR0
      rw [hR0', zero_mul]
    exact hPw_ne (algebraicIndependent_iff.mp hind P_w hPw_ev)
  obtain ⟨j₀, hj₀⟩ := hex_j
  -- Apply `khovanskii_trdeg_le` to `s = {Sum.inl j₀} ∪ {Sum.inr i | i : Fin n}` (card = `n + 1`)!
  let s : Finset (Fin n ⊕ Fin n) :=
    insert (Sum.inl j₀) (Finset.univ.image Sum.inr)
  have hs_card : s.card = n + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin]
  have hs_ind : AlgebraicIndependent C
      (fun p : s => Sum.elim bstar (mExp (M := N) ∘ bstar) p.1) := by
    let e : s ↪ Fin (n + 1) :=
      ⟨fun p => match p.1 with
        | Sum.inl _ => 0
        | Sum.inr i => i.succ,
       fun p₁ p₂ h => by
         ext
         rcases p₁ with ⟨x₁, hx₁⟩; rcases p₂ with ⟨x₂, hx₂⟩
         cases x₁ with
         | inl a₁ =>
             cases x₂ with
             | inl a₂ =>
                 have h1 : a₁ = j₀ := by simpa [s] using hx₁
                 have h2 : a₂ = j₀ := by simpa [s] using hx₂
                 change Sum.inl a₁ = Sum.inl a₂
                 rw [h1, h2]
             | inr i₂ => exact absurd h (Fin.succ_ne_zero i₂).symm
         | inr i₁ =>
             cases x₂ with
             | inl a₂ => exact absurd h (Fin.succ_ne_zero i₁)
             | inr i₂ => exact congr_arg Sum.inr (Fin.succ_injective n h)⟩
    have hcomp : (fun p : s => Sum.elim bstar (mExp (M := N) ∘ bstar) p.1) =
        Fin.cons (bstar j₀) (fun i : Fin n => mExp (bstar i)) ∘ e := by
      funext ⟨x, hx⟩
      cases x with
      | inl a =>
          have h1 : a = j₀ := by simpa [s] using hx
          subst h1; rfl
      | inr i => rfl
    rw [hcomp]
    exact hj₀.comp e e.injective
  have hle := khovanskii_trdeg_le hM hN ι bstar Q hQ0 hJdet s hs_ind
  omega

end AbhyankarAndResLift

end FODecide.RealExp
