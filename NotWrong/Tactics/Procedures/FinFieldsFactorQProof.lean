/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsAlgProof
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Correctness of Lagrange Interpolation and Kronecker Factorization (`factorPolyQ`)

Proves `lagrangeInterp_spec`, `extractRatRootsFuel_spec`, `kroneckerFindFactor_spec`, and
`factorPolyQ_spec` (every factor returned by `factorPolyQ p` is monic and irreducible in `ℚ[X]`,
and their product is the monic squarefree part of `polyToQ p`).
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 0: Small Bridge Helpers -/

lemma polyValid_one : PolyValid (polyOne ratField) := by
  intro c hc; simp only [polyOne, List.mem_singleton] at hc; subst hc; exact RatQ.valid_one

lemma polyToQ_one : polyToQ (polyOne ratField) = 1 := by
  simp [polyOne, polyToQ, ratField, RatQ.toRat_one]

lemma polyValid_X : PolyValid (polyX ratField) := by
  intro c hc
  simp only [polyX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact RatQ.valid_zero
  · exact RatQ.valid_one

lemma polyToQ_X : polyToQ (polyX ratField) = Polynomial.X := by
  simp [polyX, polyToQ, ratField, RatQ.toRat_zero, RatQ.toRat_one]

lemma polyToQ_monic_zero {p : Poly RatQ} (hp : PolyValid p) (h0 : polyToQ p = 0) :
    polyToQ (polyMonic ratField p) = 0 := by
  have htr : polyTrim ratField p = [] := (polyToQ_eq_zero_iff hp).mp h0
  unfold polyMonic; simp [htr, polyToQ]

lemma polyIsZero_iff {p : Poly RatQ} (hp : PolyValid p) :
    polyIsZero ratField p = true ↔ polyToQ p = 0 := by
  unfold polyIsZero
  rw [List.isEmpty_iff, ← polyToQ_eq_zero_iff hp]

lemma polyTrim_mem_imp {p : Poly RatQ} {P : RatQ → Prop} (hP : ∀ c ∈ p, P c) :
    ∀ c ∈ polyTrim ratField p, P c := by
  induction p with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
      intro c hc
      simp only [polyTrim] at hc
      split_ifs at hc with h
      · cases hc
      · rcases List.mem_cons.mp hc with hca | hrest
        · rw [hca]; exact hP a (List.mem_cons_self ..)
        · exact ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) c hrest

lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {k : Nat} (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma list_getD_eq_default {α : Type*} (l : List α) (d : α) {k : Nat} (hk : l.length ≤ k) :
    l.getD k d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

lemma polyDiv_exact {a b : Poly RatQ} (ha : PolyValid a) (hb : PolyValid b)
    (hb_nz : polyToQ b ≠ 0) (hdvd : polyToQ b ∣ polyToQ a) :
    PolyValid (polyDiv ratField a b) ∧
    polyToQ a = polyToQ b * polyToQ (polyDiv ratField a b) := by
  have ⟨hq_v, _, hdiv, hr_deg⟩ := polyDivMod_spec ha hb hb_nz
  change PolyValid (polyDiv ratField a b) at hq_v
  refine ⟨hq_v, ?_⟩
  obtain ⟨w, hw⟩ := hdvd
  have hr0 : polyToQ (polyDivMod ratField a b).2 = 0 := by
    rcases hr_deg with h0 | hlt
    · exact h0
    · by_cases h0 : polyToQ (polyDivMod ratField a b).2 = 0
      · exact h0
      · exfalso
        have hdvd_r : polyToQ b ∣ polyToQ (polyDivMod ratField a b).2 := by
          refine ⟨w - polyToQ (polyDivMod ratField a b).1, ?_⟩
          linear_combination hdiv + hw
        have hle := Polynomial.natDegree_le_of_dvd hdvd_r h0
        omega
  rw [hr0, add_zero] at hdiv
  change polyToQ (polyDiv ratField a b) * polyToQ b = polyToQ a at hdiv
  rw [← hdiv, mul_comm]

/-- Direct Rational Root Theorem for `P : ℤ[X]` and `r : ℚ`. -/
lemma int_rat_root_dvd {P : Polynomial ℤ} {r : ℚ}
    (hr : (P.map (Int.castRingHom ℚ)).eval r = 0) :
    r.num ∣ P.coeff 0 ∧ (r.den : ℤ) ∣ P.leadingCoeff := by
  set n := P.natDegree
  have hsum : ∑ i ∈ Finset.range (n + 1),
      P.coeff i * r.num ^ i * (r.den : ℤ) ^ (n - i) = 0 := by
    have hq : ((∑ i ∈ Finset.range (n + 1),
        P.coeff i * r.num ^ i * (r.den : ℤ) ^ (n - i) : ℤ) : ℚ) = 0 := by
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hev : (P.map (Int.castRingHom ℚ)).eval r =
          ∑ i ∈ Finset.range (n + 1), (P.coeff i : ℚ) * r ^ i := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
          (Nat.lt_succ_self n))]
        apply Finset.sum_congr rfl
        intro i _
        simp [Polynomial.coeff_map]
      have hmul : (r.den : ℚ) ^ n * (P.map (Int.castRingHom ℚ)).eval r = 0 := by
        rw [hr, mul_zero]
      rw [hev, Finset.mul_sum] at hmul
      rw [← hmul]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (r.den : ℚ) ^ n = (r.den : ℚ) ^ (n - i) * (r.den : ℚ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hile]
      have hr_pow : r ^ i = (r.num : ℚ) ^ i / (r.den : ℚ) ^ i := by
        rw [← div_pow, Rat.num_div_den]
      rw [hr_pow, hpow]
      field_simp [hden_ne]
    exact Int.cast_injective hq
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    have := r.reduced
    exact (Int.isCoprime_iff_gcd_eq_one.mpr this)
  constructor
  · -- `r.num ∣ P.coeff 0`:
    have hsplit := Finset.sum_range_succ'
      (fun i => P.coeff i * r.num ^ i * (r.den : ℤ) ^ (n - i)) n
    rw [hsplit] at hsum
    simp only [pow_zero, mul_one, Nat.sub_zero] at hsum
    have hdvd_rest : r.num ∣ ∑ k ∈ Finset.range n,
        P.coeff (k + 1) * r.num ^ (k + 1) * (r.den : ℤ) ^ (n - (k + 1)) := by
      apply Finset.dvd_sum
      intro k _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero k)) _) _
    have hdvd0 : r.num ∣ P.coeff 0 * (r.den : ℤ) ^ n := by
      have : P.coeff 0 * (r.den : ℤ) ^ n =
          -(∑ k ∈ Finset.range n,
            P.coeff (k + 1) * r.num ^ (k + 1) * (r.den : ℤ) ^ (n - (k + 1))) := by
        linarith
      rw [this]; exact dvd_neg.mpr hdvd_rest
    exact (hcop.pow_right (n := n)).dvd_of_dvd_mul_right hdvd0
  · -- `(r.den : ℤ) ∣ P.leadingCoeff`:
    rw [Polynomial.leadingCoeff]
    change (r.den : ℤ) ∣ P.coeff n
    have hsplit := Finset.sum_range_succ
      (fun i => P.coeff i * r.num ^ i * (r.den : ℤ) ^ (n - i)) n
    rw [hsplit] at hsum
    simp only [Nat.sub_self, pow_zero, mul_one] at hsum
    have hdvd_rest : (r.den : ℤ) ∣ ∑ i ∈ Finset.range n,
        P.coeff i * r.num ^ i * (r.den : ℤ) ^ (n - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hilt : i < n := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hdvdn : (r.den : ℤ) ∣ P.coeff n * r.num ^ n := by
      have : P.coeff n * r.num ^ n =
          -(∑ i ∈ Finset.range n, P.coeff i * r.num ^ i * (r.den : ℤ) ^ (n - i)) := by
        linarith
      rw [this]; exact dvd_neg.mpr hdvd_rest
    exact (hcop.symm.pow_right (n := n)).dvd_of_dvd_mul_right hdvdn

/-! ## Section 1: Lagrange Interpolation over `ℚ` -/

lemma lagrangeBasis_spec (pts : List (RatQ × RatQ))
    (hpts : ∀ p ∈ pts, p.1.Valid ∧ p.2.Valid)
    (hdist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → (pts[i]).1.toRat ≠ (pts[j]).1.toRat)
    (i : Nat) (hi : i < pts.length) :
    let xi := (pts[i]).1
    let basis := (List.range pts.length).foldl (fun prod j =>
      if j == i then prod
      else match pts.drop j with
        | (xj, _) :: _ =>
            let denom := RatQ.inv (RatQ.sub xi xj)
            polyMul ratField prod [RatQ.mul xj.neg denom, denom]
        | [] => prod) (polyOne ratField)
    PolyValid basis ∧
    (polyToQ basis).natDegree < pts.length ∧
    (∀ k (hk : k < pts.length),
      (polyToQ basis).eval (pts[k]).1.toRat = if k = i then 1 else 0) := by
  intro xi basis
  have hxi_v : xi.Valid := (hpts _ (List.getElem_mem hi)).1
  suffices hgen : ∀ (l : List Nat), (∀ j ∈ l, j < pts.length) →
      let b := l.foldl (fun prod j =>
        if j == i then prod
        else match pts.drop j with
          | (xj, _) :: _ =>
              let denom := RatQ.inv (RatQ.sub xi xj)
              polyMul ratField prod [RatQ.mul xj.neg denom, denom]
          | [] => prod) (polyOne ratField)
      PolyValid b ∧
      (polyToQ b).natDegree ≤ (l.filter (· ≠ i)).length ∧
      (∀ k (hk : k < pts.length),
        (polyToQ b).eval (pts[k]).1.toRat =
          if k = i then 1 else if k ∈ l then 0 else
            (l.filter (· ≠ i)).foldl (fun acc j =>
              if hj : j < pts.length then
                acc * (((pts[k]).1.toRat - (pts[j]).1.toRat) *
                  ((xi.toRat - (pts[j]).1.toRat)⁻¹))
              else acc) 1) by
    have h := hgen (List.range pts.length) (fun j hj => List.mem_range.mp hj)
    refine ⟨h.1, ?_, ?_⟩
    · have hlt : ((List.range pts.length).filter (· ≠ i)).length < pts.length := by
        have hlen := List.length_filter_lt_length_iff_exists (p := (· ≠ i))
          (l := List.range pts.length)
        rw [List.length_range] at hlen
        exact hlen.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
      exact lt_of_le_of_lt h.2.1 hlt
    · intro k hk
      change (polyToQ _).eval (pts[k]).1.toRat = _
      rw [h.2.2 k hk]
      by_cases hki : k = i
      · simp [hki]
      · simp [hki, List.mem_range.mpr hk]
  intro l hl
  suffices hacc : ∀ (l : List Nat) (init : Poly RatQ),
      (∀ j ∈ l, j < pts.length) → PolyValid init →
      let b := l.foldl (fun prod j =>
        if j == i then prod
        else match pts.drop j with
          | (xj, _) :: _ =>
              let denom := RatQ.inv (RatQ.sub xi xj)
              polyMul ratField prod [RatQ.mul xj.neg denom, denom]
          | [] => prod) init
      PolyValid b ∧
      (polyToQ b).natDegree ≤ (polyToQ init).natDegree + (l.filter (· ≠ i)).length ∧
      (∀ x : ℚ, (polyToQ b).eval x =
        (polyToQ init).eval x *
          (l.filter (· ≠ i)).foldl (fun acc j =>
            if hj : j < pts.length then
              acc * ((x - (pts[j]).1.toRat) * (xi.toRat - (pts[j]).1.toRat)⁻¹)
            else acc) 1) by
    have h := hacc l (polyOne ratField) hl polyValid_one
    refine ⟨h.1, ?_, ?_⟩
    · have h1 := h.2.1
      rw [polyToQ_one, Polynomial.natDegree_one, zero_add] at h1
      exact h1
    · intro k hk
      have hev := h.2.2 (pts[k]).1.toRat
      rw [polyToQ_one, Polynomial.eval_one, one_mul] at hev
      rw [hev]
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl]
        have hprod1 : ∀ (m : List Nat) (acc : ℚ),
            (∀ j ∈ m, j < pts.length ∧ j ≠ k) →
            m.foldl (fun acc j =>
              if hj : j < pts.length then
                acc * (((pts[k]).1.toRat - (pts[j]).1.toRat) *
                  ((xi.toRat - (pts[j]).1.toRat)⁻¹))
              else acc) acc = acc := by
          intro m acc hm
          induction m generalizing acc with
          | nil => rfl
          | cons j rest ih =>
              simp only [List.foldl_cons]
              have ⟨hj_lt, hj_ne⟩ := hm j (by simp)
              rw [dif_pos hj_lt]
              have hne : xi.toRat - (pts[j]).1.toRat ≠ 0 :=
                sub_ne_zero.mpr (hdist k j hi hj_lt (Ne.symm hj_ne))
              have h1 : ((pts[k]).1.toRat - (pts[j]).1.toRat) *
                  (xi.toRat - (pts[j]).1.toRat)⁻¹ = 1 := mul_inv_cancel₀ hne
              rw [h1, mul_one]
              exact ih acc (fun j' hj' => hm j' (by simp [hj']))
        exact hprod1 _ 1 (fun j hj => by
          have ⟨hjl, hjne⟩ := List.mem_filter.mp hj
          exact ⟨hl j hjl, of_decide_eq_true hjne⟩)
      · rw [if_neg hki]
        by_cases hkm : k ∈ l
        · rw [if_pos hkm]
          have hk_filt : k ∈ l.filter (· ≠ i) :=
            List.mem_filter.mpr ⟨hkm, decide_eq_true hki⟩
          have hfold_zero : ∀ (m : List Nat) (acc : ℚ), k ∈ m →
              m.foldl (fun acc j =>
                if hj : j < pts.length then
                  acc * (((pts[k]).1.toRat - (pts[j]).1.toRat) *
                    ((xi.toRat - (pts[j]).1.toRat)⁻¹))
                else acc) acc = 0 := by
            intro m acc hmem
            induction m generalizing acc with
            | nil => simp at hmem
            | cons j rest ih =>
                simp only [List.foldl_cons]
                rcases List.mem_cons.mp hmem with rfl | hrest
                · rw [dif_pos hk, sub_self, zero_mul, mul_zero]
                  clear ih
                  induction rest with
                  | nil => rfl
                  | cons j' r' ihr =>
                      simp only [List.foldl_cons]
                      split_ifs <;> simp [ihr]
                · exact ih _ hrest
          exact hfold_zero _ 1 hk_filt
        · rw [if_neg hkm]
  intro l
  induction l with
  | nil =>
      intro init _ hinit
      simp [hinit]
  | cons j rest ih =>
      intro init hl hinit
      have hj_lt : j < pts.length := hl j (by simp)
      have hrest : ∀ j' ∈ rest, j' < pts.length := fun j' hj' => hl j' (by simp [hj'])
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hji : j = i
      · subst hji
        simp only [beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true]
        exact ih init hrest hinit
      · have hji_beq : (j == i) = false := beq_false_of_ne hji
        have hji_dec : decide (j ≠ i) = true := decide_eq_true hji
        simp only [hji_beq, Bool.false_eq_true, ↓reduceIte, hji_dec]
        have hdrop : pts.drop j = pts[j] :: pts.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
        rw [hdrop]
        set xj := (pts[j]).1
        have hxj_v : xj.Valid := (hpts _ (List.getElem_mem hj_lt)).1
        set denom := RatQ.inv (RatQ.sub xi xj)
        have hdenom_v : denom.Valid := RatQ.valid_inv _
        have hfac_v : PolyValid [RatQ.mul xj.neg denom, denom] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact RatQ.valid_mul _ _
          · exact hdenom_v
        have hstep_v : PolyValid (polyMul ratField init [RatQ.mul xj.neg denom, denom]) :=
          polyValid_mul hinit hfac_v
        have hih := ih _ hrest hstep_v
        refine ⟨hih.1, ?_, ?_⟩
        · have hdeg_fac : (polyToQ [RatQ.mul xj.neg denom, denom]).natDegree ≤ 1 := by
            have : polyToQ [RatQ.mul xj.neg denom, denom] =
                Polynomial.C (RatQ.mul xj.neg denom).toRat +
                Polynomial.C denom.toRat * Polynomial.X := by
              simp [polyToQ]
            rw [this]
            calc (Polynomial.C (RatQ.mul xj.neg denom).toRat +
                    Polynomial.C denom.toRat * Polynomial.X).natDegree
                ≤ max (Polynomial.C (RatQ.mul xj.neg denom).toRat).natDegree
                    (Polynomial.C denom.toRat * Polynomial.X).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ max 0 (0 + 1) := by
                  apply max_le_max (by simp)
                  calc (Polynomial.C denom.toRat * Polynomial.X).natDegree
                      ≤ (Polynomial.C denom.toRat).natDegree + Polynomial.X.natDegree :=
                        Polynomial.natDegree_mul_le
                    _ = 0 + 1 := by simp
              _ = 1 := by simp
          have hdeg_mul : (polyToQ (polyMul ratField init [RatQ.mul xj.neg denom, denom])).natDegree ≤
              (polyToQ init).natDegree + 1 := by
            rw [polyToQ_mul hinit hfac_v]
            exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hdeg_fac _)
          have h1 := hih.2.1
          simp only [List.length_cons]
          exact le_trans h1 (by omega)
        · intro x
          rw [hih.2.2 x, polyToQ_mul hinit hfac_v, Polynomial.eval_mul]
          simp only [List.foldl_cons, dif_pos hj_lt, one_mul]
          have hfac_eval : (polyToQ [RatQ.mul xj.neg denom, denom]).eval x =
              (x - xj.toRat) * (xi.toRat - xj.toRat)⁻¹ := by
            simp only [polyToQ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_X, Polynomial.eval_zero, mul_zero, add_zero]
            rw [RatQ.toRat_mul (RatQ.valid_neg hxj_v) hdenom_v, RatQ.toRat_neg]
            have hdenom_val : denom.toRat = (xi.toRat - xj.toRat)⁻¹ := by
              dsimp [denom]
              rw [RatQ.toRat_inv (RatQ.valid_sub _ _), RatQ.toRat_sub hxi_v hxj_v]
            rw [hdenom_val]; ring
          rw [hfac_eval]
          have hfold_mul : ∀ (m : List Nat) (a b : ℚ),
              m.foldl (fun acc j' =>
                if hj' : j' < pts.length then
                  acc * ((x - (pts[j']).1.toRat) * (xi.toRat - (pts[j']).1.toRat)⁻¹)
                else acc) (a * b) =
              a * m.foldl (fun acc j' =>
                if hj' : j' < pts.length then
                  acc * ((x - (pts[j']).1.toRat) * (xi.toRat - (pts[j']).1.toRat)⁻¹)
                else acc) b := by
            intro m a b
            induction m generalizing b with
            | nil => rfl
            | cons j' r' ihr =>
                simp only [List.foldl_cons]
                split_ifs
                · rw [mul_assoc, ihr]
                · exact ihr b
          have hmul_eq := hfold_mul (rest.filter (· ≠ i))
            ((x - xj.toRat) * (xi.toRat - xj.toRat)⁻¹) 1
          rw [mul_one] at hmul_eq
          change (polyToQ init).eval x * ((x - xj.toRat) * (xi.toRat - xj.toRat)⁻¹) * _ = _
          rw [mul_assoc, ← hmul_eq]

/-- Specification of `lagrangeInterp`: produces a valid polynomial of degree `< pts.length`
interpolating `(x_i, y_i)` whenever the `x_i` are pairwise distinct. -/
theorem lagrangeInterp_spec (pts : List (RatQ × RatQ))
    (hpts : ∀ p ∈ pts, p.1.Valid ∧ p.2.Valid)
    (hdist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → (pts[i]).1.toRat ≠ (pts[j]).1.toRat)
    (hne : 0 < pts.length) :
    PolyValid (lagrangeInterp pts) ∧
    (polyToQ (lagrangeInterp pts)).natDegree < pts.length ∧
    (∀ k (hk : k < pts.length),
      (polyToQ (lagrangeInterp pts)).eval (pts[k]).1.toRat = (pts[k]).2.toRat) := by
  unfold lagrangeInterp
  dsimp only
  suffices hgen : ∀ (l : List Nat) (init : Poly RatQ),
      (∀ i ∈ l, i < pts.length) → l.Nodup → PolyValid init →
      (polyToQ init).natDegree < pts.length →
      let res := l.foldl (fun acc i =>
        match pts.drop i with
        | (xi, yi) :: _ =>
            let basis := (List.range pts.length).foldl (fun prod j =>
              if j == i then prod
              else match pts.drop j with
                | (xj, _) :: _ =>
                    let denom := RatQ.inv (RatQ.sub xi xj)
                    polyMul ratField prod [RatQ.mul xj.neg denom, denom]
                | [] => prod) (polyOne ratField)
            polyAdd ratField acc (polyScale ratField yi basis)
        | [] => acc) init
      PolyValid res ∧
      (polyToQ res).natDegree < pts.length ∧
      (∀ k (hk : k < pts.length),
        (polyToQ res).eval (pts[k]).1.toRat =
          (polyToQ init).eval (pts[k]).1.toRat +
            if k ∈ l then (pts[k]).2.toRat else 0) by
    have h := hgen (List.range pts.length) [] (fun i hi => List.mem_range.mp hi)
      List.nodup_range (by simp [PolyValid]) (by simp [polyToQ, hne])
    refine ⟨h.1, h.2.1, fun k hk => ?_⟩
    have hev := h.2.2 k hk
    rw [polyToQ_nil, Polynomial.eval_zero, zero_add, if_pos (List.mem_range.mpr hk)] at hev
    exact hev
  intro l
  induction l with
  | nil =>
      intro init _ _ hinit hdeg
      simp [hinit, hdeg]
  | cons i rest ih =>
      intro init hl hnodup hinit hdeg
      have hi : i < pts.length := hl i (by simp)
      have hrest : ∀ j ∈ rest, j < pts.length := fun j hj => hl j (by simp [hj])
      have ⟨hi_not_mem, hnodup_rest⟩ := List.nodup_cons.mp hnodup
      simp only [List.foldl_cons]
      rw [List.drop_eq_getElem_cons hi]
      have ⟨hb_v, hb_deg, hb_ev⟩ := lagrangeBasis_spec pts hpts hdist i hi
      set basis := (List.range pts.length).foldl (fun prod j =>
        if j == i then prod
        else match pts.drop j with
          | (xj, _) :: _ =>
              let denom := RatQ.inv (RatQ.sub (pts[i]).1 xj)
              polyMul ratField prod [RatQ.mul xj.neg denom, denom]
          | [] => prod) (polyOne ratField)
      have hyi_v : (pts[i]).2.Valid := (hpts _ (List.getElem_mem hi)).2
      have hsc_v : PolyValid (polyScale ratField (pts[i]).2 basis) := polyValid_scale hb_v
      have hnext_v : PolyValid (polyAdd ratField init (polyScale ratField (pts[i]).2 basis)) :=
        polyValid_add hinit hsc_v
      have hnext_deg : (polyToQ (polyAdd ratField init (polyScale ratField (pts[i]).2 basis))).natDegree <
          pts.length := by
        rw [polyToQ_add hinit hsc_v, polyToQ_scale hyi_v hb_v]
        exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          (max_lt hdeg (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hb_deg))
      have hih := ih _ hrest hnodup_rest hnext_v hnext_deg
      refine ⟨hih.1, hih.2.1, fun k hk => ?_⟩
      have hev := hih.2.2 k hk
      rw [polyToQ_add hinit hsc_v, polyToQ_scale hyi_v hb_v,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hb_ev k hk] at hev
      rw [hev]
      by_cases hki : k = i
      · subst hki
        simp [hi_not_mem]
      · simp only [hki, ↓reduceIte, mul_zero, add_zero, List.mem_cons, false_or]

/-! ## Section 2: Divisors, Cartesian Product, and Primitive Integer Polynomials -/

lemma posDivisorsAux_mem_iff (m : Nat) : ∀ (fuel d x : Nat),
    x ∈ posDivisorsAux m fuel d ↔ d ≤ x ∧ x < d + fuel ∧ x ≤ m ∧ m % x = 0 := by
  intro fuel
  induction fuel with
  | zero =>
      intro d x; simp [posDivisorsAux]; omega
  | succ fuel ih =>
      intro d x
      unfold posDivisorsAux
      by_cases hdm : d > m
      · simp only [hdm, ↓reduceIte, List.not_mem_nil, false_iff]
        omega
      · simp only [hdm, ↓reduceIte]
        by_cases hdvd : m % d == 0
        · simp only [hdvd, ↓reduceIte, List.mem_cons, ih]
          have hmod : m % d = 0 := beq_iff_eq.mp hdvd
          constructor
          · rintro (rfl | ⟨h1, h2, h3, h4⟩)
            · exact ⟨le_refl _, by omega, by omega, hmod⟩
            · exact ⟨by omega, by omega, h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · left; rfl
            · right; exact ⟨by omega, by omega, h3, h4⟩
        · simp only [hdvd, Bool.false_eq_true, ↓reduceIte, ih]
          have hmod : m % d ≠ 0 := fun h => hdvd (beq_iff_eq.mpr h)
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact absurd h4 hmod
            · exact ⟨by omega, by omega, h3, h4⟩

lemma posDivisors_mem_iff (m : Nat) (hm : m ≠ 0) (x : Nat) :
    x ∈ posDivisors m ↔ 1 ≤ x ∧ x ∣ m := by
  unfold posDivisors
  have hm_beq : (m == 0) = false := beq_false_of_ne hm
  simp only [hm_beq, Bool.false_eq_true, ↓reduceIte, posDivisorsAux_mem_iff]
  constructor
  · rintro ⟨h1, _, _, hmod⟩
    exact ⟨h1, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨h1, hdvd⟩
    have hle : x ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    exact ⟨h1, by omega, hle, Nat.mod_eq_zero_of_dvd hdvd⟩

lemma intDivisors_mem_iff (z : Int) (hz : z ≠ 0) (d : Int) :
    d ∈ intDivisors z ↔ d ∣ z := by
  unfold intDivisors
  have hz_beq : (z == 0) = false := beq_false_of_ne hz
  simp only [hz_beq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · have ⟨_, hdvd⟩ := (posDivisors_mem_iff z.natAbs (Int.natAbs_ne_zero.mpr hz) k).mp hk
      exact Int.ofNat_dvd_left.mpr hdvd
    · have ⟨_, hdvd⟩ := (posDivisors_mem_iff z.natAbs (Int.natAbs_ne_zero.mpr hz) k).mp hk
      exact neg_dvd.mpr (Int.ofNat_dvd_left.mpr hdvd)
  · intro hdvd
    refine ⟨d.natAbs, ?_, ?_⟩
    · rw [posDivisors_mem_iff z.natAbs (Int.natAbs_ne_zero.mpr hz)]
      have hd_ne : d ≠ 0 := by intro h0; subst h0; exact hz (zero_dvd_iff.mp hdvd)
      exact ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd_ne),
        Int.natAbs_dvd_natAbs.mpr hdvd⟩
    · rcases Int.natAbs_eq d with h | h
      · left; exact h
      · right; omega

lemma cartProd_mem_iff : ∀ (ls : List (List Int)) (ys : List Int),
    ys ∈ cartProd ls ↔ ∃ hlen : ys.length = ls.length,
      ∀ i (hi : i < ls.length), ys[i]'(hlen ▸ hi) ∈ ls[i] := by
  intro ls
  induction ls with
  | nil =>
      intro ys
      simp only [cartProd, List.mem_singleton, List.length_nil]
      constructor
      · rintro rfl; exact ⟨rfl, fun i hi => by omega⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons xs rest ih =>
      intro ys
      simp only [cartProd, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨x, hx, r, hr, rfl⟩
        have ⟨hlen, hmem⟩ := (ih r).mp hr
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx
        | succ j => simpa using hmem j (by simpa using hi)
      · rintro ⟨hlen, hmem⟩
        cases ys with
        | nil => simp at hlen
        | cons y r =>
            have h0 := hmem 0 (by simp)
            simp only [List.getElem_cons_zero] at h0
            refine ⟨y, h0, r, ?_, rfl⟩
            rw [ih]
            refine ⟨by simpa using hlen, fun j hj => ?_⟩
            have hj' := hmem (j + 1) (by simpa using hj)
            simpa only [List.getElem_cons_succ] using hj'

/-- Convert an `Int` coefficient list to a `Polynomial ℤ`. -/
noncomputable def intListToPolyZ : List Int → Polynomial ℤ
  | [] => 0
  | a :: t => Polynomial.C a + Polynomial.X * intListToPolyZ t

lemma polyToQ_intListToPolyQ (l : List Int) :
    polyToQ (intListToPolyQ l) = (intListToPolyZ l).map (Int.castRingHom ℚ) := by
  unfold intListToPolyQ
  rw [polyToQ_trim]
  · induction l with
    | nil => simp [polyToQ, intListToPolyZ]
    | cons a t ih =>
        simp only [List.map_cons, polyToQ, intListToPolyZ, Polynomial.map_add, Polynomial.map_C,
          Polynomial.map_mul, Polynomial.map_X]
        rw [RatQ.toRat_ofInt, ih]; simp
  · intro c hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
    exact RatQ.valid_ofInt z

lemma coeff_intListToPolyZ (l : List Int) (k : Nat) :
    (intListToPolyZ l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [intListToPolyZ]
  | cons a t ih =>
      cases k with
      | zero => simp [intListToPolyZ]
      | succ k =>
          rw [intListToPolyZ, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
            Polynomial.coeff_X_mul, ih]
          rfl

lemma eval_map_intCast (P : Polynomial ℤ) (x : ℤ) :
    (P.map (Int.castRingHom ℚ)).eval (x : ℚ) = ((P.eval x : ℤ) : ℚ) := by
  rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  push_cast
  rfl

lemma polyDenomLcm_pos (p : Poly RatQ) (hp : PolyValid p) : 0 < polyDenomLcm p := by
  unfold polyDenomLcm
  suffices h : ∀ (l : Poly RatQ) (init : Nat), PolyValid l → 0 < init →
      0 < l.foldl (fun acc q => Nat.lcm acc q.den) init from h p 1 hp Nat.one_pos
  intro l
  induction l with
  | nil => intro init _ hi; exact hi
  | cons a t ih =>
      intro init hl hi
      have ha : a.den ≠ 0 := hl a (by simp)
      have ht : PolyValid t := fun c hc => hl c (by simp [hc])
      exact ih _ ht (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hi) ha))

lemma dvd_polyDenomLcm (p : Poly RatQ) : ∀ q ∈ p, q.den ∣ polyDenomLcm p := by
  unfold polyDenomLcm
  suffices h : ∀ (l : Poly RatQ) (init : Nat),
      (init ∣ l.foldl (fun acc q => Nat.lcm acc q.den) init) ∧
      ∀ q ∈ l, q.den ∣ l.foldl (fun acc q => Nat.lcm acc q.den) init from (h p 1).2
  intro l
  induction l with
  | nil => intro init; exact ⟨dvd_refl _, fun _ h => by simp at h⟩
  | cons a t ih =>
      intro init
      have ⟨h1, h2⟩ := ih (Nat.lcm init a.den)
      refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | ht
      · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
      · exact h2 q ht

/-- `polyToIntList p` produces a primitive integer polynomial whose image in `ℚ[X]` is a
positive rational multiple of `polyToQ p`. -/
lemma polyToIntList_spec {p : Poly RatQ} (hp : PolyValid p) (hp_nz : polyToQ p ≠ 0) :
    let P := intListToPolyZ (polyToIntList p)
    P.IsPrimitive ∧
    ∃ c : ℚ, 0 < c ∧ P.map (Int.castRingHom ℚ) = Polynomial.C c * polyToQ p := by
  set pt := polyTrim ratField p
  have hpt_v : PolyValid pt := polyValid_trim hp
  have hpt_eq : polyToQ pt = polyToQ p := polyToQ_trim hp
  set L := polyDenomLcm pt
  have hL_pos : 0 < L := polyDenomLcm_pos pt hpt_v
  set raw := pt.map fun q => q.num * ((L / q.den : Nat) : Int)
  have hraw_map : (intListToPolyZ raw).map (Int.castRingHom ℚ) =
      Polynomial.C (L : ℚ) * polyToQ pt := by
    have h : ∀ (l : Poly RatQ), (∀ q ∈ l, q.Valid ∧ q.den ∣ L) →
        (intListToPolyZ (l.map fun q => q.num * ((L / q.den : Nat) : Int))).map
          (Int.castRingHom ℚ) = Polynomial.C (L : ℚ) * polyToQ l := by
      intro l hl
      induction l with
      | nil => simp [intListToPolyZ, polyToQ]
      | cons a t ih =>
          have ⟨ha_v, ha_dvd⟩ := hl a (by simp)
          have ht := ih (fun q hq => hl q (by simp [hq]))
          simp only [List.map_cons, intListToPolyZ, polyToQ, Polynomial.map_add, Polynomial.map_C,
            Polynomial.map_mul, Polynomial.map_X, mul_add]
          rw [ht]
          have hcoeff : ((a.num * ((L / a.den : Nat) : Int) : Int) : ℚ) =
              (L : ℚ) * a.toRat := by
            rw [RatQ.toRat_of_valid ha_v]
            have hmul : ((L / a.den : Nat) : ℚ) * (a.den : ℚ) = (L : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel ha_dvd
            have ha_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_v
            rw [Int.cast_mul, Int.cast_natCast, mul_div_assoc', eq_div_iff ha_q, mul_assoc, hmul,
              mul_comm]
          have hC : Polynomial.C ((Int.castRingHom ℚ) (a.num * ((L / a.den : Nat) : Int))) =
              Polynomial.C (L : ℚ) * Polynomial.C a.toRat := by
            rw [← Polynomial.C_mul]; congr 1
          rw [hC]; ring
    exact h pt (fun q hq => ⟨hpt_v q hq, dvd_polyDenomLcm pt q hq⟩)
  set g := raw.foldl (fun acc z => Nat.gcd acc z.natAbs) 0
  have hg_dvd : ∀ z ∈ raw, (g : Int) ∣ z := by
    suffices h : ∀ (l : List Int) (init : Nat),
        (l.foldl (fun acc z => Nat.gcd acc z.natAbs) init ∣ init) ∧
        ∀ z ∈ l, ((l.foldl (fun acc z => Nat.gcd acc z.natAbs) init : Nat) : Int) ∣ z from
      (h raw 0).2
    intro l
    induction l with
    | nil => intro init; exact ⟨dvd_refl _, fun _ h => by simp at h⟩
    | cons a t ih =>
        intro init
        have ⟨h1, h2⟩ := ih (Nat.gcd init a.natAbs)
        refine ⟨dvd_trans h1 (Nat.gcd_dvd_left _ _), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | ht
        · exact Int.ofNat_dvd_left.mpr (dvd_trans h1 (Nat.gcd_dvd_right _ _))
        · exact h2 z ht
  have hraw_nz : intListToPolyZ raw ≠ 0 := by
    intro h0
    have h1 := hraw_map
    rw [h0, Polynomial.map_zero, hpt_eq] at h1
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
    rcases mul_eq_zero.mp h1.symm with hc | hp0
    · exact hL_ne (Polynomial.C_eq_zero.mp hc)
    · exact hp_nz hp0
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hraw_nz
    apply Polynomial.ext
    intro k
    rw [coeff_intListToPolyZ, Polynomial.coeff_zero]
    by_cases hk : k < raw.length
    · rw [list_getD_eq_getElem _ _ hk]
      have hdvd := hg_dvd raw[k] (List.getElem_mem hk)
      rw [hg0] at hdvd
      exact zero_dvd_iff.mp (by simpa using hdvd)
    · exact list_getD_eq_default _ _ (Nat.le_of_not_lt hk)
  have hg_best : ∀ d : Nat, (∀ z ∈ raw, d ∣ z.natAbs) → d ∣ g := by
    suffices h : ∀ (l : List Int) (init d : Nat), d ∣ init → (∀ z ∈ l, d ∣ z.natAbs) →
        d ∣ l.foldl (fun acc z => Nat.gcd acc z.natAbs) init from
      fun d hd => h raw 0 d (dvd_zero d) hd
    intro l
    induction l with
    | nil => intro init d h _; exact h
    | cons a t ih =>
        intro init d hinit hl
        exact ih _ d (Nat.dvd_gcd hinit (hl a (by simp))) (fun z hz => hl z (by simp [hz]))
  have hpoly_eq : polyToIntList p = if g ≤ 1 then raw else raw.map fun z => z / (g : Int) := rfl
  rw [hpoly_eq]
  split_ifs with hg1
  · have hgcd1 : g = 1 := by omega
    refine ⟨?_, (L : ℚ), Nat.cast_pos.mpr hL_pos, by rw [hraw_map, hpt_eq]⟩
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hrdvd : r.natAbs ∣ g := by
      apply hg_best
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      obtain ⟨q, hq⟩ := hr
      have hc := congrArg (fun f => f.coeff k) hq
      rw [Polynomial.coeff_C_mul, coeff_intListToPolyZ, list_getD_eq_getElem _ _ hk] at hc
      exact Int.natAbs_dvd_natAbs.mpr ⟨q.coeff k, hc⟩
    rw [hgcd1] at hrdvd
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hrdvd)
  · have hdiv_map : (intListToPolyZ (raw.map fun z => z / (g : Int))).map (Int.castRingHom ℚ) =
        Polynomial.C ((L : ℚ) / (g : ℚ)) * polyToQ p := by
      have hscale : Polynomial.C (g : ℤ) * intListToPolyZ (raw.map fun z => z / (g : Int)) =
          intListToPolyZ raw := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_C_mul, coeff_intListToPolyZ, coeff_intListToPolyZ]
        by_cases hk : k < raw.length
        · have hk' : k < (raw.map fun z => z / (g : Int)).length := by simpa using hk
          rw [list_getD_eq_getElem _ _ hk', list_getD_eq_getElem _ _ hk, List.getElem_map]
          exact Int.mul_ediv_cancel' (hg_dvd raw[k] (List.getElem_mem hk))
        · have hk' : ¬ k < (raw.map fun z => z / (g : Int)).length := by simpa using hk
          rw [list_getD_eq_default _ _ (Nat.le_of_not_lt hk'),
            list_getD_eq_default _ _ (Nat.le_of_not_lt hk), mul_zero]
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hscale
      simp only [Polynomial.map_mul, Polynomial.map_C] at hmap
      rw [hraw_map, hpt_eq] at hmap
      have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
      calc (intListToPolyZ (raw.map fun z => z / (g : Int))).map (Int.castRingHom ℚ)
          = Polynomial.C ((g : ℚ)⁻¹) * (Polynomial.C (g : ℚ) *
              (intListToPolyZ (raw.map fun z => z / (g : Int))).map (Int.castRingHom ℚ)) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hg_q, map_one, one_mul]
        _ = Polynomial.C ((g : ℚ)⁻¹) * (Polynomial.C (L : ℚ) * polyToQ p) := by
            simpa using congrArg (Polynomial.C ((g : ℚ)⁻¹) * ·) hmap
        _ = Polynomial.C ((L : ℚ) / (g : ℚ)) * polyToQ p := by
            rw [← mul_assoc, ← Polynomial.C_mul, div_eq_inv_mul]
    refine ⟨?_, (L : ℚ) / (g : ℚ), div_pos (Nat.cast_pos.mpr hL_pos) (Nat.cast_pos.mpr hg_pos),
      hdiv_map⟩
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hrdvd_nat : r.natAbs * g ∣ g := by
      apply hg_best
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      obtain ⟨q, hq⟩ := hr
      have hc := congrArg (fun f => f.coeff k) hq
      have hk' : k < (raw.map fun z => z / (g : Int)).length := by simpa using hk
      rw [Polynomial.coeff_C_mul, coeff_intListToPolyZ, list_getD_eq_getElem _ _ hk',
        List.getElem_map] at hc
      have hmul : r * (g : ℤ) ∣ (raw[k] / (g : ℤ)) * (g : ℤ) :=
        mul_dvd_mul_right ⟨q.coeff k, hc⟩ (g : ℤ)
      rw [Int.ediv_mul_cancel (hg_dvd raw[k] (List.getElem_mem hk))] at hmul
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hmul
    have hr1 : r.natAbs ∣ 1 := (Nat.mul_dvd_mul_iff_right hg_pos).mp (by simpa using hrdvd_nat)
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hr1)

/-! ## Section 3: Rational Root Extraction (`extractRatRootsFuel`) -/

/-- Specification of `extractRatRootsFuel`: extracts all rational roots as monic linear factors,
leaving a monic remainder with no rational roots. -/
lemma extractRatRootsFuel_spec : ∀ (fuel : Nat) (p : Poly RatQ) (acc : List (Poly RatQ)),
    PolyValid p → (polyToQ p).natDegree ≤ fuel →
    (∀ l ∈ acc, PolyValid l ∧ (polyToQ l).Monic ∧ (polyToQ l).natDegree = 1) →
    let (lins, rem) := extractRatRootsFuel fuel p acc
    PolyValid rem ∧
    (∀ l ∈ lins, PolyValid l ∧ (polyToQ l).Monic ∧ (polyToQ l).natDegree = 1) ∧
    (polyToQ p ≠ 0 →
      (polyToQ rem).Monic ∧
      (lins.map polyToQ).prod * polyToQ rem =
        (acc.map polyToQ).prod * polyToQ (polyMonic ratField p) ∧
      (∀ r : ℚ, (polyToQ rem).eval r ≠ 0)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro p acc hp hdeg hacc
      unfold extractRatRootsFuel
      refine ⟨polyValid_monic hp, hacc, fun hp_nz => ?_⟩
      have ⟨hmon_eq, hmon⟩ := polyToQ_monic hp hp_nz
      have hdeg0 : (polyToQ (polyMonic ratField p)).natDegree = 0 := by
        rw [hmon_eq, Polynomial.natDegree_C_mul
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_nz))]
        omega
      have h1 : polyToQ (polyMonic ratField p) = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg0
      refine ⟨hmon, rfl, fun r => ?_⟩
      rw [h1, Polynomial.eval_one]; exact one_ne_zero
  | succ fuel ih =>
      intro p acc hp hdeg hacc
      unfold extractRatRootsFuel
      set pt := polyMonic ratField p
      have hpt_v : PolyValid pt := polyValid_monic hp
      by_cases hle1 : polyDeg ratField pt ≤ 1
      · simp only [hle1, ↓reduceIte]
        by_cases heq1 : polyDeg ratField pt == 1
        · simp only [heq1, ↓reduceIte]
          have hdeg1_nat : polyDeg ratField pt = 1 := beq_iff_eq.mp heq1
          have hpt_nz : polyToQ pt ≠ 0 := by
            intro h0
            have := polyToQ_natDegree hpt_v
            rw [h0, Polynomial.natDegree_zero] at this
            omega
          have hp_nz : polyToQ p ≠ 0 := by
            intro h0; apply hpt_nz; rw [polyToQ_monic_zero hp h0]
          have ⟨_, hpt_mon⟩ := polyToQ_monic hp hp_nz
          have hpt_deg : (polyToQ pt).natDegree = 1 := by
            rw [polyToQ_natDegree hpt_v, hdeg1_nat]
          refine ⟨polyValid_one, fun l hl => ?_, fun _ => ⟨polyToQ_one ▸ Polynomial.monic_one, ?_, ?_⟩⟩
          · rcases List.mem_cons.mp hl with rfl | hl'
            · exact ⟨hpt_v, hpt_mon, hpt_deg⟩
            · exact hacc l hl'
          · simp only [List.map_cons, List.prod_cons, polyToQ_one, mul_one]; ring
          · intro r; rw [polyToQ_one, Polynomial.eval_one]; exact one_ne_zero
        · simp only [heq1, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hpt_v, hacc, fun hp_nz => ?_⟩
          have ⟨_, hpt_mon⟩ := polyToQ_monic hp hp_nz
          have hdeg0 : (polyToQ pt).natDegree = 0 := by
            have := polyToQ_natDegree hpt_v
            have hne1 : polyDeg ratField pt ≠ 1 := fun h => heq1 (beq_iff_eq.mpr h)
            omega
          have h1 : polyToQ pt = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpt_mon hdeg0
          refine ⟨hpt_mon, trivial, fun r => ?_⟩
          rw [h1, Polynomial.eval_one]; exact one_ne_zero
      · simp only [hle1, ↓reduceIte]
        have hdeg_ge2 : 2 ≤ polyDeg ratField pt := by omega
        have hpt_deg : (polyToQ pt).natDegree = polyDeg ratField pt := polyToQ_natDegree hpt_v
        have hpt_nz : polyToQ pt ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hpt_deg; omega
        have hp_nz : polyToQ p ≠ 0 := by
          intro h0; apply hpt_nz; rw [polyToQ_monic_zero hp h0]
        have ⟨hpt_mon_eq, hpt_mon⟩ := polyToQ_monic hp hp_nz
        have hpt_deg_le : (polyToQ pt).natDegree ≤ fuel + 1 := by
          rw [hpt_mon_eq, Polynomial.natDegree_C_mul
            (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_nz))]
          exact hdeg
        set ints := polyToIntList pt
        have ⟨hP_prim, cP, hcP_pos, hP_map⟩ := polyToIntList_spec hpt_v hpt_nz
        set P := intListToPolyZ ints
        have hP_nz : P ≠ 0 := by
          intro h0; rw [h0, Polynomial.map_zero] at hP_map
          rcases mul_eq_zero.mp hP_map.symm with hc | hpt0
          · exact (ne_of_gt hcP_pos) (Polynomial.C_eq_zero.mp hc)
          · exact hpt_nz hpt0
        have ha0_eq : (ints.headD 0 : ℤ) = P.coeff 0 := by
          rw [coeff_intListToPolyZ]; cases ints <;> rfl
        by_cases ha0 : ints.headD 0 == 0
        · simp only [ha0, ↓reduceIte]
          have hP0 : P.coeff 0 = 0 := by rw [← ha0_eq]; exact beq_iff_eq.mp ha0
          have hpt0 : (polyToQ pt).coeff 0 = 0 := by
            have hc0 := congrArg (fun f => f.coeff 0) hP_map
            simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, hP0,
              Int.cast_zero] at hc0
            exact (mul_eq_zero.mp hc0.symm).resolve_left (ne_of_gt hcP_pos)
          have hX_dvd : Polynomial.X ∣ polyToQ pt := Polynomial.X_dvd_iff.mpr hpt0
          have hX_v : PolyValid (polyX ratField) := polyValid_X
          have hX_nz : polyToQ (polyX ratField) ≠ 0 := by
            rw [polyToQ_X]; exact Polynomial.X_ne_zero
          have ⟨hq_v, hq_exact⟩ := polyDiv_exact hpt_v hX_v hX_nz (by rw [polyToQ_X]; exact hX_dvd)
          rw [polyToQ_X] at hq_exact
          have hq_nz : polyToQ (polyDiv ratField pt (polyX ratField)) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq_exact; exact hpt_nz hq_exact
          have hq_deg : (polyToQ (polyDiv ratField pt (polyX ratField))).natDegree ≤ fuel := by
            have := congrArg Polynomial.natDegree hq_exact
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq_nz, Polynomial.natDegree_X] at this
            omega
          have hacc' : ∀ l ∈ polyX ratField :: acc,
              PolyValid l ∧ (polyToQ l).Monic ∧ (polyToQ l).natDegree = 1 := by
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact ⟨hX_v, by rw [polyToQ_X]; exact Polynomial.monic_X,
                by rw [polyToQ_X, Polynomial.natDegree_X]⟩
            · exact hacc l hl'
          have hih := ih (polyDiv ratField pt (polyX ratField)) (polyX ratField :: acc) hq_v hq_deg hacc'
          rcases hrec : extractRatRootsFuel fuel (polyDiv ratField pt (polyX ratField))
            (polyX ratField :: acc) with ⟨lins', rem'⟩
          rw [hrec] at hih
          dsimp only at hih ⊢
          refine ⟨hih.1, hih.2.1, fun _ => ?_⟩
          have ⟨hmon_r, hprod_r, hroots_r⟩ := hih.2.2 hq_nz
          refine ⟨hmon_r, ?_, hroots_r⟩
          rw [hprod_r]
          have hq_mon : (polyToQ (polyDiv ratField pt (polyX ratField))).Monic := by
            have hlc := congrArg Polynomial.leadingCoeff hq_exact
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
              hpt_mon.leadingCoeff] at hlc
            exact hlc.symm
          have hq_mon_eq : polyToQ (polyMonic ratField (polyDiv ratField pt (polyX ratField))) =
              polyToQ (polyDiv ratField pt (polyX ratField)) := by
            rw [(polyToQ_monic hq_v hq_nz).1, hq_mon.leadingCoeff, inv_one, map_one, one_mul]
          rw [hq_mon_eq, List.map_cons, List.prod_cons, polyToQ_X]
          calc Polynomial.X * (acc.map polyToQ).prod *
                  polyToQ (polyDiv ratField pt (polyX ratField))
              = (acc.map polyToQ).prod *
                  (Polynomial.X * polyToQ (polyDiv ratField pt (polyX ratField))) := by ring
            _ = (acc.map polyToQ).prod * polyToQ pt := by rw [← hq_exact]
        · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
          have ha0_nz : ints.headD 0 ≠ 0 := fun h => ha0 (beq_iff_eq.mpr h)
          set numDivs := intDivisors (ints.headD 0)
          set denDivs := posDivisors (ints.getLastD 1).natAbs
          set cand? := numDivs.findSome? fun num =>
            denDivs.findSome? fun den =>
              let r := RatQ.mkNorm num den
              if (polyEval ratField pt r).isZero then some r else none
          cases hcand : cand? with
          | some r =>
              have hr_spec : r.Valid ∧ (polyToQ pt).eval r.toRat = 0 := by
                obtain ⟨_, num, _, _, hinner, _⟩ := List.findSome?_eq_some_iff.mp hcand
                obtain ⟨_, den, _, _, hval, _⟩ := List.findSome?_eq_some_iff.mp hinner
                dsimp only at hval
                split_ifs at hval with hz
                injection hval with hr_eq; subst hr_eq
                have hden_v : (RatQ.mkNorm num den).Valid := RatQ.valid_mkNorm num den
                have ⟨hev, hev_v⟩ := polyToQ_eval hpt_v hden_v
                have hev_z := (RatQ.isZero_iff hev_v).mp hz
                rw [hev] at hev_z
                exact ⟨hden_v, hev_z⟩
              set lin : Poly RatQ := [r.neg, RatQ.one]
              have hlin_v : PolyValid lin := by
                intro c hc
                simp only [lin, List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl
                · exact RatQ.valid_neg hr_spec.1
                · exact RatQ.valid_one
              have hlin_eq : polyToQ lin = Polynomial.X - Polynomial.C r.toRat := by
                simp only [lin, polyToQ, RatQ.toRat_neg, RatQ.toRat_one,
                  map_one, mul_zero, add_zero, mul_one, map_neg]
                ring
              have hlin_mon : (polyToQ lin).Monic := by
                rw [hlin_eq]; exact Polynomial.monic_X_sub_C _
              have hlin_deg : (polyToQ lin).natDegree = 1 := by
                rw [hlin_eq]; exact Polynomial.natDegree_X_sub_C _
              have hlin_dvd : polyToQ lin ∣ polyToQ pt := by
                rw [hlin_eq]; exact Polynomial.dvd_iff_isRoot.mpr hr_spec.2
              have ⟨hq_v, hq_exact⟩ := polyDiv_exact hpt_v hlin_v hlin_mon.ne_zero hlin_dvd
              have hq_nz : polyToQ (polyDiv ratField pt lin) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hq_exact; exact hpt_nz hq_exact
              have hq_deg : (polyToQ (polyDiv ratField pt lin)).natDegree ≤ fuel := by
                have := congrArg Polynomial.natDegree hq_exact
                rw [Polynomial.natDegree_mul hlin_mon.ne_zero hq_nz, hlin_deg] at this
                omega
              have hacc' : ∀ l ∈ lin :: acc,
                  PolyValid l ∧ (polyToQ l).Monic ∧ (polyToQ l).natDegree = 1 := by
                intro l hl
                rcases List.mem_cons.mp hl with rfl | hl'
                · exact ⟨hlin_v, hlin_mon, hlin_deg⟩
                · exact hacc l hl'
              have hih := ih (polyDiv ratField pt lin) (lin :: acc) hq_v hq_deg hacc'
              rcases hrec : extractRatRootsFuel fuel (polyDiv ratField pt lin) (lin :: acc) with
                ⟨lins', rem'⟩
              rw [hrec] at hih
              dsimp only at hih ⊢
              rw [hrec]
              dsimp only
              refine ⟨hih.1, hih.2.1, fun _ => ?_⟩
              have ⟨hmon_r, hprod_r, hroots_r⟩ := hih.2.2 hq_nz
              refine ⟨hmon_r, ?_, hroots_r⟩
              rw [hprod_r]
              have hq_mon : (polyToQ (polyDiv ratField pt lin)).Monic := by
                have hlc := congrArg Polynomial.leadingCoeff hq_exact
                rw [Polynomial.leadingCoeff_mul, hlin_mon.leadingCoeff, one_mul,
                  hpt_mon.leadingCoeff] at hlc
                exact hlc.symm
              have hq_mon_eq : polyToQ (polyMonic ratField (polyDiv ratField pt lin)) =
                  polyToQ (polyDiv ratField pt lin) := by
                rw [(polyToQ_monic hq_v hq_nz).1, hq_mon.leadingCoeff, inv_one, map_one, one_mul]
              rw [hq_mon_eq, List.map_cons, List.prod_cons]
              calc polyToQ lin * (acc.map polyToQ).prod * polyToQ (polyDiv ratField pt lin)
                  = (acc.map polyToQ).prod * (polyToQ lin * polyToQ (polyDiv ratField pt lin)) := by ring
                _ = (acc.map polyToQ).prod * polyToQ pt := by rw [← hq_exact]
          | none =>
              refine ⟨hpt_v, hacc, fun _ => ⟨hpt_mon, rfl, fun r hr => ?_⟩⟩
              have hPr : (P.map (Int.castRingHom ℚ)).eval r = 0 := by
                rw [hP_map, Polynomial.eval_mul, Polynomial.eval_C, hr, mul_zero]
              have ⟨hr_num_dvd, hr_den_dvd⟩ := int_rat_root_dvd hPr
              have had_eq : (ints.getLastD 1 : ℤ) = P.leadingCoeff := by
                have hlen_pos : 0 < ints.length := by
                  cases hi : ints with
                  | nil =>
                      exfalso; apply hP_nz
                      change intListToPolyZ ints = 0; rw [hi]; rfl
                  | cons _ _ => simp
                have hlast_nz : ints[ints.length - 1] ≠ 0 := by
                  have hpt_trim : polyTrim ratField pt = pt := by
                    unfold pt polyMonic
                    dsimp only
                    split_ifs
                    · exact polyTrim_idem []
                    · unfold polyScale
                      split_ifs
                      · exact polyTrim_idem []
                      · exact polyTrim_idem _
                  have hP_deg : P.natDegree = (polyToQ pt).natDegree := by
                    have h1 := congrArg Polynomial.natDegree hP_map
                    rw [Polynomial.natDegree_C_mul (ne_of_gt hcP_pos),
                      Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
                    exact h1
                  have hlen_eq : ints.length = pt.length := by
                    dsimp only [ints, polyToIntList]
                    split_ifs <;> simp [hpt_trim]
                  have hpt_len : pt.length = (polyToQ pt).natDegree + 1 := by
                    have h1 := polyToQ_natDegree hpt_v
                    unfold polyDeg at h1
                    rw [hpt_trim] at h1
                    have hne : pt.isEmpty = false := by
                      cases h : pt with
                      | nil => exfalso; apply hpt_nz; rw [h, polyToQ_nil]
                      | cons _ _ => rfl
                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
                    omega
                  have hidx : ints.length - 1 = P.natDegree := by omega
                  have hcoeff := coeff_intListToPolyZ ints (ints.length - 1)
                  rw [list_getD_eq_getElem _ _ (by omega)] at hcoeff
                  rw [← hcoeff, hidx]
                  exact Polynomial.leadingCoeff_ne_zero.mpr hP_nz
                have hP_deg_eq : P.natDegree = ints.length - 1 := by
                  apply le_antisymm
                  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
                    intro k hk
                    rw [coeff_intListToPolyZ, list_getD_eq_default _ _ (by omega)]
                  · apply Polynomial.le_natDegree_of_ne_zero
                    rw [coeff_intListToPolyZ, list_getD_eq_getElem _ _ (by omega)]
                    exact hlast_nz
                rw [Polynomial.leadingCoeff, hP_deg_eq, coeff_intListToPolyZ,
                  list_getD_eq_getElem _ _ (by omega),
                  List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                  List.getElem?_eq_getElem (by omega)]
                rfl
              have had_nz : (ints.getLastD 1).natAbs ≠ 0 := by
                rw [Int.natAbs_ne_zero, had_eq]
                exact Polynomial.leadingCoeff_ne_zero.mpr hP_nz
              have hnum_mem : r.num ∈ numDivs := by
                rw [intDivisors_mem_iff _ ha0_nz, ha0_eq]; exact hr_num_dvd
              have hden_mem : r.den ∈ denDivs := by
                rw [posDivisors_mem_iff _ had_nz]
                refine ⟨r.pos, ?_⟩
                rw [had_eq]
                exact Int.ofNat_dvd_left.mp hr_den_dvd
              have hr_mk : (RatQ.mkNorm r.num r.den).toRat = r := by
                rw [RatQ.toRat_mkNorm, if_neg (Nat.ne_of_gt r.pos)]
                exact Rat.num_div_den r
              have hnone := List.findSome?_eq_none_iff.mp hcand r.num hnum_mem
              have hnone' := List.findSome?_eq_none_iff.mp hnone r.den hden_mem
              have hden_v : (RatQ.mkNorm r.num r.den).Valid := RatQ.valid_mkNorm r.num r.den
              have ⟨hev, hev_v⟩ := polyToQ_eval hpt_v hden_v
              have hev_z : (polyEval ratField pt (RatQ.mkNorm r.num r.den)).isZero = true := by
                rw [RatQ.isZero_iff hev_v, hev, hr_mk, hr]
              simp [hev_z] at hnone'

/-! ## Section 4: Kronecker's Method (`kroneckerFindFactor`) -/

/-- The `k`-th Kronecker evaluation point `0, 1, -1, 2, -2, ...` is injective on `Nat`. -/
private def kronPt (k : Nat) : Int :=
  if k == 0 then 0
  else if k % 2 == 1 then Int.ofNat ((k + 1) / 2)
  else -Int.ofNat (k / 2)

private lemma kronPt_injective : Function.Injective kronPt := by
  intro a b hab
  unfold kronPt at hab
  split_ifs at hab with ha0 hb0 ha1 hb1 <;> simp_all [Int.ofNat_eq_natCast] <;> omega

/-- If `kroneckerFindFactor p d = some g`, then `g` is a valid monic divisor of `p` with
`1 ≤ deg g ≤ d`. -/
lemma kroneckerFindFactor_sound {p g : Poly RatQ} {d : Nat} (hp : PolyValid p)
    (h : kroneckerFindFactor p d = some g) :
    PolyValid g ∧ (polyToQ g).Monic ∧
    1 ≤ (polyToQ g).natDegree ∧ (polyToQ g).natDegree ≤ d ∧
    polyToQ g ∣ polyToQ p := by
  unfold kroneckerFindFactor at h
  obtain ⟨_, ys, _, _, hval, _⟩ := List.findSome?_eq_some_iff.mp h
  dsimp only at hval
  split_ifs at hval with hdeg hmod
  injection hval with hg_eq; subst hg_eq
  set xs : List Int := (List.range (d + 1)).map kronPt
  set pts := (xs.zip ys).map fun (x, y) => (RatQ.ofInt x, RatQ.ofInt y)
  have hpts_v : ∀ pr ∈ pts, pr.1.Valid ∧ pr.2.Valid := by
    intro pr hpr
    obtain ⟨⟨x, y⟩, _, rfl⟩ := List.mem_map.mp hpr
    exact ⟨RatQ.valid_ofInt x, RatQ.valid_ofInt y⟩
  have hpts_dist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → (pts[i]).1.toRat ≠ (pts[j]).1.toRat := by
    intro i j hi hj hij
    have hi_x : i < xs.length := by
      have : pts.length = min xs.length ys.length := by simp [pts]
      omega
    have hj_x : j < xs.length := by
      have : pts.length = min xs.length ys.length := by simp [pts]
      omega
    simp only [pts, List.getElem_map, List.getElem_zip, RatQ.toRat_ofInt, xs,
      List.getElem_range]
    intro heq
    exact hij (kronPt_injective (Int.cast_injective heq))
  have hlag_v : PolyValid (lagrangeInterp pts) := by
    by_cases hne : 0 < pts.length
    · exact (lagrangeInterp_spec pts hpts_v hpts_dist hne).1
    · have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil]; simp [lagrangeInterp, PolyValid]
  have hcand_v : PolyValid (polyMonic ratField (lagrangeInterp pts)) := polyValid_monic hlag_v
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hdeg
  have hdc_ge : 1 ≤ polyDeg ratField (polyMonic ratField (lagrangeInterp pts)) :=
    of_decide_eq_true h1
  have hdc_le : polyDeg ratField (polyMonic ratField (lagrangeInterp pts)) ≤ d :=
    of_decide_eq_true h2
  have hdeg_eq := polyToQ_natDegree hcand_v
  have hcand_nz : polyToQ (polyMonic ratField (lagrangeInterp pts)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_eq; omega
  have hlag_nz : polyToQ (lagrangeInterp pts) ≠ 0 := by
    intro h0; apply hcand_nz; exact polyToQ_monic_zero hlag_v h0
  have ⟨_, hmon⟩ := polyToQ_monic hlag_v hlag_nz
  have hdvd : polyToQ (polyMonic ratField (lagrangeInterp pts)) ∣ polyToQ p := by
    have ⟨_, hr_v, hdiv, _⟩ := polyDivMod_spec hp hcand_v hcand_nz
    have hr0 : polyToQ (polyDivMod ratField p (polyMonic ratField (lagrangeInterp pts))).2 = 0 :=
      (polyIsZero_iff hr_v).mp hmod
    rw [hr0, add_zero] at hdiv
    exact ⟨polyToQ (polyDivMod ratField p (polyMonic ratField (lagrangeInterp pts))).1,
      by rw [← hdiv, mul_comm]⟩
  exact ⟨hcand_v, hmon, by change 1 ≤ (polyToQ (polyMonic ratField (lagrangeInterp pts))).natDegree; omega,
    by change (polyToQ (polyMonic ratField (lagrangeInterp pts))).natDegree ≤ d; omega, hdvd⟩

/-- Completeness of `kroneckerFindFactor`: if `p` is nonzero with no rational roots and has a
factor `h ∈ ℚ[X]` of degree `1 ≤ deg h ≤ d`, then `kroneckerFindFactor p d` returns `some g`. -/
lemma kroneckerFindFactor_complete {p : Poly RatQ} {d : Nat} (hp : PolyValid p)
    (hp_nz : polyToQ p ≠ 0) (hno_roots : ∀ r : ℚ, (polyToQ p).eval r ≠ 0)
    (h : Polynomial ℚ) (hh_dvd : h ∣ polyToQ p)
    (hh_ge : 1 ≤ h.natDegree) (hh_le : h.natDegree ≤ d) :
    (kroneckerFindFactor p d).isSome = true := by
  by_contra hnone_b
  have hnone : kroneckerFindFactor p d = none := by
    cases hres : kroneckerFindFactor p d with
    | none => rfl
    | some _ => simp [hres] at hnone_b
  have ⟨hP_prim, cP, hcP_pos, hP_map⟩ := polyToIntList_spec hp hp_nz
  set ints := polyToIntList p
  set P := intListToPolyZ ints
  have hh_nz : h ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hh_ge; omega
  obtain ⟨H_raw, cH, hcH_nz, hH_raw_map⟩ : ∃ (H0 : Polynomial ℤ) (c : ℚ), c ≠ 0 ∧
      H0.map (Int.castRingHom ℚ) = Polynomial.C c * h := by
    set L : ℕ := (Finset.range (h.natDegree + 1)).prod fun k => (h.coeff k).den
    have hL_pos : 0 < L := by
      have : ∀ s : Finset ℕ, 0 < s.prod (fun k => (h.coeff k).den) := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha]; exact Nat.mul_pos (h.coeff a).pos ih
      exact this _
    refine ⟨∑ k ∈ Finset.range (h.natDegree + 1),
      Polynomial.C ((h.coeff k).num * ((L / (h.coeff k).den : ℕ) : ℤ)) * Polynomial.X ^ k,
      (L : ℚ), Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos), ?_⟩
    rw [Polynomial.map_sum]
    apply Polynomial.ext
    intro k
    change (Polynomial.lcoeff ℚ k) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Polynomial.coeff_C_mul]
    by_cases hk : k < h.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        have hdvd : (h.coeff k).den ∣ L :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
        have hmul : ((L / (h.coeff k).den : ℕ) : ℚ) * ((h.coeff k).den : ℚ) = (L : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden_ne : ((h.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h.coeff k).den_nz
        change (((h.coeff k).num * ((L / (h.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) = (L : ℚ) * h.coeff k
        rw [Int.cast_mul, Int.cast_natCast]
        have hr : h.coeff k = ((h.coeff k).num : ℚ) / ((h.coeff k).den : ℚ) :=
          (Rat.num_div_den _).symm
        conv_rhs => rw [hr]
        rw [mul_div_assoc', eq_div_iff hden_ne, mul_assoc, hmul, mul_comm]
      · intro b _ hbk
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hbk.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      apply Finset.sum_eq_zero
      intro b hb
      have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hbk.symm, mul_zero]
  set H0 := H_raw.primPart
  have hH_raw_nz : H_raw ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hH_raw_map
    rcases mul_eq_zero.mp hH_raw_map.symm with hc | hh0
    · exact hcH_nz (Polynomial.C_eq_zero.mp hc)
    · exact hh_nz hh0
  have hH0_prim : H0.IsPrimitive := Polynomial.isPrimitive_primPart H_raw
  have hH0_eq : H_raw = Polynomial.C H_raw.content * H0 := Polynomial.eq_C_content_mul_primPart H_raw
  have hH0_content_nz : (H_raw.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.content_eq_zero_iff.not.mpr hH_raw_nz)
  have hH0_map : H0.map (Int.castRingHom ℚ) = Polynomial.C (cH / (H_raw.content : ℚ)) * h := by
    have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) hH0_eq.symm
    simp only [Polynomial.map_mul, Polynomial.map_C] at hm
    rw [hH_raw_map] at hm
    calc H0.map (Int.castRingHom ℚ)
        = Polynomial.C ((H_raw.content : ℚ)⁻¹) * (Polynomial.C (H_raw.content : ℚ) *
            H0.map (Int.castRingHom ℚ)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hH0_content_nz, map_one, one_mul]
      _ = Polynomial.C ((H_raw.content : ℚ)⁻¹) * (Polynomial.C cH * h) := by
          simpa using congrArg (Polynomial.C ((H_raw.content : ℚ)⁻¹) * ·) hm
      _ = Polynomial.C (cH / (H_raw.content : ℚ)) * h := by
          rw [← mul_assoc, ← Polynomial.C_mul, div_eq_inv_mul]
  have hH0_dvd_Q : H0.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    rw [hH0_map, hP_map]
    obtain ⟨q, hq⟩ := hh_dvd
    refine ⟨Polynomial.C (cP * (H_raw.content : ℚ) / cH) * q, ?_⟩
    rw [hq]
    have : Polynomial.C (cH / (H_raw.content : ℚ)) * Polynomial.C (cP * (H_raw.content : ℚ) / cH) =
        Polynomial.C cP := by
      rw [← Polynomial.C_mul]; congr 1; field_simp [hcH_nz, hH0_content_nz]
    calc Polynomial.C cP * (h * q)
        = (Polynomial.C (cH / (H_raw.content : ℚ)) *
            Polynomial.C (cP * (H_raw.content : ℚ) / cH)) * (h * q) := by rw [this]
      _ = Polynomial.C (cH / (H_raw.content : ℚ)) * h *
            (Polynomial.C (cP * (H_raw.content : ℚ) / cH) * q) := by ring
  have hH0_dvd_Z : H0 ∣ P :=
    (hH0_prim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr hH0_dvd_Q
  set H : Polynomial ℤ := if H0.eval 0 > 0 then H0 else -H0
  have hH_dvd_Z : H ∣ P := by
    dsimp only [H]; split_ifs
    · exact hH0_dvd_Z
    · exact neg_dvd.mpr hH0_dvd_Z
  have hH_deg : H.natDegree = h.natDegree := by
    have h0 : H0.natDegree = h.natDegree := by
      have hm := congrArg Polynomial.natDegree hH0_map
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_C_mul (div_ne_zero hcH_nz hH0_content_nz)] at hm
      exact hm
    dsimp only [H]; split_ifs
    · exact h0
    · rw [Polynomial.natDegree_neg]; exact h0
  have hP_eval_ne : ∀ x : ℤ, P.eval x ≠ 0 := by
    intro x hx
    have h1 : (P.map (Int.castRingHom ℚ)).eval (x : ℚ) = 0 := by
      rw [eval_map_intCast, hx, Int.cast_zero]
    rw [hP_map, Polynomial.eval_mul, Polynomial.eval_C] at h1
    exact hno_roots (x : ℚ) ((mul_eq_zero.mp h1).resolve_left (ne_of_gt hcP_pos))
  have hH_eval0_pos : H.eval 0 > 0 := by
    have hH0_eval0_ne : H0.eval 0 ≠ 0 := by
      intro h0
      have hdvd : H0.eval 0 ∣ P.eval 0 := map_dvd (Polynomial.evalRingHom (0 : ℤ)) hH0_dvd_Z
      rw [h0] at hdvd
      exact hP_eval_ne 0 (zero_dvd_iff.mp hdvd)
    dsimp only [H]; split_ifs with hpos
    · exact hpos
    · rw [Polynomial.eval_neg]; omega
  unfold kroneckerFindFactor at hnone
  set xs : List Int := (List.range (d + 1)).map kronPt
  set ys : List Int := xs.map fun x => H.eval x
  have hval_eq : ∀ x : ℤ, (polyEval ratField (intListToPolyQ ints) (RatQ.ofInt x)).num = P.eval x := by
    intro x
    have hv : PolyValid (intListToPolyQ ints) := by
      unfold intListToPolyQ; apply polyValid_trim
      intro c hc; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc; exact RatQ.valid_ofInt z
    have hq : (polyEval ratField (intListToPolyQ ints) (RatQ.ofInt x)).toRat = ((P.eval x : ℤ) : ℚ) := by
      rw [(polyToQ_eval hv (RatQ.valid_ofInt x)).1, polyToQ_intListToPolyQ, RatQ.toRat_ofInt,
        eval_map_intCast]
    have hden1 : (polyEval ratField (intListToPolyQ ints) (RatQ.ofInt x)).den = 1 := by
      have hadd1 : ∀ a b : RatQ, a.den = 1 → b.den = 1 → (RatQ.add a b).den = 1 := by
        intro a b ha hb
        unfold RatQ.add RatQ.mkNorm
        rw [ha, hb]
        simp only [Nat.mul_one, beq_iff_eq, one_ne_zero, ↓reduceIte]
        split_ifs <;> simp [Nat.gcd_one_right]
      have hmul1 : ∀ a b : RatQ, a.den = 1 → b.den = 1 → (RatQ.mul a b).den = 1 := by
        intro a b ha hb
        unfold RatQ.mul RatQ.mkNorm
        rw [ha, hb]
        simp only [Nat.mul_one, beq_iff_eq, one_ne_zero, ↓reduceIte]
        split_ifs <;> simp [Nat.gcd_one_right]
      have hall1 : ∀ c ∈ intListToPolyQ ints, c.den = 1 :=
        polyTrim_mem_imp (fun a ha => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha; rfl)
      unfold polyEval
      suffices hfold : ∀ (l : Poly RatQ), (∀ c ∈ l, c.den = 1) →
          (l.foldr (fun c acc => ratField.add c (ratField.mul (RatQ.ofInt x) acc))
            ratField.zero).den = 1 from hfold _ hall1
      intro l hl
      induction l with
      | nil => rfl
      | cons c rest ihr =>
          exact hadd1 c _ (hl c (by simp))
            (hmul1 _ _ rfl (ihr (fun a ha => hl a (by simp [ha]))))
    rw [RatQ.toRat, hden1, if_neg one_ne_zero, Nat.cast_one, div_one] at hq
    exact Int.cast_injective hq
  have hys_mem : ys ∈ cartProd (match (xs.map fun x =>
      (polyEval ratField (intListToPolyQ ints) (RatQ.ofInt x)).num).map intDivisors with
      | [] => []
      | first :: rest => (first.filter (fun z => z > 0)) :: rest) := by
    have hxs_cons : xs = 0 :: (List.range d).map (fun k => kronPt (k + 1)) := by
      simp [xs, List.range_succ_eq_map, kronPt]
    rw [cartProd_mem_iff]
    have hlen : ys.length = d + 1 := by simp [ys, xs]
    have hdl_len : (match (xs.map fun x =>
        (polyEval ratField (intListToPolyQ ints) (RatQ.ofInt x)).num).map intDivisors with
        | [] => []
        | first :: rest => (first.filter (fun z => z > 0)) :: rest).length = d + 1 := by
      rw [hxs_cons]; simp
    refine ⟨by omega, fun i hi => ?_⟩
    have hi_d : i < d + 1 := by omega
    cases i with
    | zero =>
        simp only [hxs_cons, List.map_cons, List.getElem_cons_zero, List.mem_filter,
          decide_eq_true_eq]
        have hys0 : ys[0]'(by omega) = H.eval 0 := by simp [ys, hxs_cons]
        rw [hys0, hval_eq 0, intDivisors_mem_iff _ (hP_eval_ne 0)]
        exact ⟨Polynomial.eval_dvd hH_dvd_Z, hH_eval0_pos⟩
    | succ j =>
        have hysj : ys[j + 1]'(by omega) = H.eval (kronPt (j + 1)) := by
          simp [ys, xs]
        simp only [hxs_cons, List.map_cons, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        rw [hysj, hval_eq, intDivisors_mem_iff _ (hP_eval_ne _)]
        exact Polynomial.eval_dvd hH_dvd_Z
  have htest := List.findSome?_eq_none_iff.mp hnone ys hys_mem
  set pts := (xs.zip ys).map fun (x, y) => (RatQ.ofInt x, RatQ.ofInt y)
  have hpts_len : pts.length = d + 1 := by simp [pts, xs, ys]
  have hpts_v : ∀ pr ∈ pts, pr.1.Valid ∧ pr.2.Valid := by
    intro pr hpr
    obtain ⟨⟨x, y⟩, _, rfl⟩ := List.mem_map.mp hpr
    exact ⟨RatQ.valid_ofInt x, RatQ.valid_ofInt y⟩
  have hpts_dist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → (pts[i]).1.toRat ≠ (pts[j]).1.toRat := by
    intro i j hi hj hij
    simp only [pts, List.getElem_map, List.getElem_zip, RatQ.toRat_ofInt, xs,
      List.getElem_range]
    intro heq
    exact hij (kronPt_injective (Int.cast_injective heq))
  have ⟨hlag_v, hlag_deg, hlag_ev⟩ := lagrangeInterp_spec pts hpts_v hpts_dist (by omega)
  have hlag_eq : polyToQ (lagrangeInterp pts) = H.map (Int.castRingHom ℚ) := by
    set D := polyToQ (lagrangeInterp pts) - H.map (Int.castRingHom ℚ)
    suffices hD0 : D = 0 from sub_eq_zero.mp hD0
    by_contra hD_ne
    have hD_deg : D.natDegree < d + 1 := by
      have hH_map_deg : (H.map (Int.castRingHom ℚ)).natDegree ≤ d := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hH_deg]; exact hh_le
      calc D.natDegree
          ≤ max (polyToQ (lagrangeInterp pts)).natDegree (H.map (Int.castRingHom ℚ)).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ < d + 1 := max_lt (by omega) (by omega)
    have hroots : ∀ k ∈ Finset.range (d + 1), ((kronPt k : ℤ) : ℚ) ∈ D.roots := by
      intro k hk
      have hk_lt : k < d + 1 := Finset.mem_range.mp hk
      rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot, Polynomial.eval_sub]
      have hev1 := hlag_ev k (by omega)
      simp only [pts, List.getElem_map, List.getElem_zip, RatQ.toRat_ofInt, xs, ys,
        List.getElem_range] at hev1
      rw [hev1, eval_map_intCast, sub_self]
    have hcard_le : (Finset.range (d + 1)).card ≤ D.roots.card := by
      have hinj : Set.InjOn (fun k : ℕ => ((kronPt k : ℤ) : ℚ)) (Finset.range (d + 1)) :=
        fun a _ b _ hab => kronPt_injective (Int.cast_injective hab)
      set img := (Finset.range (d + 1)).image (fun k => ((kronPt k : ℤ) : ℚ))
      have hsub : img.val ⊆ D.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        exact hroots k hk
      calc (Finset.range (d + 1)).card
          = img.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ D.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset img.nodup).mpr hsub)
    have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
    simp only [Finset.card_range] at hcard_le
    omega
  have hlag_nz : polyToQ (lagrangeInterp pts) ≠ 0 := by
    rw [hlag_eq]
    intro h0
    have hdeg0 := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hH_deg,
      Polynomial.natDegree_zero] at hdeg0
    omega
  set cand := polyMonic ratField (lagrangeInterp pts)
  have hcand_v : PolyValid cand := polyValid_monic hlag_v
  have ⟨hcand_eq, hcand_mon⟩ := polyToQ_monic hlag_v hlag_nz
  have hcand_deg : polyDeg ratField cand = h.natDegree := by
    rw [← polyToQ_natDegree hcand_v, hcand_eq,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hlag_nz)),
      hlag_eq, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hH_deg]
  have hcand_dvd : polyToQ cand ∣ polyToQ p := by
    rw [hcand_eq, hlag_eq]
    have hH_dvd_Q : H.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) :=
      Polynomial.map_dvd (Int.castRingHom ℚ) hH_dvd_Z
    rw [hP_map] at hH_dvd_Q
    obtain ⟨q, hq⟩ := hH_dvd_Q
    refine ⟨Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff * cP⁻¹) * q, ?_⟩
    have h1 : Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff)⁻¹ *
        Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff * cP⁻¹) =
        Polynomial.C cP⁻¹ := by
      rw [← Polynomial.C_mul]; congr 1
      have hlc : (H.map (Int.castRingHom ℚ)).leadingCoeff ≠ 0 := by
        rw [← hlag_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hlag_nz
      field_simp [hlc, ne_of_gt hcP_pos]
    calc polyToQ p
        = Polynomial.C cP⁻¹ * (Polynomial.C cP * polyToQ p) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (ne_of_gt hcP_pos), map_one, one_mul]
      _ = Polynomial.C cP⁻¹ * (H.map (Int.castRingHom ℚ) * q) := by rw [hq]
      _ = (Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff)⁻¹ *
            Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff * cP⁻¹)) *
            (H.map (Int.castRingHom ℚ) * q) := by rw [h1]
      _ = Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff)⁻¹ * H.map (Int.castRingHom ℚ) *
            (Polynomial.C ((H.map (Int.castRingHom ℚ)).leadingCoeff * cP⁻¹) * q) := by ring
  have hcand_mod : polyIsZero ratField (polyMod ratField p cand) = true := by
    have ⟨_, hr_v, hdiv, hr_deg⟩ := polyDivMod_spec hp hcand_v hcand_mon.ne_zero
    unfold polyMod
    rw [polyIsZero_iff hr_v]
    obtain ⟨q0, hq0⟩ := hcand_dvd
    rcases hr_deg with h0 | hlt
    · exact h0
    · by_cases hr0 : polyToQ (polyDivMod ratField p cand).2 = 0
      · exact hr0
      · exfalso
        have hdvd_r : polyToQ cand ∣ polyToQ (polyDivMod ratField p cand).2 := by
          refine ⟨q0 - polyToQ (polyDivMod ratField p cand).1, ?_⟩
          linear_combination hdiv + hq0
        have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr0
        omega
  have hcond : (1 ≤ polyDeg ratField cand && polyDeg ratField cand ≤ d) = true := by
    rw [hcand_deg, Bool.and_eq_true]
    exact ⟨decide_eq_true hh_ge, decide_eq_true hh_le⟩
  change (if (1 ≤ polyDeg ratField cand && polyDeg ratField cand ≤ d) then
    if polyIsZero ratField (polyMod ratField p cand) then some cand else none else none) = none
    at htest
  rw [hcond, if_pos rfl, hcand_mod, if_pos rfl] at htest
  exact absurd htest (by simp)

/-! ## Section 5: Complete Factorization over `ℚ` (`factorPolyQ_spec`) -/

lemma factorSqfreeQFuel_spec : ∀ (fuel : Nat) (p : Poly RatQ),
    PolyValid p → (polyToQ p).natDegree ≤ fuel →
    (∀ f ∈ factorSqfreeQFuel fuel p,
      PolyValid f ∧ (polyToQ f).Monic ∧ Irreducible (polyToQ f)) ∧
    (polyToQ p ≠ 0 →
      ((factorSqfreeQFuel fuel p).map polyToQ).prod = polyToQ (polyMonic ratField p)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro p hp hdeg
      unfold factorSqfreeQFuel
      have hdeg0 : polyDeg ratField p = 0 := by
        rw [← polyToQ_natDegree hp]; omega
      simp only [hdeg0, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, List.not_mem_nil,
        false_implies, implies_true, List.map_nil, List.prod_nil, true_and]
      intro hp_nz
      have ⟨hmon_eq, hmon⟩ := polyToQ_monic hp hp_nz
      have hmd : (polyToQ (polyMonic ratField p)).natDegree = 0 := by
        rw [hmon_eq, Polynomial.natDegree_C_mul
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_nz))]
        omega
      exact (Polynomial.eq_one_of_monic_natDegree_zero hmon hmd).symm
  | succ fuel ih =>
      intro p hp hdeg
      unfold factorSqfreeQFuel
      set pt := polyMonic ratField p
      have hpt_v : PolyValid pt := polyValid_monic hp
      by_cases hdp0 : polyDeg ratField pt == 0
      · simp only [hdp0, ↓reduceIte, List.not_mem_nil, false_implies, implies_true,
          List.map_nil, List.prod_nil, true_and]
        intro hp_nz
        have ⟨_, hmon⟩ := polyToQ_monic hp hp_nz
        have hmd : (polyToQ pt).natDegree = 0 := by
          rw [polyToQ_natDegree hpt_v]; exact beq_iff_eq.mp hdp0
        exact (Polynomial.eq_one_of_monic_natDegree_zero hmon hmd).symm
      · simp only [hdp0, Bool.false_eq_true, ↓reduceIte]
        have hpt_nz : polyToQ pt ≠ 0 := by
          intro h0
          apply hdp0; rw [beq_iff_eq, ← polyToQ_natDegree hpt_v, h0, Polynomial.natDegree_zero]
        have hp_nz : polyToQ p ≠ 0 := by
          intro h0; apply hpt_nz; rw [polyToQ_monic_zero hp h0]
        have ⟨hpt_mon_eq, hpt_mon⟩ := polyToQ_monic hp hp_nz
        have hpt_deg_le : (polyToQ pt).natDegree ≤ fuel + 1 := by
          rw [hpt_mon_eq, Polynomial.natDegree_C_mul
            (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_nz))]
          exact hdeg
        by_cases hdp1 : polyDeg ratField pt == 1
        · simp only [hdp1, ↓reduceIte, List.mem_singleton, List.map_singleton, List.prod_singleton]
          have hdeg1 : (polyToQ pt).natDegree = 1 := by
            rw [polyToQ_natDegree hpt_v]; exact beq_iff_eq.mp hdp1
          exact ⟨fun f hf => by subst hf; exact ⟨hpt_v, hpt_mon, Polynomial.irreducible_of_degree_eq_one
            (Polynomial.degree_eq_natDegree hpt_nz ▸ by exact_mod_cast hdeg1)⟩, fun _ => trivial⟩
        · simp only [hdp1, Bool.false_eq_true, ↓reduceIte]
          have hex := extractRatRootsFuel_spec (polyDeg ratField pt + 1) pt [] hpt_v
            (by rw [polyToQ_natDegree hpt_v]; omega) (by simp)
          rcases hrec : extractRatRootsFuel (polyDeg ratField pt + 1) pt [] with ⟨lins, rem⟩
          rw [hrec] at hex
          have ⟨hrem_v, hlins_spec, hrem_spec⟩ := hex
          have ⟨hrem_mon, hprod_eq, hrem_noroots⟩ := hrem_spec hpt_nz
          simp only [List.map_nil, List.prod_nil, one_mul] at hprod_eq
          have hpt_mon_idem : polyToQ (polyMonic ratField pt) = polyToQ pt := by
            rw [(polyToQ_monic hpt_v hpt_nz).1, hpt_mon.leadingCoeff, inv_one, map_one, one_mul]
          rw [hpt_mon_idem] at hprod_eq
          have hlins_irred : ∀ f ∈ lins,
              PolyValid f ∧ (polyToQ f).Monic ∧ Irreducible (polyToQ f) := by
            intro f hf
            have ⟨hv, hm, hd⟩ := hlins_spec f hf
            exact ⟨hv, hm, Polynomial.irreducible_of_degree_eq_one
              (Polynomial.degree_eq_natDegree hm.ne_zero ▸ by exact_mod_cast hd)⟩
          have hrem_deg_le : (polyToQ rem).natDegree ≤ (polyToQ pt).natDegree := by
            have hprod_nz : (lins.map polyToQ).prod * polyToQ rem ≠ 0 := by
              rw [hprod_eq]; exact hpt_nz
            rw [← hprod_eq]
            exact Polynomial.natDegree_le_of_dvd (dvd_mul_left _ _) hprod_nz
          dsimp only
          by_cases hdr0 : polyDeg ratField rem == 0
          · simp only [hdr0, ↓reduceIte]
            have hrem1 : polyToQ rem = 1 :=
              Polynomial.eq_one_of_monic_natDegree_zero hrem_mon
                (by rw [polyToQ_natDegree hrem_v]; exact beq_iff_eq.mp hdr0)
            rw [hrem1, mul_one] at hprod_eq
            exact ⟨hlins_irred, fun _ => hprod_eq⟩
          · simp only [hdr0, Bool.false_eq_true, ↓reduceIte]
            have hrem_deg_pos : 1 ≤ (polyToQ rem).natDegree := by
              have hne0 : polyDeg ratField rem ≠ 0 := fun h => hdr0 (beq_iff_eq.mpr h)
              rw [polyToQ_natDegree hrem_v]; omega
            by_cases hdr3 : polyDeg ratField rem ≤ 3
            · simp only [hdr3, ↓reduceIte]
              have hrem_irred : Irreducible (polyToQ rem) := by
                have hdeg_le3 : (polyToQ rem).natDegree ≤ 3 := by
                  rw [polyToQ_natDegree hrem_v]; exact hdr3
                refine ⟨?_, fun a b hab => ?_⟩
                · intro hu
                  have := Polynomial.natDegree_eq_zero_of_isUnit hu
                  omega
                · have ha_ne : a ≠ 0 := fun h0 => hrem_mon.ne_zero (by rw [hab, h0, zero_mul])
                  have hb_ne : b ≠ 0 := fun h0 => hrem_mon.ne_zero (by rw [hab, h0, mul_zero])
                  have hsum := congrArg Polynomial.natDegree hab
                  rw [Polynomial.natDegree_mul ha_ne hb_ne] at hsum
                  by_cases ha0 : a.natDegree = 0
                  · left
                    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
                    exact (isUnit_iff_ne_zero.mpr fun hc => ha_ne
                      (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero])).map Polynomial.C
                  · by_cases hb0 : b.natDegree = 0
                    · right
                      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
                      exact (isUnit_iff_ne_zero.mpr fun hc => hb_ne
                        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero])).map Polynomial.C
                    · exfalso
                      have hlin_root : ∀ u : Polynomial ℚ, u.natDegree = 1 → u ∣ polyToQ rem → False := by
                        intro u hu1 hdvd
                        set r := -(u.coeff 0) / u.coeff 1
                        have hu_nz : u ≠ 0 := by
                          intro h0; rw [h0, Polynomial.natDegree_zero] at hu1; omega
                        have hu1_ne : u.coeff 1 ≠ 0 := by
                          have := Polynomial.leadingCoeff_ne_zero.mpr hu_nz
                          rwa [Polynomial.leadingCoeff, hu1] at this
                        have hu_eq : u = Polynomial.C (u.coeff 0) + Polynomial.C (u.coeff 1) * Polynomial.X := by
                          apply Polynomial.ext; intro k
                          match k with
                          | 0 => simp
                          | 1 => simp
                          | k + 2 =>
                              simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
                        have hur : u.eval r = 0 := by
                          rw [hu_eq]; simp only [Polynomial.eval_add, Polynomial.eval_C,
                            Polynomial.eval_mul, Polynomial.eval_X, r]
                          field_simp [hu1_ne]; ring
                        obtain ⟨w, hw⟩ := hdvd
                        apply hrem_noroots r
                        rw [hw, Polynomial.eval_mul, hur, zero_mul]
                      by_cases ha1 : a.natDegree = 1
                      · exact hlin_root a ha1 ⟨b, hab⟩
                      · exact hlin_root b (by omega) ⟨a, by rw [hab, mul_comm]⟩
              refine ⟨fun f hf => ?_, fun _ => ?_⟩
              · rcases List.mem_cons.mp hf with rfl | hf'
                · exact ⟨hrem_v, hrem_mon, hrem_irred⟩
                · exact hlins_irred f hf'
              · rw [List.map_cons, List.prod_cons, mul_comm, hprod_eq]
            · simp only [hdr3, ↓reduceIte]
              set dr := polyDeg ratField rem
              have hdr_eq : dr = (polyToQ rem).natDegree := (polyToQ_natDegree hrem_v).symm
              set found? := (List.range (dr / 2)).findSome? fun k =>
                let deg := k + 2
                if deg ≤ dr / 2 then kroneckerFindFactor rem deg else none
              cases hfound : found? with
              | none =>
                  have hrem_irred : Irreducible (polyToQ rem) := by
                    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
                      fun a b hab => ?_⟩
                    have ha_ne : a ≠ 0 := fun h0 => hrem_mon.ne_zero (by rw [hab, h0, zero_mul])
                    have hb_ne : b ≠ 0 := fun h0 => hrem_mon.ne_zero (by rw [hab, h0, mul_zero])
                    have hsum := congrArg Polynomial.natDegree hab
                    rw [Polynomial.natDegree_mul ha_ne hb_ne] at hsum
                    by_cases ha0 : a.natDegree = 0
                    · left
                      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
                      exact (isUnit_iff_ne_zero.mpr fun hc => ha_ne
                        (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero])).map Polynomial.C
                    · by_cases hb0 : b.natDegree = 0
                      · right
                        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
                        exact (isUnit_iff_ne_zero.mpr fun hc => hb_ne
                          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero])).map Polynomial.C
                      · exfalso
                        have hex_small : ∃ u : Polynomial ℚ, u ∣ polyToQ rem ∧
                            1 ≤ u.natDegree ∧ u.natDegree ≤ dr / 2 := by
                          by_cases hle : a.natDegree ≤ b.natDegree
                          · exact ⟨a, ⟨b, hab⟩, by omega, by omega⟩
                          · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, by omega, by omega⟩
                        obtain ⟨u, hu_dvd, hu_ge, hu_le⟩ := hex_small
                        have hu_ge2 : 2 ≤ u.natDegree := by
                          by_contra hlt; have hu1 : u.natDegree = 1 := by omega
                          set r := -(u.coeff 0) / u.coeff 1
                          have hu_nz : u ≠ 0 := by
                            intro h0; rw [h0, Polynomial.natDegree_zero] at hu1; omega
                          have hu1_ne : u.coeff 1 ≠ 0 := by
                            have := Polynomial.leadingCoeff_ne_zero.mpr hu_nz
                            rwa [Polynomial.leadingCoeff, hu1] at this
                          have hu_eq : u = Polynomial.C (u.coeff 0) + Polynomial.C (u.coeff 1) * Polynomial.X := by
                            apply Polynomial.ext; intro k
                            match k with
                            | 0 => simp
                            | 1 => simp
                            | k + 2 =>
                                simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
                          have hur : u.eval r = 0 := by
                            rw [hu_eq]; simp only [Polynomial.eval_add, Polynomial.eval_C,
                              Polynomial.eval_mul, Polynomial.eval_X, r]
                            field_simp [hu1_ne]; ring
                          obtain ⟨w, hw⟩ := hu_dvd
                          apply hrem_noroots r
                          rw [hw, Polynomial.eval_mul, hur, zero_mul]
                        have hcomp := kroneckerFindFactor_complete hrem_v hrem_mon.ne_zero
                          hrem_noroots u hu_dvd hu_ge (le_refl _)
                        have hk_mem : u.natDegree - 2 ∈ List.range (dr / 2) :=
                          List.mem_range.mpr (by omega)
                        have hnone_k := List.findSome?_eq_none_iff.mp hfound (u.natDegree - 2) hk_mem
                        have hk_add : u.natDegree - 2 + 2 = u.natDegree := by omega
                        simp only [hk_add, hu_le, ↓reduceIte] at hnone_k
                        rw [hnone_k] at hcomp
                        simp at hcomp
                  refine ⟨fun f hf => ?_, fun _ => ?_⟩
                  · rcases List.mem_cons.mp hf with rfl | hf'
                    · exact ⟨hrem_v, hrem_mon, hrem_irred⟩
                    · exact hlins_irred f hf'
                  · rw [List.map_cons, List.prod_cons, mul_comm, hprod_eq]
              | some g =>
                  obtain ⟨_, k, _, _, hfk, _⟩ := List.findSome?_eq_some_iff.mp hfound
                  dsimp only at hfk
                  split_ifs at hfk with hkle
                  have ⟨hg_v, hg_mon, hg_ge, hg_le, hg_dvd⟩ := kroneckerFindFactor_sound hrem_v hfk
                  have ⟨hq_v, hq_exact⟩ := polyDiv_exact hrem_v hg_v hg_mon.ne_zero hg_dvd
                  have hq_nz : polyToQ (polyDiv ratField rem g) ≠ 0 := by
                    intro h0; rw [h0, mul_zero] at hq_exact; exact hrem_mon.ne_zero hq_exact
                  have hdeg_sum := congrArg Polynomial.natDegree hq_exact
                  rw [Polynomial.natDegree_mul hg_mon.ne_zero hq_nz] at hdeg_sum
                  have hg_deg_le : (polyToQ g).natDegree ≤ fuel := by omega
                  have hq_deg_le : (polyToQ (polyDiv ratField rem g)).natDegree ≤ fuel := by omega
                  have ihg := ih g hg_v hg_deg_le
                  have ihq := ih (polyDiv ratField rem g) hq_v hq_deg_le
                  refine ⟨fun f hf => ?_, fun _ => ?_⟩
                  · simp only [List.mem_append] at hf
                    rcases hf with (hf | hf) | hf
                    · exact hlins_irred f hf
                    · exact ihg.1 f hf
                    · exact ihq.1 f hf
                  · simp only [List.map_append, List.prod_append]
                    rw [ihg.2 hg_mon.ne_zero, ihq.2 hq_nz]
                    have hg_mon_eq : polyToQ (polyMonic ratField g) = polyToQ g := by
                      rw [(polyToQ_monic hg_v hg_mon.ne_zero).1, hg_mon.leadingCoeff, inv_one,
                        map_one, one_mul]
                    have hq_mon : (polyToQ (polyDiv ratField rem g)).Monic := by
                      have hlc := congrArg Polynomial.leadingCoeff hq_exact
                      rw [Polynomial.leadingCoeff_mul, hg_mon.leadingCoeff, one_mul,
                        hrem_mon.leadingCoeff] at hlc
                      exact hlc.symm
                    have hq_mon_eq : polyToQ (polyMonic ratField (polyDiv ratField rem g)) =
                        polyToQ (polyDiv ratField rem g) := by
                      rw [(polyToQ_monic hq_v hq_nz).1, hq_mon.leadingCoeff, inv_one,
                        map_one, one_mul]
                    rw [hg_mon_eq, hq_mon_eq, mul_assoc, ← hq_exact, hprod_eq]

/-- **Main Specification of `factorPolyQ`**:
Every factor returned by `factorPolyQ p` is valid, monic, and irreducible in `ℚ[X]`, and when
`polyToQ p ≠ 0`, their product equals `polyToQ (polySqfreePart ratField p)`. -/
theorem factorPolyQ_spec {p : Poly RatQ} (hp : PolyValid p) :
    (∀ f ∈ factorPolyQ p, PolyValid f ∧ (polyToQ f).Monic ∧ Irreducible (polyToQ f)) ∧
    (polyToQ p ≠ 0 →
      ((factorPolyQ p).map polyToQ).prod = polyToQ (polySqfreePart ratField p)) := by
  unfold factorPolyQ
  have hsf_v := polyValid_sqfreePart hp
  have hdeg : (polyToQ (polySqfreePart ratField p)).natDegree ≤
      polyDeg ratField (polySqfreePart ratField p) + 1 := by
    rw [polyToQ_natDegree hsf_v]; omega
  have h := factorSqfreeQFuel_spec _ _ hsf_v hdeg
  refine ⟨h.1, fun hp_nz => ?_⟩
  have ⟨_, hsf_mon, _, _, _⟩ := polySqfreePart_spec hp hp_nz
  rw [h.2 hsf_mon.ne_zero, (polyToQ_monic hsf_v hsf_mon.ne_zero).1, hsf_mon.leadingCoeff,
    inv_one, map_one, one_mul]

end FODecide.FinFields
