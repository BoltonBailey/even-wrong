/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsGalois
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Soundness & Completeness Proofs for `FinFieldsAlg.lean`

Bridges the pure-`Init` computable rational arithmetic (`RatQ`) and univariate polynomial
operations (`Poly RatQ`) to Mathlib's `ℚ` and `Polynomial ℚ`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: `RatQ` to `ℚ` -/

/-- Interpret a `RatQ` as a Mathlib rational number in `ℚ`. -/
def RatQ.toRat (q : RatQ) : ℚ :=
  if q.den = 0 then 0 else (q.num : ℚ) / (q.den : ℚ)

lemma RatQ.toRat_mkNorm (n : Int) (d : Nat) :
    (RatQ.mkNorm n d).toRat = if d = 0 then 0 else (n : ℚ) / (d : ℚ) := by
  unfold RatQ.mkNorm RatQ.toRat
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [beq_iff_eq, hd, ↓reduceIte]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      set g := Nat.gcd n.natAbs d
      by_cases hg : g ≤ 1
      · simp [hg, hd]
      · simp only [hg, ↓reduceIte]
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)
        have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
        have hg_dvd_n : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd_div_ne : d / g ≠ 0 := by
          intro h0
          have := Nat.mul_div_cancel' hg_dvd_d
          rw [h0, mul_zero] at this; exact hd this.symm
        simp only [hd_div_ne, ↓reduceIte]
        have hn_eq : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
          exact_mod_cast Int.ediv_mul_cancel hg_dvd_n
        have hd_eq : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hg_dvd_d
        have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        have hd_div_neQ : ((d / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_div_ne
        have hd_neQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
        rw [div_eq_div_iff hd_div_neQ hd_neQ]
        calc ((n / (g : ℤ) : ℤ) : ℚ) * (d : ℚ)
            = ((n / (g : ℤ) : ℤ) : ℚ) * (((d / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hd_eq]
          _ = (((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)) * ((d / g : ℕ) : ℚ) := by ring
          _ = (n : ℚ) * ((d / g : ℕ) : ℚ) := by rw [hn_eq]

/-- Validity invariant for `RatQ`: denominator is nonzero. -/
def RatQ.Valid (q : RatQ) : Prop := q.den ≠ 0

lemma RatQ.valid_mkNorm (n : Int) (d : Nat) : (RatQ.mkNorm n d).Valid := by
  unfold RatQ.Valid RatQ.mkNorm
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [beq_iff_eq, hd, ↓reduceIte]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      set g := Nat.gcd n.natAbs d
      by_cases hg : g ≤ 1
      · simp [hg, hd]
      · simp only [hg, ↓reduceIte]
        intro h0
        have := Nat.mul_div_cancel' (Nat.gcd_dvd_right n.natAbs d)
        rw [h0, mul_zero] at this; exact hd this.symm

lemma RatQ.toRat_of_valid {q : RatQ} (hq : q.Valid) : q.toRat = (q.num : ℚ) / (q.den : ℚ) := by
  unfold RatQ.toRat; exact if_neg hq

lemma RatQ.valid_zero : RatQ.zero.Valid := by simp [RatQ.Valid, RatQ.zero]
lemma RatQ.valid_one : RatQ.one.Valid := by simp [RatQ.Valid, RatQ.one]
lemma RatQ.valid_ofInt (z : Int) : (RatQ.ofInt z).Valid := by simp [RatQ.Valid, RatQ.ofInt]
lemma RatQ.valid_ofNat (n : Nat) : (RatQ.ofNat n).Valid := by simp [RatQ.Valid, RatQ.ofNat]
lemma RatQ.valid_neg {q : RatQ} (hq : q.Valid) : q.neg.Valid := hq
lemma RatQ.valid_add (a b : RatQ) : (a.add b).Valid := RatQ.valid_mkNorm _ _
lemma RatQ.valid_sub (a b : RatQ) : (a.sub b).Valid := RatQ.valid_mkNorm _ _
lemma RatQ.valid_mul (a b : RatQ) : (a.mul b).Valid := RatQ.valid_mkNorm _ _
lemma RatQ.valid_inv (a : RatQ) : a.inv.Valid := by
  unfold RatQ.inv
  split_ifs
  · exact RatQ.valid_zero
  · exact RatQ.valid_mkNorm _ _
  · exact RatQ.valid_mkNorm _ _

lemma RatQ.toRat_zero : RatQ.zero.toRat = 0 := by simp [RatQ.toRat, RatQ.zero]
lemma RatQ.toRat_one : RatQ.one.toRat = 1 := by simp [RatQ.toRat, RatQ.one]
lemma RatQ.toRat_ofInt (z : Int) : (RatQ.ofInt z).toRat = (z : ℚ) := by
  simp [RatQ.toRat, RatQ.ofInt]
lemma RatQ.toRat_ofNat (n : Nat) : (RatQ.ofNat n).toRat = (n : ℚ) := by
  simp [RatQ.toRat, RatQ.ofNat]

lemma RatQ.toRat_neg (q : RatQ) : q.neg.toRat = -q.toRat := by
  unfold RatQ.toRat RatQ.neg
  split_ifs <;> simp [neg_div]

lemma RatQ.toRat_add {a b : RatQ} (ha : a.Valid) (hb : b.Valid) :
    (a.add b).toRat = a.toRat + b.toRat := by
  rw [RatQ.add, RatQ.toRat_mkNorm, RatQ.toRat_of_valid ha, RatQ.toRat_of_valid hb]
  have hab : a.den * b.den ≠ 0 := Nat.mul_ne_zero ha hb
  simp only [hab, ↓reduceIte]
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp

lemma RatQ.toRat_sub {a b : RatQ} (ha : a.Valid) (hb : b.Valid) :
    (a.sub b).toRat = a.toRat - b.toRat := by
  rw [RatQ.sub, RatQ.toRat_mkNorm, RatQ.toRat_of_valid ha, RatQ.toRat_of_valid hb]
  have hab : a.den * b.den ≠ 0 := Nat.mul_ne_zero ha hb
  simp only [hab, ↓reduceIte]
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp

lemma RatQ.toRat_mul {a b : RatQ} (ha : a.Valid) (hb : b.Valid) :
    (a.mul b).toRat = a.toRat * b.toRat := by
  rw [RatQ.mul, RatQ.toRat_mkNorm, RatQ.toRat_of_valid ha, RatQ.toRat_of_valid hb]
  have hab : a.den * b.den ≠ 0 := Nat.mul_ne_zero ha hb
  simp only [hab, ↓reduceIte]
  push_cast
  ring

lemma RatQ.toRat_inv {a : RatQ} (ha : a.Valid) : a.inv.toRat = (a.toRat)⁻¹ := by
  rw [RatQ.toRat_of_valid ha]
  unfold RatQ.inv
  by_cases h0 : a.num = 0
  · simp [h0, RatQ.toRat_zero]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    have hna : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    by_cases hpos : a.num > 0
    · simp only [hpos, ↓reduceIte, RatQ.toRat_mkNorm, hna]
      have hcast : (a.num.natAbs : ℚ) = (a.num : ℚ) := by
        have h1 : ((a.num.natAbs : ℤ) : ℚ) = (a.num : ℚ) :=
          congr_arg Int.cast (Int.natAbs_of_nonneg (le_of_lt hpos))
        simpa using h1
      rw [hcast, Int.cast_natCast, inv_div]
    · simp only [hpos, ↓reduceIte, RatQ.toRat_mkNorm, hna]
      have hneg : a.num < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      have hcast : (a.num.natAbs : ℚ) = -(a.num : ℚ) := by
        have h1 : ((a.num.natAbs : ℤ) : ℚ) = (-a.num : ℚ) :=
          congr_arg Int.cast (Int.ofNat_natAbs_of_nonpos (le_of_lt hneg))
        simpa using h1
      rw [hcast, Int.cast_neg, Int.cast_natCast, neg_div_neg_eq, inv_div]

lemma RatQ.isZero_iff {a : RatQ} (ha : a.Valid) : a.isZero = true ↔ a.toRat = 0 := by
  rw [RatQ.isZero, beq_iff_eq, RatQ.toRat_of_valid ha, div_eq_zero_iff]
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  simp [ha']

lemma RatQ.eq_iff {a b : RatQ} (ha : a.Valid) (hb : b.Valid) :
    a.eq b = true ↔ a.toRat = b.toRat := by
  rw [RatQ.eq, beq_iff_eq, RatQ.toRat_of_valid ha, RatQ.toRat_of_valid hb]
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [div_eq_div_iff ha' hb']
  exact_mod_cast Iff.rfl

/-! ## Section 2: `Poly RatQ` to `Polynomial ℚ` -/

/-- Every coefficient of `p : Poly RatQ` is a valid `RatQ`. -/
def PolyValid (p : Poly RatQ) : Prop := ∀ c ∈ p, c.Valid

/-- Interpret a `Poly RatQ` as a Mathlib polynomial in `ℚ[X]`. -/
noncomputable def polyToQ : Poly RatQ → ℚ[X]
  | [] => 0
  | a :: rest => Polynomial.C a.toRat + Polynomial.X * polyToQ rest

lemma polyToQ_nil : polyToQ [] = 0 := rfl

lemma polyToQ_cons (a : RatQ) (rest : Poly RatQ) :
    polyToQ (a :: rest) = Polynomial.C a.toRat + Polynomial.X * polyToQ rest := rfl

lemma polyToQ_coeff (p : Poly RatQ) (k : ℕ) :
    (polyToQ p).coeff k = (polyCoeff ratField p k).toRat := by
  induction p generalizing k with
  | nil => simp [polyToQ, polyCoeff, ratField, RatQ.toRat_zero]
  | cons a rest ih =>
    cases k with
    | zero => simp [polyToQ, polyCoeff]
    | succ k => simp [polyToQ, polyCoeff, ih]

lemma polyValid_trim {p : Poly RatQ} (hp : PolyValid p) :
    PolyValid (polyTrim ratField p) := by
  induction p with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    simp only [polyTrim]
    split_ifs
    · intro c hc; cases hc
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hp c (List.mem_cons_self ..)
      · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) c hc'

lemma polyToQ_trim {p : Poly RatQ} (hp : PolyValid p) :
    polyToQ (polyTrim ratField p) = polyToQ p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.Valid := hp a (List.mem_cons_self ..)
    have hrest : PolyValid rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [polyTrim]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have h1 : polyToQ rest = 0 := by rw [← ih hrest, h.1]; rfl
      have h2 : a.toRat = 0 := (RatQ.isZero_iff ha).mp h.2
      simp [polyToQ, h1, h2]
    · simp [polyToQ, ih hrest]

lemma polyTrim_idem (p : Poly RatQ) :
    polyTrim ratField (polyTrim ratField p) = polyTrim ratField p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [polyTrim]
    split_ifs with h
    · rfl
    · simp only [polyTrim, ih]
      exact if_neg h

lemma polyTrim_getLast_ne_zero {p : Poly RatQ} (hp : PolyValid p)
    (hne : polyTrim ratField p ≠ []) :
    (polyLC ratField (polyTrim ratField p)).toRat ≠ 0 := by
  have haux : ∀ (l : Poly RatQ), PolyValid l → polyTrim ratField l ≠ [] →
      ∀ c, (polyTrim ratField l).getLast? = some c → c.toRat ≠ 0 := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons a rest ih =>
      intro hl hne' c hc
      have ha : a.Valid := hl a (List.mem_cons_self ..)
      have hrest : PolyValid rest := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [polyTrim] at hne' hc ⊢
      split_ifs at hne' hc with h
      · exact absurd rfl hne'
      · cases hr : polyTrim ratField rest with
        | nil =>
          rw [hr] at hc h
          simp only [List.getLast?_singleton, Option.some.injEq] at hc
          subst hc
          simp only [List.isEmpty_nil, Bool.true_and, Bool.not_eq_true] at h
          intro h0
          have htrue : a.isZero = true := (RatQ.isZero_iff ha).mpr h0
          have hfalse : a.isZero = false := h
          rw [htrue] at hfalse; exact Bool.noConfusion hfalse
        | cons b bs =>
          rw [hr] at hc
          have hc' : (b :: bs).getLast? = some c := by simpa using hc
          exact ih hrest (by rw [hr]; simp) c (by rw [hr]; exact hc')
  unfold polyLC
  rw [polyTrim_idem p]
  cases hlast : (polyTrim ratField p).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  | some c => exact haux p hp hne c hlast

private lemma drop_len_sub_one_eq_getLast? {α : Type*} (q : List α) (hne : q ≠ []) :
    (match q.drop (q.length - 1) with | a :: _ => some a | [] => none) = q.getLast? := by
  induction q with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      have h1 : (a :: b :: bs).length - 1 = (b :: bs).length - 1 + 1 := by simp
      rw [h1, List.drop_succ_cons, ih (by simp), List.getLast?_cons_cons]

lemma polyToQ_eq_zero_iff {p : Poly RatQ} (hp : PolyValid p) :
    polyToQ p = 0 ↔ polyTrim ratField p = [] := by
  constructor
  · intro h0
    by_contra hne
    have hlc := polyTrim_getLast_ne_zero hp hne
    have hcoeff : (polyToQ (polyTrim ratField p)).coeff ((polyTrim ratField p).length - 1) =
        (polyLC ratField (polyTrim ratField p)).toRat := by
      rw [polyToQ_coeff]
      congr 1
      unfold polyLC polyCoeff
      rw [polyTrim_idem p]
      have hdrop := drop_len_sub_one_eq_getLast? (polyTrim ratField p) hne
      cases h1 : (polyTrim ratField p).drop ((polyTrim ratField p).length - 1) <;>
        rw [h1] at hdrop <;> rw [← hdrop]
    rw [polyToQ_trim hp, h0, Polynomial.coeff_zero] at hcoeff
    exact hlc hcoeff.symm
  · intro h
    rw [← polyToQ_trim hp, h]; rfl

lemma polyToQ_natDegree {p : Poly RatQ} (hp : PolyValid p) :
    (polyToQ p).natDegree = polyDeg ratField p := by
  unfold polyDeg
  by_cases hne : polyTrim ratField p = []
  · rw [hne]; simp [(polyToQ_eq_zero_iff hp).mpr hne]
  · simp only [List.isEmpty_iff, hne, ↓reduceIte]
    have hlc := polyTrim_getLast_ne_zero hp hne
    have hlen : 0 < (polyTrim ratField p).length := List.length_pos_of_ne_nil hne
    rw [← polyToQ_trim hp]
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [polyToQ_coeff]
      have hdrop : (polyTrim ratField p).drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
      unfold polyCoeff; rw [hdrop]; exact RatQ.toRat_zero
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [polyToQ_coeff]
      have heq : polyCoeff ratField (polyTrim ratField p) ((polyTrim ratField p).length - 1) =
          polyLC ratField (polyTrim ratField p) := by
        unfold polyLC polyCoeff; rw [polyTrim_idem p]
        have hdrop := drop_len_sub_one_eq_getLast? (polyTrim ratField p) hne
        cases h1 : (polyTrim ratField p).drop ((polyTrim ratField p).length - 1) <;>
          rw [h1] at hdrop <;> rw [← hdrop]
      rw [heq]; exact hlc

lemma polyToQ_addRaw {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    polyToQ (polyAddRaw ratField p q) = polyToQ p + polyToQ q := by
  induction p generalizing q with
  | nil => simp [polyAddRaw, polyToQ]
  | cons a rest ih =>
    cases q with
    | nil => simp [polyAddRaw, polyToQ]
    | cons b rest' =>
      simp only [polyAddRaw, polyToQ]
      change Polynomial.C (a.add b).toRat + Polynomial.X * polyToQ (polyAddRaw ratField rest rest') = _
      rw [RatQ.toRat_add (hp a (List.mem_cons_self ..)) (hq b (List.mem_cons_self ..)),
        ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)), map_add]
      ring

lemma polyValid_addRaw {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    PolyValid (polyAddRaw ratField p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a rest ih =>
    cases q with
    | nil => exact hp
    | cons b rest' =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact RatQ.valid_add a b
      · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)) c hc'

lemma polyValid_add {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    PolyValid (polyAdd ratField p q) :=
  polyValid_trim (polyValid_addRaw hp hq)

lemma polyToQ_add {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    polyToQ (polyAdd ratField p q) = polyToQ p + polyToQ q := by
  rw [polyAdd, polyToQ_trim (polyValid_addRaw hp hq), polyToQ_addRaw hp hq]

lemma polyValid_neg {p : Poly RatQ} (hp : PolyValid p) :
    PolyValid (polyNeg ratField p) := by
  refine polyValid_trim fun c hc => ?_
  rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
  exact RatQ.valid_neg (hp x hx)

lemma polyToQ_neg {p : Poly RatQ} (hp : PolyValid p) :
    polyToQ (polyNeg ratField p) = -polyToQ p := by
  have hraw : ∀ l : Poly RatQ, polyToQ (l.map RatQ.neg) = -polyToQ l := by
    intro l; induction l with
    | nil => simp [polyToQ]
    | cons a rest ih => simp [polyToQ, RatQ.toRat_neg, ih]; ring
  rw [polyNeg, polyToQ_trim (fun c hc => by
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact RatQ.valid_neg (hp x hx))]
  exact hraw p

lemma polyValid_sub {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    PolyValid (polySub ratField p q) :=
  polyValid_add hp (polyValid_neg hq)

lemma polyToQ_sub {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    polyToQ (polySub ratField p q) = polyToQ p - polyToQ q := by
  rw [polySub, polyToQ_add hp (polyValid_neg hq), polyToQ_neg hq, sub_eq_add_neg]

lemma polyValid_mulRaw {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    PolyValid (polyMulRaw ratField p q) := by
  induction p with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    refine polyValid_addRaw (fun c hc => ?_) (fun c hc => ?_)
    · rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact RatQ.valid_mul a x
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact RatQ.valid_zero
      · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) c hc'

lemma polyToQ_mulRaw {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    polyToQ (polyMulRaw ratField p q) = polyToQ p * polyToQ q := by
  have hmap : ∀ (a : RatQ) (l : Poly RatQ), a.Valid → PolyValid l →
      polyToQ (l.map a.mul) = Polynomial.C a.toRat * polyToQ l := by
    intro a l ha hl; induction l with
    | nil => simp [polyToQ]
    | cons b rest ih =>
      simp only [List.map_cons, polyToQ, RatQ.toRat_mul ha (hl b (List.mem_cons_self ..)),
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), map_mul]
      ring
  induction p with
  | nil => simp [polyMulRaw, polyToQ]
  | cons a rest ih =>
    have ha : a.Valid := hp a (List.mem_cons_self ..)
    have hrest : PolyValid rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [polyMulRaw]
    have h1 : PolyValid (q.map (ratField.mul a)) := fun c hc => by
      rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact RatQ.valid_mul a x
    have h2 : PolyValid (ratField.zero :: polyMulRaw ratField rest q) := fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact RatQ.valid_zero
      · exact polyValid_mulRaw hrest hq c hc'
    rw [polyToQ_addRaw h1 h2]
    change polyToQ (q.map a.mul) + polyToQ (RatQ.zero :: polyMulRaw ratField rest q) = _
    rw [hmap a q ha hq, polyToQ_cons, RatQ.toRat_zero, map_zero, zero_add, ih hrest, polyToQ_cons]
    ring

lemma polyValid_mul {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    PolyValid (polyMul ratField p q) :=
  polyValid_trim (polyValid_mulRaw hp hq)

lemma polyToQ_mul {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    polyToQ (polyMul ratField p q) = polyToQ p * polyToQ q := by
  rw [polyMul, polyToQ_trim (polyValid_mulRaw hp hq), polyToQ_mulRaw hp hq]

lemma polyToQ_eval {p : Poly RatQ} (hp : PolyValid p) {x : RatQ} (hx : x.Valid) :
    (polyEval ratField p x).toRat = (polyToQ p).eval x.toRat ∧ (polyEval ratField p x).Valid := by
  induction p with
  | nil => simp [polyEval, polyToQ, ratField, RatQ.toRat_zero, RatQ.valid_zero]
  | cons a rest ih =>
    have ⟨hval, hv⟩ := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
    have ha : a.Valid := hp a (List.mem_cons_self ..)
    simp only [polyEval, List.foldr_cons]
    change (a.add (x.mul (polyEval ratField rest x))).toRat = _ ∧ (a.add (x.mul (polyEval ratField rest x))).Valid
    refine ⟨?_, RatQ.valid_add _ _⟩
    rw [RatQ.toRat_add ha (RatQ.valid_mul _ _), RatQ.toRat_mul hx hv, hval,
      polyToQ_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

lemma polyValid_scale {c : RatQ} {p : Poly RatQ} (hp : PolyValid p) :
    PolyValid (polyScale ratField c p) := by
  unfold polyScale
  split_ifs
  · intro x hx; cases hx
  · refine polyValid_trim fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact RatQ.valid_mul c a

lemma polyToQ_scale {c : RatQ} {p : Poly RatQ} (hc : c.Valid) (hp : PolyValid p) :
    polyToQ (polyScale ratField c p) = Polynomial.C c.toRat * polyToQ p := by
  have hraw : ∀ l : Poly RatQ, PolyValid l →
      polyToQ (l.map (ratField.mul c)) = Polynomial.C c.toRat * polyToQ l := by
    intro l hl; induction l with
    | nil => simp [polyToQ]
    | cons a rest ih =>
      simp only [List.map_cons, polyToQ]
      change Polynomial.C (c.mul a).toRat + Polynomial.X * polyToQ (rest.map (ratField.mul c)) = _
      rw [RatQ.toRat_mul hc (hl a (List.mem_cons_self ..)),
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), map_mul]
      ring
  unfold polyScale
  split_ifs with h
  · have h0 : c.toRat = 0 := (RatQ.isZero_iff hc).mp h
    simp [polyToQ, h0]
  · rw [polyToQ_trim (fun x hx => by
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact RatQ.valid_mul c a)]
    exact hraw p hp

lemma polyValid_shift {k : ℕ} {p : Poly RatQ} (hp : PolyValid p) :
    PolyValid (polyShift ratField k p) := by
  unfold polyShift
  split_ifs
  · intro x hx; cases hx
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rw [List.mem_replicate] at h1; rw [h1.2]; exact RatQ.valid_zero
    · exact hp x h2

lemma polyToQ_shift {k : ℕ} {p : Poly RatQ} (hp : PolyValid p) :
    polyToQ (polyShift ratField k p) = Polynomial.X ^ k * polyToQ p := by
  have happ : ∀ (m : ℕ) (l : Poly RatQ),
      polyToQ (List.replicate m ratField.zero ++ l) = Polynomial.X ^ m * polyToQ l := by
    intro m l; induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, polyToQ_cons]
      change Polynomial.C RatQ.zero.toRat + Polynomial.X * polyToQ (List.replicate m ratField.zero ++ l) = _
      rw [RatQ.toRat_zero, map_zero, zero_add, ih, pow_succ']; ring
  unfold polyShift
  split_ifs with h
  · unfold polyIsZero at h
    have h0 : polyToQ p = 0 := (polyToQ_eq_zero_iff hp).mpr (List.isEmpty_iff.mp h)
    simp [polyToQ, h0]
  · exact happ k p

lemma polyValid_lc {p : Poly RatQ} (hp : PolyValid p) : (polyLC ratField p).Valid := by
  unfold polyLC
  cases h : (polyTrim ratField p).getLast? with
  | none => exact RatQ.valid_zero
  | some c => exact polyValid_trim hp c (List.mem_of_getLast? h)

lemma polyToQ_lc {p : Poly RatQ} (hp : PolyValid p) :
    (polyLC ratField p).toRat = (polyToQ p).leadingCoeff := by
  by_cases hne : polyTrim ratField p = []
  · have h0 : polyToQ p = 0 := (polyToQ_eq_zero_iff hp).mpr hne
    rw [h0, Polynomial.leadingCoeff_zero]
    unfold polyLC; rw [hne]; exact RatQ.toRat_zero
  · rw [Polynomial.leadingCoeff, polyToQ_natDegree hp, ← polyToQ_trim hp, polyToQ_coeff]
    congr 1
    unfold polyDeg polyLC polyCoeff
    simp only [List.isEmpty_iff, hne, ↓reduceIte]
    have hdrop := drop_len_sub_one_eq_getLast? (polyTrim ratField p) hne
    cases h1 : (polyTrim ratField p).drop ((polyTrim ratField p).length - 1) <;>
      rw [h1] at hdrop <;> rw [← hdrop]

lemma polyValid_monic {p : Poly RatQ} (hp : PolyValid p) :
    PolyValid (polyMonic ratField p) := by
  unfold polyMonic
  dsimp only
  split_ifs
  · intro x hx; cases hx
  · exact polyValid_scale (polyValid_trim hp)

lemma polyToQ_monic {p : Poly RatQ} (hp : PolyValid p) (hne : polyToQ p ≠ 0) :
    polyToQ (polyMonic ratField p) = Polynomial.C (polyToQ p).leadingCoeff⁻¹ * polyToQ p ∧
    (polyToQ (polyMonic ratField p)).Monic := by
  have htr : polyTrim ratField p ≠ [] := fun h => hne ((polyToQ_eq_zero_iff hp).mpr h)
  have hlc_v : (polyLC ratField (polyTrim ratField p)).Valid := polyValid_lc (polyValid_trim hp)
  have hlc_eq : (polyLC ratField (polyTrim ratField p)).toRat = (polyToQ p).leadingCoeff := by
    rw [polyToQ_lc (polyValid_trim hp), polyToQ_trim hp]
  unfold polyMonic
  simp only [List.isEmpty_iff, htr, ↓reduceIte]
  have heq : polyToQ (polyScale ratField (ratField.inv (polyLC ratField (polyTrim ratField p)))
      (polyTrim ratField p)) = Polynomial.C (polyToQ p).leadingCoeff⁻¹ * polyToQ p := by
    have hinv_v : (ratField.inv (polyLC ratField (polyTrim ratField p))).Valid := RatQ.valid_inv _
    rw [polyToQ_scale hinv_v (polyValid_trim hp), polyToQ_trim hp]
    change Polynomial.C (polyLC ratField (polyTrim ratField p)).inv.toRat * polyToQ p = _
    rw [RatQ.toRat_inv hlc_v, hlc_eq]
  refine ⟨heq, ?_⟩
  rw [heq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne)]

lemma polyDivModFuel_spec (b : Poly RatQ) (hb : PolyValid b) (hb_tr : polyTrim ratField b = b)
    (hb_ne : b ≠ []) (fuel : ℕ) :
    ∀ (q r : Poly RatQ), PolyValid q → PolyValid r →
      (polyTrim ratField r).length ≤ fuel →
      let res := polyDivModFuel ratField b (b.length - 1) (ratField.inv (polyLC ratField b)) fuel q r
      PolyValid res.1 ∧ PolyValid res.2 ∧
      polyToQ res.1 * polyToQ b + polyToQ res.2 = polyToQ q * polyToQ b + polyToQ r ∧
      (polyToQ res.2 = 0 ∨ (polyToQ res.2).natDegree < (polyToQ b).natDegree) := by
  have hb_nz : polyToQ b ≠ 0 := fun h0 => hb_ne (hb_tr ▸ (polyToQ_eq_zero_iff hb).mp h0)
  have hdb : (polyToQ b).natDegree = b.length - 1 := by
    rw [polyToQ_natDegree hb]; unfold polyDeg; rw [hb_tr]; simp [hb_ne]
  have hinv_v : (ratField.inv (polyLC ratField b)).Valid := RatQ.valid_inv _
  have hinv_eq : (ratField.inv (polyLC ratField b)).toRat = (polyToQ b).leadingCoeff⁻¹ := by
    change (polyLC ratField b).inv.toRat = _
    rw [RatQ.toRat_inv (polyValid_lc hb), polyToQ_lc hb]
  induction fuel with
  | zero =>
    intro q r hq hr hlen
    have hr0 : polyTrim ratField r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simp only [polyDivModFuel]
    refine ⟨polyValid_trim hq, polyValid_trim hr, by rw [polyToQ_trim hq, polyToQ_trim hr],
      Or.inl (by rw [polyToQ_trim hr, (polyToQ_eq_zero_iff hr).mpr hr0])⟩
  | succ fuel ih =>
    intro q r hq hr hlen
    simp only [polyDivModFuel]
    set rt := polyTrim ratField r
    have hrt_v : PolyValid rt := polyValid_trim hr
    have hrt_tr : polyTrim ratField rt = rt := polyTrim_idem r
    by_cases hrt_empty : rt.isEmpty = true
    · have hrt_nil : rt = [] := List.isEmpty_iff.mp hrt_empty
      simp only [hrt_empty, ↓reduceIte]
      refine ⟨polyValid_trim hq, (fun _ h => by cases h), ?_, Or.inl rfl⟩
      rw [polyToQ_trim hq, polyToQ_nil, add_zero, ← polyToQ_trim hr]
      change polyToQ q * polyToQ b = polyToQ q * polyToQ b + polyToQ rt
      rw [hrt_nil, polyToQ_nil, add_zero]
    · have hrt_ne : rt ≠ [] := fun h => hrt_empty (List.isEmpty_iff.mpr h)
      simp only [hrt_empty, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : rt.length - 1 < b.length - 1
      · simp only [hlt, ↓reduceIte]
        refine ⟨polyValid_trim hq, hrt_v, by rw [polyToQ_trim hq, polyToQ_trim hr], Or.inr ?_⟩
        rw [hdb, polyToQ_natDegree hrt_v]; unfold polyDeg; rw [hrt_tr]; simp [hrt_ne, hlt]
      · simp only [hlt, ↓reduceIte]
        set coeff := ratField.mul (polyLC ratField rt) (ratField.inv (polyLC ratField b))
        set shift := rt.length - 1 - (b.length - 1)
        set term := polyShift ratField shift [coeff]
        set q' := polyAdd ratField q term
        set r' := polySub ratField rt (polyShift ratField shift (polyScale ratField coeff b))
        have hcoeff_v : coeff.Valid := RatQ.valid_mul _ _
        have hterm_v : PolyValid term := polyValid_shift fun x hx => by
          rw [List.mem_singleton] at hx; exact hx ▸ hcoeff_v
        have hq'_v : PolyValid q' := polyValid_add hq hterm_v
        have hr'_v : PolyValid r' := polyValid_sub hrt_v (polyValid_shift (polyValid_scale hb))
        have hcoeff_eq : coeff.toRat = (polyToQ rt).leadingCoeff * (polyToQ b).leadingCoeff⁻¹ := by
          change ((polyLC ratField rt).mul (polyLC ratField b).inv).toRat = _
          rw [RatQ.toRat_mul (polyValid_lc hrt_v) (RatQ.valid_inv _), polyToQ_lc hrt_v,
            RatQ.toRat_inv (polyValid_lc hb), polyToQ_lc hb]
        have hr'_eq : polyToQ r' = polyToQ rt - Polynomial.X ^ shift * (Polynomial.C coeff.toRat * polyToQ b) := by
          rw [polyToQ_sub hrt_v (polyValid_shift (polyValid_scale hb)),
            polyToQ_shift (polyValid_scale hb), polyToQ_scale hcoeff_v hb]
        have hq'_eq : polyToQ q' = polyToQ q + Polynomial.X ^ shift * Polynomial.C coeff.toRat := by
          rw [polyToQ_add hq hterm_v, polyToQ_shift (fun x hx => by rw [List.mem_singleton] at hx; exact hx ▸ hcoeff_v)]
          simp [polyToQ]
        have hinv_eq_poly : polyToQ q' * polyToQ b + polyToQ r' = polyToQ q * polyToQ b + polyToQ r := by
          rw [hq'_eq, hr'_eq, polyToQ_trim hr]; ring
        -- Show `(polyTrim ratField r').length ≤ fuel` (since leading term of `rt` cancels!):
        have hr'_len : (polyTrim ratField r').length ≤ fuel := by
          by_cases hr'0 : polyTrim ratField r' = []
          · rw [hr'0]; simp
          · have hr'_nz : polyToQ r' ≠ 0 := fun h0 => hr'0 ((polyToQ_eq_zero_iff hr'_v).mp h0)
            have hdeg_lt : (polyToQ r').natDegree < rt.length - 1 := by
              have hdr : (polyToQ rt).natDegree = rt.length - 1 := by
                rw [polyToQ_natDegree hrt_v]; unfold polyDeg; rw [hrt_tr]; simp [hrt_ne]
              have hsub_deg : (Polynomial.X ^ shift * (Polynomial.C coeff.toRat * polyToQ b)).natDegree ≤ rt.length - 1 := by
                refine le_trans Polynomial.natDegree_mul_le ?_
                rw [Polynomial.natDegree_X_pow]
                have h2 : (Polynomial.C coeff.toRat * polyToQ b).natDegree ≤ b.length - 1 := by
                  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_; omega
                omega
              have hle : (polyToQ r').natDegree ≤ rt.length - 1 := by
                rw [hr'_eq]; exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) hsub_deg)
              refine lt_of_le_of_ne hle ?_
              intro heq_deg
              have hlc_r' : (polyToQ r').coeff (rt.length - 1) ≠ 0 := by
                rw [← heq_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hr'_nz
              apply hlc_r'
              rw [hr'_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
                if_pos (by omega : shift ≤ rt.length - 1),
                show rt.length - 1 - shift = b.length - 1 by omega,
                Polynomial.coeff_C_mul, ← hdb, ← Polynomial.leadingCoeff, ← hdr,
                ← Polynomial.leadingCoeff, hcoeff_eq, mul_assoc,
                inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb_nz), mul_one, sub_self]
            have hr'_deg : (polyToQ r').natDegree = (polyTrim ratField r').length - 1 := by
              rw [polyToQ_natDegree hr'_v]; unfold polyDeg; simp [hr'0]
            have hlen_pos : 0 < (polyTrim ratField r').length := List.length_pos_of_ne_nil hr'0
            omega
        obtain ⟨hv1, hv2, heq, hrem⟩ := ih q' r' hq'_v hr'_v hr'_len
        exact ⟨hv1, hv2, heq.trans hinv_eq_poly, hrem⟩

lemma polyDivMod_spec {a b : Poly RatQ} (ha : PolyValid a) (hb : PolyValid b) (hb_nz : polyToQ b ≠ 0) :
    let res := polyDivMod ratField a b
    PolyValid res.1 ∧ PolyValid res.2 ∧
    polyToQ res.1 * polyToQ b + polyToQ res.2 = polyToQ a ∧
    (polyToQ res.2 = 0 ∨ (polyToQ res.2).natDegree < (polyToQ b).natDegree) := by
  unfold polyDivMod
  set bt := polyTrim ratField b
  have hbt_ne : bt ≠ [] := fun h => hb_nz ((polyToQ_eq_zero_iff hb).mpr h)
  have hbt_empty : bt.isEmpty = false := by
    cases h : bt with | nil => exact absurd h hbt_ne | cons _ _ => rfl
  simp only [hbt_empty, Bool.false_eq_true, ↓reduceIte]
  have hspec := polyDivModFuel_spec bt (polyValid_trim hb) (polyTrim_idem b) hbt_ne
    ((polyTrim ratField a).length + 1) [] (polyTrim ratField a)
    (fun _ h => by cases h) (polyValid_trim ha) (by rw [polyTrim_idem]; omega)
  rcases hspec with ⟨hv1, hv2, heq, hrem⟩
  rw [polyToQ_trim hb, polyToQ_nil, zero_mul, zero_add, polyToQ_trim ha] at heq
  rw [polyToQ_trim hb] at hrem
  exact ⟨hv1, hv2, heq, hrem⟩

lemma polyValid_deriv {p : Poly RatQ} (hp : PolyValid p) : PolyValid (polyDeriv ratField p) := by
  have haux : ∀ (idx : ℕ) (l : Poly RatQ), PolyValid (polyDerivAux ratField idx l) := by
    intro idx l; induction l generalizing idx with
    | nil => intro c hc; cases hc
    | cons a rest ih =>
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · exact RatQ.valid_mul _ _
      · exact ih (idx + 1) c hc'
  cases p with
  | nil => intro c hc; cases hc
  | cons _ rest => exact polyValid_trim (haux 1 rest)

lemma polyToQ_deriv {p : Poly RatQ} (hp : PolyValid p) :
    polyToQ (polyDeriv ratField p) = Polynomial.derivative (polyToQ p) := by
  have hofNat : ∀ n : ℕ, (ratField.ofNat n).toRat = (n : ℚ) ∧ (ratField.ofNat n).Valid := by
    intro n; induction n with
    | zero => exact ⟨RatQ.toRat_zero, RatQ.valid_zero⟩
    | succ n ih =>
      change ((ratField.ofNat n).add RatQ.one).toRat = _ ∧ ((ratField.ofNat n).add RatQ.one).Valid
      refine ⟨?_, RatQ.valid_add _ _⟩
      rw [RatQ.toRat_add ih.2 RatQ.valid_one, ih.1, RatQ.toRat_one]; push_cast; rfl
  have haux : ∀ (idx : ℕ) (l : Poly RatQ), PolyValid l →
      ∀ k : ℕ, (polyToQ (polyDerivAux ratField idx l)).coeff k =
        ((k + idx : ℕ) : ℚ) * (polyToQ l).coeff k := by
    intro idx l hl; induction l generalizing idx with
    | nil => intro k; simp [polyDerivAux, polyToQ]
    | cons a rest ih =>
      intro k
      cases k with
      | zero =>
        simp only [polyDerivAux, polyToQ_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero, zero_add]
        change ((ratField.ofNat idx).mul a).toRat = _
        rw [RatQ.toRat_mul (hofNat idx).2 (hl a (List.mem_cons_self ..)), (hofNat idx).1]
      | succ k =>
        simp only [polyDerivAux, polyToQ_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          zero_add, Polynomial.coeff_X_mul]
        rw [ih (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) k]
        congr 1; push_cast; ring
  cases p with
  | nil => simp [polyDeriv, polyToQ]
  | cons a rest =>
    have hrest : PolyValid rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hval : PolyValid (polyDerivAux ratField 1 rest) := by
      have : ∀ (idx : ℕ) (l : Poly RatQ), PolyValid (polyDerivAux ratField idx l) := by
        intro idx l; induction l generalizing idx with
        | nil => intro c hc; cases hc
        | cons b bs ih =>
          intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · exact RatQ.valid_mul _ _
          · exact ih (idx + 1) c hc'
      exact this 1 rest
    rw [polyDeriv, polyToQ_trim hval]
    apply Polynomial.ext; intro k
    rw [haux 1 rest hrest k, Polynomial.coeff_derivative, polyToQ_cons,
      Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
    push_cast; ring

lemma polyDiv_spec {a b : Poly RatQ} (ha : PolyValid a) (hb : PolyValid b) (hb_nz : polyToQ b ≠ 0) :
    PolyValid (polyDiv ratField a b) ∧ PolyValid (polyMod ratField a b) ∧
    polyToQ (polyDiv ratField a b) * polyToQ b + polyToQ (polyMod ratField a b) = polyToQ a ∧
    (polyToQ (polyMod ratField a b) = 0 ∨
      (polyToQ (polyMod ratField a b)).natDegree < (polyToQ b).natDegree) :=
  polyDivMod_spec ha hb hb_nz

lemma polyGcdFuel_spec (fuel : ℕ) :
    ∀ (a b : Poly RatQ), PolyValid a → PolyValid b →
      (polyTrim ratField b).length ≤ fuel →
      let g := polyGcdFuel ratField fuel a b
      PolyValid g ∧
      (polyToQ g ∣ polyToQ a ∧ polyToQ g ∣ polyToQ b) ∧
      (∀ d : ℚ[X], d ∣ polyToQ a → d ∣ polyToQ b → d ∣ polyToQ g) ∧
      (polyToQ a ≠ 0 ∨ polyToQ b ≠ 0 → (polyToQ g).Monic) := by
  induction fuel with
  | zero =>
    intro a b ha hb hlen
    have hb0 : polyTrim ratField b = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    have hb_eq0 : polyToQ b = 0 := (polyToQ_eq_zero_iff hb).mpr hb0
    simp only [polyGcdFuel]
    by_cases ha0 : polyToQ a = 0
    · have ha_nil : polyTrim ratField a = [] := (polyToQ_eq_zero_iff ha).mp ha0
      have hm0 : polyToQ (polyMonic ratField a) = 0 := by
        unfold polyMonic; simp [ha_nil, polyToQ]
      refine ⟨polyValid_monic ha, ⟨by rw [ha0]; exact dvd_zero _, by rw [hb_eq0]; exact dvd_zero _⟩,
        fun d _ _ => by rw [hm0]; exact dvd_zero _, fun h => by rcases h with h | h <;> contradiction⟩
    · obtain ⟨hm_eq, hm_mon⟩ := polyToQ_monic ha ha0
      refine ⟨polyValid_monic ha, ⟨?_, by rw [hb_eq0]; exact dvd_zero _⟩, fun d hda _ => ?_, fun _ => hm_mon⟩
      · refine ⟨Polynomial.C (polyToQ a).leadingCoeff, ?_⟩
        rw [hm_eq, mul_comm, ← mul_assoc, ← Polynomial.C_mul,
          mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), map_one, one_mul]
      · rw [hm_eq]; exact dvd_mul_of_dvd_right hda _
  | succ fuel ih =>
    intro a b ha hb hlen
    simp only [polyGcdFuel]
    set bt := polyTrim ratField b
    by_cases hbt : bt.isEmpty = true
    · have hb_nil : bt = [] := List.isEmpty_iff.mp hbt
      have hb_eq0 : polyToQ b = 0 := (polyToQ_eq_zero_iff hb).mpr hb_nil
      simp only [hbt, ↓reduceIte]
      by_cases ha0 : polyToQ a = 0
      · have ha_nil : polyTrim ratField a = [] := (polyToQ_eq_zero_iff ha).mp ha0
        have hm0 : polyToQ (polyMonic ratField a) = 0 := by
          unfold polyMonic; simp [ha_nil, polyToQ]
        refine ⟨polyValid_monic ha, ⟨by rw [ha0]; exact dvd_zero _, by rw [hb_eq0]; exact dvd_zero _⟩,
          fun d _ _ => by rw [hm0]; exact dvd_zero _, fun h => by rcases h with h | h <;> contradiction⟩
      · obtain ⟨hm_eq, hm_mon⟩ := polyToQ_monic ha ha0
        refine ⟨polyValid_monic ha, ⟨?_, by rw [hb_eq0]; exact dvd_zero _⟩, fun d hda _ => ?_, fun _ => hm_mon⟩
        · refine ⟨Polynomial.C (polyToQ a).leadingCoeff, ?_⟩
          rw [hm_eq, mul_comm, ← mul_assoc, ← Polynomial.C_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), map_one, one_mul]
        · rw [hm_eq]; exact dvd_mul_of_dvd_right hda _
    · have hbt_ne : bt ≠ [] := fun h => hbt (List.isEmpty_iff.mpr h)
      have hbt_v : PolyValid bt := polyValid_trim hb
      have hbt_nz : polyToQ bt ≠ 0 := by
        intro h0; apply hbt_ne
        have h1 := (polyToQ_eq_zero_iff hbt_v).mp h0
        rwa [polyTrim_idem b] at h1
      simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, hr_v, hdiv_eq, hr_deg⟩ := polyDiv_spec ha hbt_v hbt_nz
      have hr_len : (polyTrim ratField (polyMod ratField a bt)).length ≤ fuel := by
        rcases hr_deg with hr0 | hlt
        · rw [(polyToQ_eq_zero_iff hr_v).mp hr0]; simp
        · by_cases hnil : polyTrim ratField (polyMod ratField a bt) = []
          · rw [hnil]; simp
          · have h1 : (polyToQ (polyMod ratField a bt)).natDegree =
                (polyTrim ratField (polyMod ratField a bt)).length - 1 := by
              rw [polyToQ_natDegree hr_v]; unfold polyDeg; simp [hnil]
            have h2 : (polyToQ bt).natDegree = bt.length - 1 := by
              rw [polyToQ_natDegree hbt_v]; unfold polyDeg; rw [polyTrim_idem b]
              change (if bt.isEmpty then 0 else bt.length - 1) = bt.length - 1
              simp [hbt_ne]
            have hpos : 0 < (polyTrim ratField (polyMod ratField a bt)).length :=
              List.length_pos_of_ne_nil hnil
            omega
      obtain ⟨hg_v, ⟨hg_bt, hg_r⟩, hg_univ, hg_mon⟩ := ih bt (polyMod ratField a bt) hbt_v hr_v hr_len
      have hbt_eq : polyToQ bt = polyToQ b := polyToQ_trim hb
      rw [hbt_eq] at hg_bt hdiv_eq hbt_nz hg_univ hg_mon
      refine ⟨hg_v, ⟨?_, hg_bt⟩, fun d hda hdb => ?_, fun _ => hg_mon (Or.inl hbt_nz)⟩
      · rw [← hdiv_eq]; exact dvd_add (dvd_mul_of_dvd_right hg_bt _) hg_r
      · refine hg_univ d hdb ?_
        have hreq : polyToQ (polyMod ratField a bt) = polyToQ a - polyToQ (polyDiv ratField a bt) * polyToQ b := by
          linear_combination hdiv_eq
        rw [hreq]; exact dvd_sub hda (dvd_mul_of_dvd_right hdb _)

lemma polyGcd_spec {a b : Poly RatQ} (ha : PolyValid a) (hb : PolyValid b) :
    let g := polyGcd ratField a b
    PolyValid g ∧
    (polyToQ g ∣ polyToQ a ∧ polyToQ g ∣ polyToQ b) ∧
    (∀ d : ℚ[X], d ∣ polyToQ a → d ∣ polyToQ b → d ∣ polyToQ g) ∧
    (polyToQ a ≠ 0 ∨ polyToQ b ≠ 0 → (polyToQ g).Monic) := by
  unfold polyGcd
  have h := polyGcdFuel_spec ((polyTrim ratField b).length + 1) (polyTrim ratField a)
    (polyTrim ratField b) (polyValid_trim ha) (polyValid_trim hb) (by rw [polyTrim_idem]; omega)
  rwa [polyToQ_trim ha, polyToQ_trim hb] at h

lemma polyValid_comp {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    PolyValid (polyComp ratField p q) := by
  induction p with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    simp only [polyComp, List.foldr_cons]
    refine polyValid_add ?_ (polyValid_mul hq (ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))))
    unfold polyC; split_ifs
    · intro c hc; cases hc
    · intro c hc; rw [List.mem_singleton] at hc; exact hc ▸ hp a (List.mem_cons_self ..)

lemma polyToQ_comp {p q : Poly RatQ} (hp : PolyValid p) (hq : PolyValid q) :
    polyToQ (polyComp ratField p q) = (polyToQ p).comp (polyToQ q) := by
  induction p with
  | nil => simp [polyComp, polyToQ]
  | cons a rest ih =>
    have ha : a.Valid := hp a (List.mem_cons_self ..)
    have hrest : PolyValid rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [polyComp, List.foldr_cons]
    have hC_v : PolyValid (polyC ratField a) := by
      unfold polyC; split_ifs
      · intro c hc; cases hc
      · intro c hc; rw [List.mem_singleton] at hc; exact hc ▸ ha
    have hC_eq : polyToQ (polyC ratField a) = Polynomial.C a.toRat := by
      unfold polyC; split_ifs with h
      · have h0 : a.toRat = 0 := (RatQ.isZero_iff ha).mp h
        simp [polyToQ, h0]
      · simp [polyToQ]
    change polyToQ (polyAdd ratField (polyC ratField a) (polyMul ratField q (polyComp ratField rest q))) = _
    rw [polyToQ_add hC_v (polyValid_mul hq (polyValid_comp hrest hq)), hC_eq,
      polyToQ_mul hq (polyValid_comp hrest hq), ih hrest, polyToQ_cons,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]

lemma polyValid_sqfreePart {p : Poly RatQ} (hp : PolyValid p) :
    PolyValid (polySqfreePart ratField p) := by
  unfold polySqfreePart
  dsimp only
  split_ifs
  · intro c hc; cases hc
  · have htr := polyValid_trim hp
    have hg := (polyGcd_spec htr (polyValid_deriv htr)).1
    by_cases hgz : polyToQ (polyGcd ratField (polyTrim ratField p) (polyDeriv ratField (polyTrim ratField p))) = 0
    · unfold polyDiv polyDivMod
      have hgnil : polyTrim ratField (polyGcd ratField (polyTrim ratField p) (polyDeriv ratField (polyTrim ratField p))) = [] :=
        (polyToQ_eq_zero_iff hg).mp hgz
      simp [hgnil, polyMonic]
      intro c hc; cases hc
    · exact polyValid_monic (polyDiv_spec htr hg hgz).1

lemma polySqfreePart_spec {p : Poly RatQ} (hp : PolyValid p) (hp_nz : polyToQ p ≠ 0) :
    let sf := polySqfreePart ratField p
    PolyValid sf ∧ (polyToQ sf).Monic ∧ polyToQ sf ∣ polyToQ p ∧
    (∀ q : ℚ[X], Irreducible q → (q ∣ polyToQ sf ↔ q ∣ polyToQ p)) ∧
    IsCoprime (polyToQ sf) (Polynomial.derivative (polyToQ sf)) := by
  have htr_ne : polyTrim ratField p ≠ [] := fun h => hp_nz ((polyToQ_eq_zero_iff hp).mpr h)
  have htr_v : PolyValid (polyTrim ratField p) := polyValid_trim hp
  set g := polyGcd ratField (polyTrim ratField p) (polyDeriv ratField (polyTrim ratField p))
  obtain ⟨hg_v, ⟨hg_p, hg_d⟩, hg_univ, hg_mon⟩ := polyGcd_spec htr_v (polyValid_deriv htr_v)
  rw [polyToQ_trim hp] at hg_p
  rw [polyToQ_deriv htr_v, polyToQ_trim hp] at hg_d
  have hg_mon' : (polyToQ g).Monic := hg_mon (Or.inl (by rw [polyToQ_trim hp]; exact hp_nz))
  have hg_nz : polyToQ g ≠ 0 := hg_mon'.ne_zero
  obtain ⟨hq_v, hr_v, hdiv_eq, hr_deg⟩ := polyDiv_spec htr_v hg_v hg_nz
  rw [polyToQ_trim hp] at hdiv_eq
  -- Since `polyToQ g ∣ polyToQ p`, the remainder `polyMod` is `0`!
  have hr_zero : polyToQ (polyMod ratField (polyTrim ratField p) g) = 0 := by
    rcases hr_deg with h0 | hlt
    · exact h0
    · by_contra hr0
      have hdvd_r : polyToQ g ∣ polyToQ (polyMod ratField (polyTrim ratField p) g) := by
        have hreq : polyToQ (polyMod ratField (polyTrim ratField p) g) =
            polyToQ p - polyToQ (polyDiv ratField (polyTrim ratField p) g) * polyToQ g := by
          linear_combination hdiv_eq
        rw [hreq]; exact dvd_sub hg_p (dvd_mul_left _ _)
      have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr0
      change (polyToQ (polyMod ratField (polyTrim ratField p) g)).natDegree < (polyToQ g).natDegree at hlt
      omega
  rw [hr_zero, add_zero] at hdiv_eq
  set q := polyDiv ratField (polyTrim ratField p) g
  have hq_nz : polyToQ q ≠ 0 := fun h0 => hp_nz (by rw [← hdiv_eq, h0, zero_mul])
  obtain ⟨hsf_eq, hsf_mon⟩ := polyToQ_monic hq_v hq_nz
  have hsf_def : polySqfreePart ratField p = polyMonic ratField q := by
    unfold polySqfreePart; simp [htr_ne, q, g]
  rw [hsf_def]
  have hsf_dvd : polyToQ (polyMonic ratField q) ∣ polyToQ p := by
    refine ⟨Polynomial.C (polyToQ q).leadingCoeff * polyToQ g, ?_⟩
    rw [hsf_eq]; symm
    calc Polynomial.C (polyToQ q).leadingCoeff⁻¹ * polyToQ q *
            (Polynomial.C (polyToQ q).leadingCoeff * polyToQ g)
        = (Polynomial.C (polyToQ q).leadingCoeff⁻¹ * Polynomial.C (polyToQ q).leadingCoeff) *
            (polyToQ q * polyToQ g) := by ring
      _ = polyToQ p := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_nz),
            map_one, one_mul, hdiv_eq]
  -- Exact multiplicity lemma in char 0: for any irreducible `u ∈ ℚ[X]`, `u ∣ p → u ∣ q ∧ ¬ u^2 ∣ q`!
  have hmult : ∀ u : ℚ[X], Irreducible u → u ∣ polyToQ p → u ∣ polyToQ q ∧ ¬ u ^ 2 ∣ polyToQ q := by
    intro u hu_irred hu_p
    have hu_deg_pos : 0 < u.natDegree := by
      by_contra h0; push Not at h0
      have hdeg0 : u.natDegree = 0 := Nat.eq_zero_of_le_zero h0
      have hu_ne : u ≠ 0 := hu_irred.ne_zero
      have : IsUnit u := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hu_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C
      exact hu_irred.not_isUnit this
    have hud_ne : Polynomial.derivative u ≠ 0 := by
      intro h0
      have hlc : (Polynomial.derivative u).coeff (u.natDegree - 1) =
          (u.natDegree : ℚ) * u.leadingCoeff := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ u.natDegree),
          Polynomial.leadingCoeff, mul_comm]
        congr 1; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ u.natDegree)
      rw [h0, Polynomial.coeff_zero] at hlc
      rcases mul_eq_zero.mp hlc.symm with h1 | h2
      · exact Nat.cast_ne_zero.mpr (by omega) h1
      · exact Polynomial.leadingCoeff_ne_zero.mpr hu_irred.ne_zero h2
    have hu_ndvd_ud : ¬ u ∣ Polynomial.derivative u := by
      intro hdvd
      have h1 := Polynomial.natDegree_le_of_dvd hdvd hud_ne
      have h2 := Polynomial.natDegree_derivative_lt (by omega : u.natDegree ≠ 0)
      omega
    -- Factor out the maximal power `u ^ m ∣ polyToQ p`:
    have hex_m : ∀ (k : ℕ) (r : ℚ[X]), r ≠ 0 → r.natDegree ≤ k →
        ∃ (m : ℕ) (w : ℚ[X]), r = u ^ m * w ∧ ¬ u ∣ w := by
      intro k; induction k with
      | zero =>
        intro r hr hdeg
        refine ⟨0, r, by simp, fun hdvd => ?_⟩
        have := Polynomial.natDegree_le_of_dvd hdvd hr
        omega
      | succ k ih =>
        intro r hr hdeg
        by_cases hdiv : u ∣ r
        · obtain ⟨r', hr'⟩ := hdiv
          have hr'_ne : r' ≠ 0 := fun h0 => hr (by rw [hr', h0, mul_zero])
          have hr'_deg : r'.natDegree ≤ k := by
            have := congr_arg Polynomial.natDegree hr'
            rw [Polynomial.natDegree_mul hu_irred.ne_zero hr'_ne] at this; omega
          obtain ⟨m, w, hm, hnw⟩ := ih r' hr'_ne hr'_deg
          exact ⟨m + 1, w, by rw [hr', hm, pow_succ']; ring, hnw⟩
        · exact ⟨0, r, by simp, hdiv⟩
    obtain ⟨m, w, hpm, hnw⟩ := hex_m (polyToQ p).natDegree (polyToQ p) hp_nz le_rfl
    have hm_pos : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.lt_one_iff.mp h0
      rw [hm0, pow_zero, one_mul] at hpm
      exact hnw (hpm ▸ hu_p)
    -- `u ^ (m - 1) ∣ p` and `u ^ (m - 1) ∣ p'`, while `¬ u ^ m ∣ p'`:
    have hum1_p : u ^ (m - 1) ∣ polyToQ p := by
      refine ⟨u * w, ?_⟩
      rw [hpm, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos]
    have hp'_eq : Polynomial.derivative (polyToQ p) =
        u ^ (m - 1) * (Polynomial.C (m : ℚ) * Polynomial.derivative u * w +
          u * Polynomial.derivative w) := by
      rw [hpm, Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hpow : u ^ m = u ^ (m - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      conv_lhs => rw [hpow]
      rw [Polynomial.C_eq_natCast]; ring
    have hum1_d : u ^ (m - 1) ∣ Polynomial.derivative (polyToQ p) := ⟨_, hp'_eq⟩
    have hum1_g : u ^ (m - 1) ∣ polyToQ g :=
      hg_univ (u ^ (m - 1)) (by rw [polyToQ_trim hp]; exact hum1_p)
        (by rw [polyToQ_deriv htr_v, polyToQ_trim hp]; exact hum1_d)
    have hnum_d : ¬ u ^ m ∣ Polynomial.derivative (polyToQ p) := by
      rintro ⟨t, ht⟩
      have hpow : u ^ m = u ^ (m - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have ht' : u ^ (m - 1) * (Polynomial.C (m : ℚ) * Polynomial.derivative u * w +
          u * Polynomial.derivative w) = u ^ (m - 1) * (u * t) := by
        rw [← hp'_eq, ht, hpow, mul_assoc]
      have hcancel := mul_left_cancel₀ (pow_ne_zero (m - 1) hu_irred.ne_zero) ht'
      have hu_dvd_term : u ∣ Polynomial.C (m : ℚ) * Polynomial.derivative u * w := by
        have : Polynomial.C (m : ℚ) * Polynomial.derivative u * w =
            u * t - u * Polynomial.derivative w := by linear_combination hcancel
        rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have hu_ndvd_m : ¬ u ∣ Polynomial.C (m : ℚ) := by
        intro hdvd
        have hC_ne : (Polynomial.C (m : ℚ) : ℚ[X]) ≠ 0 :=
          Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
        have := Polynomial.natDegree_le_of_dvd hdvd hC_ne
        rw [Polynomial.natDegree_C] at this; omega
      rcases hu_irred.prime.dvd_or_dvd hu_dvd_term with h1 | h2
      · rcases hu_irred.prime.dvd_or_dvd h1 with h1a | h1b
        · exact hu_ndvd_m h1a
        · exact hu_ndvd_ud h1b
      · exact hnw h2
    have hnum_g : ¬ u ^ m ∣ polyToQ g := fun h => hnum_d (dvd_trans h hg_d)
    obtain ⟨g', hg'⟩ := hum1_g
    have hnu_g' : ¬ u ∣ g' := by
      rintro ⟨g'', rfl⟩; apply hnum_g; refine ⟨g'', ?_⟩
      rw [hg', ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos]
    -- From `polyToQ q * (u^(m-1) * g') = u^m * w`, cancel `u^(m-1)`: `polyToQ q * g' = u * w`!
    have hq_g' : polyToQ q * g' = u * w := by
      apply mul_left_cancel₀ (pow_ne_zero (m - 1) hu_irred.ne_zero)
      have hpow : u ^ m = u ^ (m - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      calc u ^ (m - 1) * (polyToQ q * g')
          = polyToQ q * (u ^ (m - 1) * g') := by ring
        _ = polyToQ q * polyToQ g := by rw [← hg']
        _ = polyToQ p := hdiv_eq
        _ = u ^ m * w := hpm
        _ = u ^ (m - 1) * (u * w) := by rw [hpow]; ring
    constructor
    · have hu_mul : u ∣ polyToQ q * g' := ⟨w, hq_g'⟩
      rcases hu_irred.prime.dvd_or_dvd hu_mul with h1 | h2
      · exact h1
      · exact absurd h2 hnu_g'
    · rintro ⟨t, ht⟩
      rw [ht, sq, mul_assoc] at hq_g'
      have hcancel : u * (t * g') = w := by
        apply mul_left_cancel₀ hu_irred.ne_zero
        linear_combination hq_g'
      exact hnw ⟨t * g', hcancel.symm⟩
  -- Coprimality of `sf` and `sf'` follows immediately from `hmult`!
  have hcop : IsCoprime (polyToQ (polyMonic ratField q))
      (Polynomial.derivative (polyToQ (polyMonic ratField q))) := by
    have hgcd_unit : IsUnit (EuclideanDomain.gcd (polyToQ (polyMonic ratField q))
        (Polynomial.derivative (polyToQ (polyMonic ratField q)))) := by
      by_contra hnot_unit
      have hgcd_ne0 : EuclideanDomain.gcd (polyToQ (polyMonic ratField q))
          (Polynomial.derivative (polyToQ (polyMonic ratField q))) ≠ 0 := by
        intro h0
        exact hsf_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hgcd_ne0
      have hu_sf : u ∣ polyToQ (polyMonic ratField q) := dvd_trans hu_dvd (EuclideanDomain.gcd_dvd_left _ _)
      have hu_sfd : u ∣ Polynomial.derivative (polyToQ (polyMonic ratField q)) :=
        dvd_trans hu_dvd (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨w, hw⟩ := hu_sf
      have hu_deg_pos : 0 < u.natDegree := by
        by_contra h0; push Not at h0
        have hdeg0 : u.natDegree = 0 := Nat.eq_zero_of_le_zero h0
        have hu_ne : u ≠ 0 := hu_irred.ne_zero
        exact hu_irred.not_isUnit (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
          exact (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hu_ne
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
      have hud_ne : Polynomial.derivative u ≠ 0 := by
        intro h0
        have hlc : (Polynomial.derivative u).coeff (u.natDegree - 1) =
            (u.natDegree : ℚ) * u.leadingCoeff := by
          rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ u.natDegree),
            Polynomial.leadingCoeff, mul_comm]
          congr 1; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ u.natDegree)
        rw [h0, Polynomial.coeff_zero] at hlc
        rcases mul_eq_zero.mp hlc.symm with h1 | h2
        · exact Nat.cast_ne_zero.mpr (by omega) h1
        · exact Polynomial.leadingCoeff_ne_zero.mpr hu_irred.ne_zero h2
      have hu_ndvd_ud : ¬ u ∣ Polynomial.derivative u := by
        intro hdvd
        have h1 := Polynomial.natDegree_le_of_dvd hdvd hud_ne
        have h2 := Polynomial.natDegree_derivative_lt (by omega : u.natDegree ≠ 0)
        omega
      have hu_dvd_w : u ∣ w := by
        have hd : Polynomial.derivative (polyToQ (polyMonic ratField q)) =
            Polynomial.derivative u * w + u * Polynomial.derivative w := by
          rw [hw, Polynomial.derivative_mul]
        rw [hd] at hu_sfd
        have h1 : u ∣ Polynomial.derivative u * w := by
          have : Polynomial.derivative u * w = (Polynomial.derivative u * w + u * Polynomial.derivative w) -
              u * Polynomial.derivative w := by ring
          rw [this]; exact dvd_sub hu_sfd (dvd_mul_right _ _)
        rcases hu_irred.prime.dvd_or_dvd h1 with h | h
        · exact absurd h hu_ndvd_ud
        · exact h
      obtain ⟨w', hw'⟩ := hu_dvd_w
      have hu2_q : u ^ 2 ∣ polyToQ q := by
        refine ⟨Polynomial.C (polyToQ q).leadingCoeff * w', ?_⟩
        have h1 : polyToQ q = Polynomial.C (polyToQ q).leadingCoeff * polyToQ (polyMonic ratField q) := by
          rw [hsf_eq, ← mul_assoc, ← Polynomial.C_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_nz), map_one, one_mul]
        conv_lhs => rw [h1, hw, hw']
        ring
      exact (hmult u hu_irred (dvd_trans ⟨w, hw⟩ hsf_dvd)).2 hu2_q
    obtain ⟨ug, hug⟩ := hgcd_unit
    refine ⟨ug.inv * EuclideanDomain.gcdA (polyToQ (polyMonic ratField q))
      (Polynomial.derivative (polyToQ (polyMonic ratField q))),
      ug.inv * EuclideanDomain.gcdB (polyToQ (polyMonic ratField q))
      (Polynomial.derivative (polyToQ (polyMonic ratField q))), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (polyToQ (polyMonic ratField q))
      (Polynomial.derivative (polyToQ (polyMonic ratField q)))
    calc ug.inv * EuclideanDomain.gcdA (polyToQ (polyMonic ratField q))
              (Polynomial.derivative (polyToQ (polyMonic ratField q))) *
              polyToQ (polyMonic ratField q) +
            ug.inv * EuclideanDomain.gcdB (polyToQ (polyMonic ratField q))
              (Polynomial.derivative (polyToQ (polyMonic ratField q))) *
              Polynomial.derivative (polyToQ (polyMonic ratField q))
        = ug.inv * (polyToQ (polyMonic ratField q) *
            EuclideanDomain.gcdA (polyToQ (polyMonic ratField q))
              (Polynomial.derivative (polyToQ (polyMonic ratField q))) +
            Polynomial.derivative (polyToQ (polyMonic ratField q)) *
            EuclideanDomain.gcdB (polyToQ (polyMonic ratField q))
              (Polynomial.derivative (polyToQ (polyMonic ratField q)))) := by ring
      _ = ug.inv * ug := by rw [← hbez, ← hug]
      _ = 1 := ug.inv_val
  refine ⟨polyValid_monic hq_v, hsf_mon, hsf_dvd, ?_, hcop⟩
  intro u hu_irred
  constructor
  · intro hu; exact dvd_trans hu hsf_dvd
  · intro hu_p
    have hu_q : u ∣ polyToQ q := (hmult u hu_irred hu_p).1
    rw [hsf_eq]; exact dvd_mul_of_dvd_right hu_q _

end FODecide.FinFields
