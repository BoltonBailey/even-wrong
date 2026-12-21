/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFactorQProof
public import NotWrong.Tactics.Procedures.FinFieldsFuncField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Generic `CompFieldModel` and Polynomial / Extension-Field Bridges

Provides a uniform semantic bridge `CompFieldModel K F` from any pure-`Init` `CompField α`
to a Mathlib `Field F`, and proves once and for all:
1. All `Poly α` operations (`polyTrim`, `polyAdd`, `polySub`, `polyMul`, `polyDivMod`, `polyGcd`,
   `polyExtGcd`, `polyDeriv`, `polySqfreePart`, `polyEval`, `polyComp`, `lagrangeInterpGen`).
2. `extFieldModel`: `CompFieldModel (extField K m) (AdjoinRoot (M.polyToF m))` for monic
   irreducible `m`.
3. `polyResultant_spec`: `M.toF (polyResultant K a b)` equals the algebraic resultant
   `lc(a)^deg(b) * ∏_{α ∈ roots(a)} b(α)` over any algebraically closed extension `Ω` of `F`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: `CompFieldModel` -/

/-- A semantic model of a computable field `K : CompField α` in a Mathlib field `F`. -/
structure CompFieldModel {α : Type} (K : CompField α) (F : Type*) [Field F] where
  valid : α → Prop
  toF : α → F
  valid_zero : valid K.zero
  toF_zero : toF K.zero = 0
  valid_one : valid K.one
  toF_one : toF K.one = 1
  valid_add : ∀ {a b}, valid a → valid b → valid (K.add a b)
  toF_add : ∀ {a b}, valid a → valid b → toF (K.add a b) = toF a + toF b
  valid_sub : ∀ {a b}, valid a → valid b → valid (K.sub a b)
  toF_sub : ∀ {a b}, valid a → valid b → toF (K.sub a b) = toF a - toF b
  valid_neg : ∀ {a}, valid a → valid (K.neg a)
  toF_neg : ∀ {a}, valid a → toF (K.neg a) = -toF a
  valid_mul : ∀ {a b}, valid a → valid b → valid (K.mul a b)
  toF_mul : ∀ {a b}, valid a → valid b → toF (K.mul a b) = toF a * toF b
  valid_inv : ∀ {a}, valid a → valid (K.inv a)
  toF_inv : ∀ {a}, valid a → toF (K.inv a) = (toF a)⁻¹
  isZero_iff : ∀ {a}, valid a → (K.isZero a = true ↔ toF a = 0)
  eq_iff : ∀ {a b}, valid a → valid b → (K.eq a b = true ↔ toF a = toF b)

/-- `ratField` modeled in `ℚ`. -/
def ratFieldModel : CompFieldModel ratField ℚ where
  valid := RatQ.Valid
  toF := RatQ.toRat
  valid_zero := RatQ.valid_zero
  toF_zero := RatQ.toRat_zero
  valid_one := RatQ.valid_one
  toF_one := RatQ.toRat_one
  valid_add _ _ := RatQ.valid_add _ _
  toF_add ha hb := RatQ.toRat_add ha hb
  valid_sub _ _ := RatQ.valid_sub _ _
  toF_sub ha hb := RatQ.toRat_sub ha hb
  valid_neg ha := RatQ.valid_neg ha
  toF_neg _ := RatQ.toRat_neg _
  valid_mul _ _ := RatQ.valid_mul _ _
  toF_mul ha hb := RatQ.toRat_mul ha hb
  valid_inv _ := RatQ.valid_inv _
  toF_inv ha := RatQ.toRat_inv ha
  isZero_iff ha := RatQ.isZero_iff ha
  eq_iff ha hb := RatQ.eq_iff ha hb

namespace CompFieldModel

variable {α : Type} {K : CompField α} {F : Type*} [Field F] (M : CompFieldModel K F)

lemma valid_ofNat : ∀ n : Nat, M.valid (K.ofNat n)
  | 0 => M.valid_zero
  | n + 1 => M.valid_add (valid_ofNat n) M.valid_one

lemma toF_ofNat : ∀ n : Nat, M.toF (K.ofNat n) = (n : F)
  | 0 => by simp [CompField.ofNat, M.toF_zero]
  | n + 1 => by
      change M.toF (K.add (K.ofNat n) K.one) = _
      rw [M.toF_add (M.valid_ofNat n) M.valid_one, toF_ofNat n, M.toF_one]
      push_cast; ring

lemma valid_pow {a : α} (ha : M.valid a) : ∀ n : Nat, M.valid (K.pow a n)
  | 0 => M.valid_one
  | n + 1 => M.valid_mul ha (valid_pow ha n)

lemma toF_pow {a : α} (ha : M.valid a) : ∀ n : Nat, M.toF (K.pow a n) = (M.toF a) ^ n
  | 0 => by simp [CompField.pow, M.toF_one]
  | n + 1 => by
      change M.toF (K.mul a (K.pow a n)) = _
      rw [M.toF_mul ha (M.valid_pow ha n), toF_pow ha n, pow_succ']

/-! ## Section 2: Generic `Poly α` Bridge -/

def PolyValid (p : Poly α) : Prop := ∀ c ∈ p, M.valid c

noncomputable def polyToF : Poly α → Polynomial F
  | [] => 0
  | a :: rest => Polynomial.C (M.toF a) + Polynomial.X * polyToF rest

lemma polyToF_nil : M.polyToF [] = 0 := rfl

lemma polyToF_cons (a : α) (rest : Poly α) :
    M.polyToF (a :: rest) = Polynomial.C (M.toF a) + Polynomial.X * M.polyToF rest := rfl

lemma polyToF_coeff (p : Poly α) (k : ℕ) :
    (M.polyToF p).coeff k = match p[k]? with | some a => M.toF a | none => 0 := by
  induction p generalizing k with
  | nil => simp [polyToF]
  | cons a rest ih =>
      cases k with
      | zero => simp [polyToF]
      | succ k => simp [polyToF, Polynomial.coeff_C_succ, ih]

lemma polyValid_nil : M.PolyValid [] := fun _ h => by cases h

lemma polyValid_C {c : α} (hc : M.valid c) : M.PolyValid (polyC K c) := by
  unfold polyC; split_ifs
  · exact M.polyValid_nil
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hc

lemma polyToF_C {c : α} (hc : M.valid c) : M.polyToF (polyC K c) = Polynomial.C (M.toF c) := by
  unfold polyC; split_ifs with hz
  · rw [(M.isZero_iff hc).mp hz]; simp [polyToF]
  · simp [polyToF]

lemma polyValid_one : M.PolyValid (polyOne K) := by
  intro x hx; simp only [polyOne, List.mem_singleton] at hx; subst hx; exact M.valid_one

lemma polyToF_one : M.polyToF (polyOne K) = 1 := by
  simp [polyOne, polyToF, M.toF_one]

lemma polyValid_X : M.PolyValid (polyX K) := by
  intro x hx; simp only [polyX, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact M.valid_zero
  · exact M.valid_one

lemma polyToF_X : M.polyToF (polyX K) = Polynomial.X := by
  simp [polyX, polyToF, M.toF_zero, M.toF_one]

lemma polyValid_trim {p : Poly α} (hp : M.PolyValid p) : M.PolyValid (polyTrim K p) := by
  induction p with
  | nil => exact M.polyValid_nil
  | cons a rest ih =>
      simp only [polyTrim]
      split_ifs
      · exact M.polyValid_nil
      · intro c hc
        rcases List.mem_cons.mp hc with hca | hr
        · rw [hca]; exact hp a (List.mem_cons_self ..)
        · exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) c hr

lemma polyToF_trim {p : Poly α} (hp : M.PolyValid p) : M.polyToF (polyTrim K p) = M.polyToF p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      have ha : M.valid a := hp a (List.mem_cons_self ..)
      have hrest : M.PolyValid rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [polyTrim]
      split_ifs with h
      · have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        have hrem : polyTrim K rest = [] := List.isEmpty_iff.mp h1
        have hr0 : M.polyToF rest = 0 := by rw [← ih hrest, hrem]; rfl
        have ha0 : M.toF a = 0 := (M.isZero_iff ha).mp h2
        simp [polyToF, ha0, hr0]
      · simp only [polyToF, ih hrest]

lemma polyTrim_idem (p : Poly α) : polyTrim K (polyTrim K p) = polyTrim K p := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      simp only [polyTrim]
      split_ifs with h
      · rfl
      · simp only [polyTrim, ih, h, Bool.false_eq_true, ↓reduceIte]

lemma polyTrim_getLast_ne_zero {p : Poly α} (hp : M.PolyValid p)
    (hne : polyTrim K p ≠ []) :
    M.toF ((polyTrim K p).getLast hne) ≠ 0 := by
  induction p with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      have ha : M.valid a := hp a (List.mem_cons_self ..)
      have hrest : M.PolyValid rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [polyTrim] at hne ⊢
      split_ifs at hne ⊢ with h
      · exact absurd rfl hne
      · by_cases hrt : polyTrim K rest = []
        · have hget : (a :: polyTrim K rest).getLast hne = a := by simp [hrt]
          rw [hget]
          intro ha0
          apply h
          rw [hrt, List.isEmpty_nil, Bool.true_and]
          exact (M.isZero_iff ha).mpr ha0
        · rw [List.getLast_cons hrt]
          exact ih hrest hrt

lemma polyToF_eq_zero_iff {p : Poly α} (hp : M.PolyValid p) :
    M.polyToF p = 0 ↔ polyTrim K p = [] := by
  rw [← M.polyToF_trim hp]
  constructor
  · intro h0
    by_contra hne
    have hlast := M.polyTrim_getLast_ne_zero hp hne
    set t := polyTrim K p
    have hlen : 0 < t.length := List.length_pos_iff.mpr hne
    have hc := congrArg (fun f : Polynomial F => f.coeff (t.length - 1)) h0
    rw [M.polyToF_coeff, List.getElem?_eq_getElem (by omega), Polynomial.coeff_zero] at hc
    rw [List.getLast_eq_getElem] at hlast
    exact hlast hc
  · intro h; rw [h]; rfl

lemma polyIsZero_iff {p : Poly α} (hp : M.PolyValid p) :
    polyIsZero K p = true ↔ M.polyToF p = 0 := by
  unfold polyIsZero; rw [List.isEmpty_iff, ← M.polyToF_eq_zero_iff hp]

lemma polyToF_natDegree {p : Poly α} (hp : M.PolyValid p) :
    (M.polyToF p).natDegree = polyDeg K p := by
  rw [← M.polyToF_trim hp]
  unfold polyDeg
  set t := polyTrim K p
  by_cases hne : t = []
  · rw [hne]; simp [polyToF]
  · have hise : t.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    simp only [hise, Bool.false_eq_true, ↓reduceIte]
    have hlen : 0 < t.length := List.length_pos_iff.mpr hne
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [M.polyToF_coeff, List.getElem?_eq_none (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [M.polyToF_coeff, List.getElem?_eq_getElem (by omega)]
      have hlast := M.polyTrim_getLast_ne_zero hp hne
      rwa [List.getLast_eq_getElem] at hlast

lemma polyValid_addRaw {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polyAddRaw K p q) := by
  induction p generalizing q with
  | nil => simpa [polyAddRaw] using hq
  | cons a rest ih =>
      cases q with
      | nil => simpa [polyAddRaw] using hp
      | cons b rest' =>
          intro c hc
          simp only [polyAddRaw, List.mem_cons] at hc
          rcases hc with rfl | hr
          · exact M.valid_add (hp a (by simp)) (hq b (by simp))
          · exact ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) c hr

lemma polyToF_addRaw {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.polyToF (polyAddRaw K p q) = M.polyToF p + M.polyToF q := by
  induction p generalizing q with
  | nil => simp [polyAddRaw, polyToF]
  | cons a rest ih =>
      cases q with
      | nil => simp [polyAddRaw, polyToF]
      | cons b rest' =>
          simp only [polyAddRaw, polyToF]
          rw [M.toF_add (hp a (by simp)) (hq b (by simp)),
            ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])),
            map_add]
          ring

lemma polyValid_add {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polyAdd K p q) := M.polyValid_trim (M.polyValid_addRaw hp hq)

lemma polyToF_add {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.polyToF (polyAdd K p q) = M.polyToF p + M.polyToF q := by
  rw [polyAdd, M.polyToF_trim (M.polyValid_addRaw hp hq), M.polyToF_addRaw hp hq]

lemma polyValid_neg {p : Poly α} (hp : M.PolyValid p) : M.PolyValid (polyNeg K p) := by
  unfold polyNeg; apply M.polyValid_trim
  intro c hc; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact M.valid_neg (hp a ha)

lemma polyToF_neg {p : Poly α} (hp : M.PolyValid p) : M.polyToF (polyNeg K p) = -M.polyToF p := by
  unfold polyNeg
  have hmv : M.PolyValid (p.map K.neg) := by
    intro c hc; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact M.valid_neg (hp a ha)
  rw [M.polyToF_trim hmv]
  clear hmv
  induction p with
  | nil => simp [polyToF]
  | cons a rest ih =>
      simp only [List.map_cons, polyToF]
      rw [M.toF_neg (hp a (by simp)), ih (fun x hx => hp x (by simp [hx])), map_neg]
      ring

lemma polyValid_sub {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polySub K p q) := M.polyValid_add hp (M.polyValid_neg hq)

lemma polyToF_sub {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.polyToF (polySub K p q) = M.polyToF p - M.polyToF q := by
  rw [polySub, M.polyToF_add hp (M.polyValid_neg hq), M.polyToF_neg hq, sub_eq_add_neg]

lemma polyEq_iff {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    polyEq K p q = true ↔ M.polyToF p = M.polyToF q := by
  unfold polyEq
  rw [M.polyIsZero_iff (M.polyValid_sub hp hq), M.polyToF_sub hp hq, sub_eq_zero]

lemma polyValid_mulRaw {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polyMulRaw K p q) := by
  induction p with
  | nil => exact M.polyValid_nil
  | cons a rest ih =>
      have ha : M.valid a := hp a (by simp)
      have hrest : M.PolyValid rest := fun x hx => hp x (by simp [hx])
      simp only [polyMulRaw]
      apply M.polyValid_addRaw
      · intro c hc; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc; exact M.valid_mul ha (hq b hb)
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hr
        · exact M.valid_zero
        · exact ih hrest c hr

lemma polyToF_mulRaw {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.polyToF (polyMulRaw K p q) = M.polyToF p * M.polyToF q := by
  induction p with
  | nil => simp [polyMulRaw, polyToF]
  | cons a rest ih =>
      have ha : M.valid a := hp a (by simp)
      have hrest : M.PolyValid rest := fun x hx => hp x (by simp [hx])
      have hmap_v : M.PolyValid (q.map (K.mul a)) := by
        intro c hc; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc; exact M.valid_mul ha (hq b hb)
      have hmap_eq : M.polyToF (q.map (K.mul a)) = Polynomial.C (M.toF a) * M.polyToF q := by
        clear ih hmap_v
        induction q with
        | nil => simp [polyToF]
        | cons b rs ihq =>
            simp only [List.map_cons, polyToF]
            rw [M.toF_mul ha (hq b (by simp)), ihq (fun x hx => hq x (by simp [hx])), map_mul]
            ring
      have htail_v : M.PolyValid (K.zero :: polyMulRaw K rest q) := by
        intro c hc; rcases List.mem_cons.mp hc with rfl | hr
        · exact M.valid_zero
        · exact M.polyValid_mulRaw hrest hq c hr
      simp only [polyMulRaw]
      rw [M.polyToF_addRaw hmap_v htail_v, hmap_eq, polyToF_cons, M.toF_zero, map_zero, zero_add,
        ih hrest, polyToF_cons]
      ring

lemma polyValid_mul {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polyMul K p q) := M.polyValid_trim (M.polyValid_mulRaw hp hq)

lemma polyToF_mul {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.polyToF (polyMul K p q) = M.polyToF p * M.polyToF q := by
  rw [polyMul, M.polyToF_trim (M.polyValid_mulRaw hp hq), M.polyToF_mulRaw hp hq]

lemma polyValid_scale {c : α} {p : Poly α} (hc : M.valid c) (hp : M.PolyValid p) :
    M.PolyValid (polyScale K c p) := by
  unfold polyScale; split_ifs
  · exact M.polyValid_nil
  · apply M.polyValid_trim
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact M.valid_mul hc (hp a ha)

lemma polyToF_scale {c : α} {p : Poly α} (hc : M.valid c) (hp : M.PolyValid p) :
    M.polyToF (polyScale K c p) = Polynomial.C (M.toF c) * M.polyToF p := by
  unfold polyScale; split_ifs with hz
  · rw [(M.isZero_iff hc).mp hz]; simp [polyToF]
  · have hmv : M.PolyValid (p.map (K.mul c)) := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact M.valid_mul hc (hp a ha)
    rw [M.polyToF_trim hmv]
    clear hmv hz
    induction p with
    | nil => simp [polyToF]
    | cons a rest ih =>
        simp only [List.map_cons, polyToF]
        rw [M.toF_mul hc (hp a (by simp)), ih (fun x hx => hp x (by simp [hx])), map_mul]
        ring

lemma polyValid_shift {k : ℕ} {p : Poly α} (hp : M.PolyValid p) :
    M.PolyValid (polyShift K k p) := by
  unfold polyShift; split_ifs
  · exact M.polyValid_nil
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rw [(List.mem_replicate.mp h1).2]; exact M.valid_zero
    · exact hp x h2

lemma polyToF_shift {k : ℕ} {p : Poly α} (hp : M.PolyValid p) :
    M.polyToF (polyShift K k p) = Polynomial.X ^ k * M.polyToF p := by
  unfold polyShift; split_ifs with hz
  · rw [(M.polyIsZero_iff hp).mp hz, mul_zero]; rfl
  · induction k with
    | zero => simp [polyToF]
    | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, polyToF, M.toF_zero, map_zero, zero_add,
          ih, pow_succ']
        ring

lemma polyValid_lc {p : Poly α} (hp : M.PolyValid p) : M.valid (polyLC K p) := by
  unfold polyLC
  cases h : (polyTrim K p).getLast? with
  | none => exact M.valid_zero
  | some c => exact M.polyValid_trim hp c (List.mem_of_getLast? h)

lemma polyToF_lc {p : Poly α} (hp : M.PolyValid p) :
    M.toF (polyLC K p) = (M.polyToF p).leadingCoeff := by
  rw [← M.polyToF_trim hp]
  unfold polyLC
  set t := polyTrim K p
  by_cases hne : t = []
  · rw [hne]; simp [polyToF, M.toF_zero]
  · have hgl : t.getLast? = some (t.getLast hne) := List.getLast?_eq_some_getLast hne
    rw [hgl]
    have hdeg : (M.polyToF t).natDegree = t.length - 1 := by
      rw [M.polyToF_natDegree (M.polyValid_trim hp)]
      unfold polyDeg; rw [polyTrim_idem]
      simp [t, hne]
    have hlen : 0 < t.length := List.length_pos_iff.mpr hne
    rw [Polynomial.leadingCoeff, hdeg, M.polyToF_coeff,
      List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]

lemma polyValid_monic {p : Poly α} (hp : M.PolyValid p) : M.PolyValid (polyMonic K p) := by
  unfold polyMonic; dsimp only; split_ifs
  · exact M.polyValid_nil
  · exact M.polyValid_scale (M.valid_inv (M.polyValid_lc (M.polyValid_trim hp))) (M.polyValid_trim hp)

lemma polyToF_monic {p : Poly α} (hp : M.PolyValid p) (hne : M.polyToF p ≠ 0) :
    M.polyToF (polyMonic K p) = Polynomial.C (M.polyToF p).leadingCoeff⁻¹ * M.polyToF p ∧
    (M.polyToF (polyMonic K p)).Monic := by
  have htr : polyTrim K p ≠ [] := fun h => hne ((M.polyToF_eq_zero_iff hp).mpr h)
  have hlc_v := M.polyValid_lc (M.polyValid_trim hp)
  have hlc_eq : M.toF (polyLC K (polyTrim K p)) = (M.polyToF p).leadingCoeff := by
    rw [M.polyToF_lc (M.polyValid_trim hp), M.polyToF_trim hp]
  unfold polyMonic
  simp only [List.isEmpty_iff, htr, ↓reduceIte]
  have heq : M.polyToF (polyScale K (K.inv (polyLC K (polyTrim K p))) (polyTrim K p)) =
      Polynomial.C (M.polyToF p).leadingCoeff⁻¹ * M.polyToF p := by
    rw [M.polyToF_scale (M.valid_inv hlc_v) (M.polyValid_trim hp), M.polyToF_trim hp,
      M.toF_inv hlc_v, hlc_eq]
  refine ⟨heq, ?_⟩
  rw [heq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne)]

lemma polyToF_eval {p : Poly α} (hp : M.PolyValid p) {x : α} (hx : M.valid x) :
    M.toF (polyEval K p x) = (M.polyToF p).eval (M.toF x) ∧ M.valid (polyEval K p x) := by
  induction p with
  | nil => simp [polyEval, polyToF, M.toF_zero, M.valid_zero]
  | cons a rest ih =>
      have ⟨hval, hv⟩ := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
      have ha : M.valid a := hp a (List.mem_cons_self ..)
      simp only [polyEval, List.foldr_cons]
      change M.toF (K.add a (K.mul x (polyEval K rest x))) = _ ∧
        M.valid (K.add a (K.mul x (polyEval K rest x)))
      refine ⟨?_, M.valid_add ha (M.valid_mul hx hv)⟩
      rw [M.toF_add ha (M.valid_mul hx hv), M.toF_mul hx hv, hval,
        polyToF_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

lemma polyValid_comp {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.PolyValid (polyComp K p q) := by
  induction p with
  | nil => exact M.polyValid_nil
  | cons a rest ih =>
      simp only [polyComp, List.foldr_cons]
      exact M.polyValid_add (M.polyValid_C (hp a (by simp)))
        (M.polyValid_mul hq (ih (fun x hx => hp x (by simp [hx]))))

lemma polyToF_comp {p q : Poly α} (hp : M.PolyValid p) (hq : M.PolyValid q) :
    M.polyToF (polyComp K p q) = (M.polyToF p).comp (M.polyToF q) := by
  induction p with
  | nil => simp [polyComp, polyToF]
  | cons a rest ih =>
      have ha : M.valid a := hp a (by simp)
      have hrest : M.PolyValid rest := fun x hx => hp x (by simp [hx])
      simp only [polyComp, List.foldr_cons]
      change M.polyToF (polyAdd K (polyC K a) (polyMul K q (polyComp K rest q))) = _
      rw [M.polyToF_add (M.polyValid_C ha) (M.polyValid_mul hq (M.polyValid_comp hrest hq)),
        M.polyToF_C ha, M.polyToF_mul hq (M.polyValid_comp hrest hq), ih hrest,
        polyToF_cons, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]

lemma polyDivModFuel_spec (b : Poly α) (hb : M.PolyValid b) (hb_tr : polyTrim K b = b)
    (hb_nz : M.polyToF b ≠ 0) (invLC : α) (hinv_v : M.valid invLC)
    (hinv_eq : M.toF invLC = (M.polyToF b).leadingCoeff⁻¹) :
    ∀ (fuel : ℕ) (q r : Poly α), M.PolyValid q → M.PolyValid r →
    (polyTrim K r).length ≤ (b.length - 1) + fuel →
    let res := polyDivModFuel K b (b.length - 1) invLC fuel q r
    M.PolyValid res.1 ∧ M.PolyValid res.2 ∧
    M.polyToF res.1 * M.polyToF b + M.polyToF res.2 =
      M.polyToF q * M.polyToF b + M.polyToF r ∧
    (M.polyToF res.2 = 0 ∨ (M.polyToF res.2).natDegree < (M.polyToF b).natDegree) := by
  have hb_ne : b ≠ [] := fun h => hb_nz (by rw [h]; rfl)
  have hb_deg : (M.polyToF b).natDegree = b.length - 1 := by
    rw [M.polyToF_natDegree hb]; unfold polyDeg; rw [hb_tr]
    have : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb_ne
    simp [this]
  intro fuel
  induction fuel with
  | zero =>
      intro q r hq hr hlen
      simp only [polyDivModFuel]
      refine ⟨M.polyValid_trim hq, M.polyValid_trim hr,
        by rw [M.polyToF_trim hq, M.polyToF_trim hr], ?_⟩
      by_cases htr : polyTrim K r = []
      · left; rw [M.polyToF_trim hr]; exact (M.polyToF_eq_zero_iff hr).mpr htr
      · right
        rw [M.polyToF_trim hr, M.polyToF_natDegree hr, hb_deg]
        unfold polyDeg
        have : (polyTrim K r).isEmpty = false := List.isEmpty_eq_false_iff.mpr htr
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < (polyTrim K r).length := List.length_pos_iff.mpr htr
        omega
  | succ fuel ih =>
      intro q r hq hr hlen
      simp only [polyDivModFuel]
      set rt := polyTrim K r
      by_cases hrt_e : rt.isEmpty
      · simp only [hrt_e, ↓reduceIte]
        have hrt0 : M.polyToF r = 0 := (M.polyToF_eq_zero_iff hr).mpr (List.isEmpty_iff.mp hrt_e)
        exact ⟨M.polyValid_trim hq, M.polyValid_nil,
          by rw [M.polyToF_trim hq, polyToF_nil, hrt0], Or.inl rfl⟩
      · simp only [hrt_e, Bool.false_eq_true, ↓reduceIte]
        have hrt_ne : rt ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hrt_e)
        have hrt_v : M.PolyValid rt := M.polyValid_trim hr
        have hrt_deg : (M.polyToF r).natDegree = rt.length - 1 := by
          rw [M.polyToF_natDegree hr]; unfold polyDeg; simp [rt, hrt_e]
        by_cases hlt : rt.length - 1 < b.length - 1
        · simp only [hlt, ↓reduceIte]
          exact ⟨M.polyValid_trim hq, hrt_v,
            by rw [M.polyToF_trim hq, M.polyToF_trim hr],
            Or.inr (by rw [M.polyToF_trim hr, hrt_deg, hb_deg]; exact hlt)⟩
        · simp only [hlt, ↓reduceIte]
          set coeff := K.mul (polyLC K rt) invLC
          have hcoeff_v : M.valid coeff := M.valid_mul (M.polyValid_lc hrt_v) hinv_v
          have hcoeff_eq : M.toF coeff = (M.polyToF r).leadingCoeff * (M.polyToF b).leadingCoeff⁻¹ := by
            rw [M.toF_mul (M.polyValid_lc hrt_v) hinv_v, M.polyToF_lc hrt_v, M.polyToF_trim hr, hinv_eq]
          set shift := rt.length - 1 - (b.length - 1)
          set q' := polyAdd K q (polyShift K shift [coeff])
          set r' := polySub K rt (polyShift K shift (polyScale K coeff b))
          have hq'_v : M.PolyValid q' :=
            M.polyValid_add hq (M.polyValid_shift (fun x hx => by
              simp only [List.mem_singleton] at hx; subst hx; exact hcoeff_v))
          have hr'_v : M.PolyValid r' :=
            M.polyValid_sub hrt_v (M.polyValid_shift (M.polyValid_scale hcoeff_v hb))
          have hstep : M.polyToF q' * M.polyToF b + M.polyToF r' =
              M.polyToF q * M.polyToF b + M.polyToF r := by
            have h1 : M.polyToF [coeff] = Polynomial.C (M.toF coeff) := by simp [polyToF]
            rw [M.polyToF_add hq (M.polyValid_shift (fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx; exact hcoeff_v)),
                M.polyToF_shift (fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx; exact hcoeff_v), h1,
                M.polyToF_sub hrt_v (M.polyValid_shift (M.polyValid_scale hcoeff_v hb)),
                M.polyToF_shift (M.polyValid_scale hcoeff_v hb),
                M.polyToF_scale hcoeff_v hb, M.polyToF_trim hr]
            ring
          have hdeg_r' : (polyTrim K r').length ≤ (b.length - 1) + fuel := by
            by_cases hr'0 : polyTrim K r' = []
            · rw [hr'0]; simp
            · have hdeg_eq : (M.polyToF r').natDegree = (polyTrim K r').length - 1 := by
                rw [M.polyToF_natDegree hr'_v]; unfold polyDeg
                have : (polyTrim K r').isEmpty = false := List.isEmpty_eq_false_iff.mpr hr'0
                simp [this]
              have hlt_deg : (M.polyToF r').natDegree < rt.length - 1 := by
                have hr'_eq : M.polyToF r' = M.polyToF r -
                    Polynomial.X ^ shift * (Polynomial.C (M.toF coeff) * M.polyToF b) := by
                  rw [M.polyToF_sub hrt_v (M.polyValid_shift (M.polyValid_scale hcoeff_v hb)),
                    M.polyToF_shift (M.polyValid_scale hcoeff_v hb),
                    M.polyToF_scale hcoeff_v hb, M.polyToF_trim hr]
                have hrt_nz : M.polyToF r ≠ 0 :=
                  fun h0 => hrt_ne ((M.polyToF_eq_zero_iff hr).mp h0)
                have hr'_nz : M.polyToF r' ≠ 0 :=
                  fun h0 => hr'0 ((M.polyToF_eq_zero_iff hr'_v).mp h0)
                have hzero : ∀ k, (M.polyToF r).natDegree ≤ k → (M.polyToF r').coeff k = 0 := by
                  intro k hk
                  rw [hr'_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
                    Polynomial.coeff_C_mul]
                  by_cases heq : k = (M.polyToF r).natDegree
                  · subst heq
                    have hge : shift ≤ (M.polyToF r).natDegree := by omega
                    rw [if_pos hge]
                    have hsub : (M.polyToF r).natDegree - shift = (M.polyToF b).natDegree := by
                      omega
                    rw [hsub, ← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff, hcoeff_eq,
                      mul_assoc, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb_nz),
                      mul_one, sub_self]
                  · have hgt : (M.polyToF r).natDegree < k := by omega
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                    split_ifs with hge
                    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_self]
                    · simp
                have hle : (M.polyToF r').natDegree ≤ (M.polyToF r).natDegree :=
                  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hzero k (by omega))
                have hne_deg : (M.polyToF r').natDegree ≠ (M.polyToF r).natDegree := by
                  intro heq
                  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hr'_nz
                  rw [Polynomial.leadingCoeff, heq] at hlc
                  exact hlc (hzero _ (le_refl _))
                omega
              have hpos : 0 < (polyTrim K r').length := List.length_pos_iff.mpr hr'0
              omega
          have hih := ih q' r' hq'_v hr'_v hdeg_r'
          exact ⟨hih.1, hih.2.1, by rw [hih.2.2.1, hstep], hih.2.2.2⟩

lemma polyDivMod_spec {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b)
    (hb_nz : M.polyToF b ≠ 0) :
    let (q, r) := polyDivMod K a b
    M.PolyValid q ∧ M.PolyValid r ∧
    M.polyToF q * M.polyToF b + M.polyToF r = M.polyToF a ∧
    (M.polyToF r = 0 ∨ (M.polyToF r).natDegree < (M.polyToF b).natDegree) := by
  unfold polyDivMod
  set bt := polyTrim K b
  have hbt_ne : bt ≠ [] := fun h => hb_nz ((M.polyToF_eq_zero_iff hb).mpr h)
  have hbt_e : bt.isEmpty = false := List.isEmpty_eq_false_iff.mpr hbt_ne
  simp only [hbt_e, Bool.false_eq_true, ↓reduceIte]
  have hbt_v : M.PolyValid bt := M.polyValid_trim hb
  have hbt_eq : M.polyToF bt = M.polyToF b := M.polyToF_trim hb
  have hinv_v : M.valid (K.inv (polyLC K bt)) := M.valid_inv (M.polyValid_lc hbt_v)
  have hinv_eq : M.toF (K.inv (polyLC K bt)) = (M.polyToF bt).leadingCoeff⁻¹ := by
    rw [M.toF_inv (M.polyValid_lc hbt_v), M.polyToF_lc hbt_v]
  have hspec := M.polyDivModFuel_spec bt hbt_v (polyTrim_idem b) (by rw [hbt_eq]; exact hb_nz)
    _ hinv_v hinv_eq ((polyTrim K a).length + 1) [] (polyTrim K a)
    M.polyValid_nil (M.polyValid_trim ha) (by rw [polyTrim_idem]; omega)
  simp only [polyToF_nil, zero_mul, zero_add, M.polyToF_trim ha, hbt_eq] at hspec
  exact hspec

lemma polyMod_spec {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b)
    (hb_nz : M.polyToF b ≠ 0) :
    M.PolyValid (polyMod K a b) ∧
    (∃ q, M.polyToF a = q * M.polyToF b + M.polyToF (polyMod K a b)) ∧
    (M.polyToF (polyMod K a b) = 0 ∨ (M.polyToF (polyMod K a b)).natDegree < (M.polyToF b).natDegree) := by
  have ⟨_, hr_v, hdiv, hdeg⟩ := M.polyDivMod_spec ha hb hb_nz
  exact ⟨hr_v, ⟨M.polyToF (polyDivMod K a b).1, hdiv.symm⟩, hdeg⟩

lemma polyDiv_exact {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b)
    (hb_nz : M.polyToF b ≠ 0) (hdvd : M.polyToF b ∣ M.polyToF a) :
    M.PolyValid (polyDiv K a b) ∧ M.polyToF a = M.polyToF b * M.polyToF (polyDiv K a b) := by
  have hdm := M.polyDivMod_spec ha hb hb_nz
  rcases h : polyDivMod K a b with ⟨q, r⟩
  rw [h] at hdm
  have ⟨hq_v, _, hdiv, hr_deg⟩ := hdm
  have hdiv_eq : polyDiv K a b = q := by unfold polyDiv; rw [h]
  rw [hdiv_eq]
  refine ⟨hq_v, ?_⟩
  obtain ⟨w, hw⟩ := hdvd
  have hr0 : M.polyToF r = 0 := by
    rcases hr_deg with h0 | hlt
    · exact h0
    · by_cases h0 : M.polyToF r = 0
      · exact h0
      · exfalso
        have hdvd_r : M.polyToF b ∣ M.polyToF r := by
          refine ⟨w - M.polyToF q, ?_⟩
          linear_combination hdiv + hw
        have hle := Polynomial.natDegree_le_of_dvd hdvd_r h0
        omega
  rw [hr0, add_zero] at hdiv
  rw [← hdiv, mul_comm]

/-! ## Section 3: `polyGcd`, `polyExtGcd`, `polyDeriv`, `polySqfreePart` -/

lemma polyGcdFuel_spec : ∀ (fuel : ℕ) (a b : Poly α),
    M.PolyValid a → M.PolyValid b → (polyTrim K b).length ≤ fuel →
    M.PolyValid (polyGcdFuel K fuel a b) ∧
    (M.polyToF (polyGcdFuel K fuel a b) ∣ M.polyToF a) ∧
    (M.polyToF (polyGcdFuel K fuel a b) ∣ M.polyToF b) ∧
    (∀ d, d ∣ M.polyToF a → d ∣ M.polyToF b → d ∣ M.polyToF (polyGcdFuel K fuel a b)) ∧
    (M.polyToF a ≠ 0 ∨ M.polyToF b ≠ 0 → (M.polyToF (polyGcdFuel K fuel a b)).Monic) := by
  intro fuel
  induction fuel with
  | zero =>
      intro a b ha hb hlen
      have hb0 : M.polyToF b = 0 :=
        (M.polyToF_eq_zero_iff hb).mpr (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
      simp only [polyGcdFuel]
      refine ⟨M.polyValid_monic ha, ?_, ?_, ?_, ?_⟩
      · by_cases ha0 : M.polyToF a = 0
        · rw [ha0]; exact dvd_zero _
        · rw [(M.polyToF_monic ha ha0).1]
          exact ⟨Polynomial.C (M.polyToF a).leadingCoeff, by
            rw [mul_comm (Polynomial.C _⁻¹ * _), ← mul_assoc, ← Polynomial.C_mul,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), map_one, one_mul]⟩
      · rw [hb0]; exact dvd_zero _
      · intro d hda _
        by_cases ha0 : M.polyToF a = 0
        · have htr : polyTrim K a = [] := (M.polyToF_eq_zero_iff ha).mp ha0
          have hm0 : M.polyToF (polyMonic K a) = 0 := by unfold polyMonic; simp [htr, polyToF]
          rw [hm0]; exact dvd_zero _
        · rw [(M.polyToF_monic ha ha0).1]; exact dvd_mul_of_dvd_right hda _
      · intro hne
        have ha0 : M.polyToF a ≠ 0 := hne.resolve_right (not_not.mpr hb0)
        exact (M.polyToF_monic ha ha0).2
  | succ fuel ih =>
      intro a b ha hb hlen
      simp only [polyGcdFuel]
      set bt := polyTrim K b
      by_cases hbe : bt.isEmpty
      · simp only [hbe, ↓reduceIte]
        have hb0 : M.polyToF b = 0 := (M.polyToF_eq_zero_iff hb).mpr (List.isEmpty_iff.mp hbe)
        refine ⟨M.polyValid_monic ha, ?_, by rw [hb0]; exact dvd_zero _, ?_, ?_⟩
        · by_cases ha0 : M.polyToF a = 0
          · rw [ha0]; exact dvd_zero _
          · rw [(M.polyToF_monic ha ha0).1]
            exact ⟨Polynomial.C (M.polyToF a).leadingCoeff, by
              rw [mul_comm (Polynomial.C _⁻¹ * _), ← mul_assoc, ← Polynomial.C_mul,
                mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), map_one, one_mul]⟩
        · intro d hda _
          by_cases ha0 : M.polyToF a = 0
          · have htr : polyTrim K a = [] := (M.polyToF_eq_zero_iff ha).mp ha0
            have hm0 : M.polyToF (polyMonic K a) = 0 := by unfold polyMonic; simp [htr, polyToF]
            rw [hm0]; exact dvd_zero _
          · rw [(M.polyToF_monic ha ha0).1]; exact dvd_mul_of_dvd_right hda _
        · intro hne
          have ha0 : M.polyToF a ≠ 0 := hne.resolve_right (not_not.mpr hb0)
          exact (M.polyToF_monic ha ha0).2
      · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        have hbt_ne : bt ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hbe)
        have hbt_v : M.PolyValid bt := M.polyValid_trim hb
        have hbt_eq : M.polyToF bt = M.polyToF b := M.polyToF_trim hb
        have hb_nz : M.polyToF b ≠ 0 := fun h0 => hbt_ne ((M.polyToF_eq_zero_iff hb).mp h0)
        have ⟨hr_v, ⟨q, hdiv⟩, hr_deg⟩ := M.polyMod_spec ha hbt_v (by rw [hbt_eq]; exact hb_nz)
        rw [hbt_eq] at hdiv hr_deg
        have hr_len : (polyTrim K (polyMod K a bt)).length ≤ fuel := by
          by_cases hr0 : polyTrim K (polyMod K a bt) = []
          · rw [hr0]; simp
          · have hr_nz : M.polyToF (polyMod K a bt) ≠ 0 :=
              fun h0 => hr0 ((M.polyToF_eq_zero_iff hr_v).mp h0)
            have hlt := hr_deg.resolve_left hr_nz
            have hdeg_r : (M.polyToF (polyMod K a bt)).natDegree =
                (polyTrim K (polyMod K a bt)).length - 1 := by
              rw [M.polyToF_natDegree hr_v]; unfold polyDeg
              have : (polyTrim K (polyMod K a bt)).isEmpty = false :=
                List.isEmpty_eq_false_iff.mpr hr0
              simp [this]
            have hdeg_b : (M.polyToF b).natDegree = bt.length - 1 := by
              rw [M.polyToF_natDegree hb]; unfold polyDeg; simp [bt, hbe]
            have hpos : 0 < (polyTrim K (polyMod K a bt)).length := List.length_pos_iff.mpr hr0
            omega
        have hih := ih bt (polyMod K a bt) hbt_v hr_v hr_len
        rw [hbt_eq] at hih
        refine ⟨hih.1, ?_, hih.2.1, ?_, fun _ => hih.2.2.2.2 (Or.inl hb_nz)⟩
        · rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_right hih.2.1 q) hih.2.2.1
        · intro d hda hdb
          apply hih.2.2.2.1 d hdb
          have : M.polyToF (polyMod K a bt) = M.polyToF a - q * M.polyToF b := by
            linear_combination -hdiv
          rw [this]; exact dvd_sub hda (dvd_mul_of_dvd_right hdb q)

lemma polyGcd_spec {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b) :
    M.PolyValid (polyGcd K a b) ∧
    (M.polyToF (polyGcd K a b) ∣ M.polyToF a) ∧
    (M.polyToF (polyGcd K a b) ∣ M.polyToF b) ∧
    (∀ d, d ∣ M.polyToF a → d ∣ M.polyToF b → d ∣ M.polyToF (polyGcd K a b)) ∧
    (M.polyToF a ≠ 0 ∨ M.polyToF b ≠ 0 → (M.polyToF (polyGcd K a b)).Monic) := by
  unfold polyGcd
  have h := M.polyGcdFuel_spec ((polyTrim K b).length + 1) (polyTrim K a) (polyTrim K b)
    (M.polyValid_trim ha) (M.polyValid_trim hb) (by rw [polyTrim_idem]; omega)
  rwa [M.polyToF_trim ha, M.polyToF_trim hb] at h

/-- Specification of `polyExtGcdFuel`: maintains Bézout invariants and returns `(g, u, v)`
with `g = gcd(a, b)` monic (when `a ≠ 0 ∨ b ≠ 0`) and `u * a + v * b = g`. -/
lemma polyExtGcdFuel_spec (A B : Polynomial F) :
    ∀ (fuel : ℕ) (r0 r1 s0 s1 t0 t1 : Poly α),
    M.PolyValid r0 → M.PolyValid r1 → M.PolyValid s0 → M.PolyValid s1 →
    M.PolyValid t0 → M.PolyValid t1 →
    (polyTrim K r1).length ≤ fuel →
    M.polyToF s0 * A + M.polyToF t0 * B = M.polyToF r0 →
    M.polyToF s1 * A + M.polyToF t1 * B = M.polyToF r1 →
    let (g, u, v) := polyExtGcdFuel K fuel r0 r1 s0 s1 t0 t1
    M.PolyValid g ∧ M.PolyValid u ∧ M.PolyValid v ∧
    M.polyToF u * A + M.polyToF v * B = M.polyToF g ∧
    (M.polyToF g ∣ M.polyToF r0) ∧ (M.polyToF g ∣ M.polyToF r1) ∧
    (∀ d, d ∣ M.polyToF r0 → d ∣ M.polyToF r1 → d ∣ M.polyToF g) ∧
    (M.polyToF r0 ≠ 0 ∨ M.polyToF r1 ≠ 0 → (M.polyToF g).Monic) := by
  intro fuel
  induction fuel with
  | zero =>
      intro r0 r1 s0 s1 t0 t1 hr0 hr1 hs0 _ ht0 _ hlen hbez0 _
      have hr1_0 : M.polyToF r1 = 0 :=
        (M.polyToF_eq_zero_iff hr1).mpr (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
      simp only [polyExtGcdFuel]
      set r0t := polyTrim K r0
      by_cases hr0e : r0t.isEmpty
      · simp only [hr0e, ↓reduceIte]
        have hr0_0 : M.polyToF r0 = 0 := (M.polyToF_eq_zero_iff hr0).mpr (List.isEmpty_iff.mp hr0e)
        exact ⟨M.polyValid_nil, M.polyValid_nil, M.polyValid_nil, by simp [polyToF],
          by rw [hr0_0]; exact dvd_zero _, by rw [hr1_0]; exact dvd_zero _,
          fun _ _ _ => dvd_zero _, fun h => by simp [hr0_0, hr1_0] at h⟩
      · simp only [hr0e, Bool.false_eq_true, ↓reduceIte]
        have hr0_ne : M.polyToF r0 ≠ 0 :=
          fun h0 => List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hr0e)
            ((M.polyToF_eq_zero_iff hr0).mp h0)
        have hr0t_v := M.polyValid_trim hr0
        have hc_v := M.valid_inv (M.polyValid_lc hr0t_v)
        have hc_eq : M.toF (K.inv (polyLC K r0t)) = (M.polyToF r0).leadingCoeff⁻¹ := by
          rw [M.toF_inv (M.polyValid_lc hr0t_v), M.polyToF_lc hr0t_v, M.polyToF_trim hr0]
        refine ⟨M.polyValid_scale hc_v hr0t_v, M.polyValid_scale hc_v hs0,
          M.polyValid_scale hc_v ht0, ?_, ?_, by rw [hr1_0]; exact dvd_zero _, ?_, ?_⟩
        · rw [M.polyToF_scale hc_v hs0, M.polyToF_scale hc_v ht0, M.polyToF_scale hc_v hr0t_v,
            M.polyToF_trim hr0, ← hbez0]; ring
        · rw [M.polyToF_scale hc_v hr0t_v, M.polyToF_trim hr0, hc_eq]
          exact ⟨Polynomial.C (M.polyToF r0).leadingCoeff, by
            rw [mul_comm (Polynomial.C _⁻¹ * _), ← mul_assoc, ← Polynomial.C_mul,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr0_ne), map_one, one_mul]⟩
        · intro d hd0 _
          rw [M.polyToF_scale hc_v hr0t_v, M.polyToF_trim hr0]; exact dvd_mul_of_dvd_right hd0 _
        · intro _
          rw [M.polyToF_scale hc_v hr0t_v, M.polyToF_trim hr0, hc_eq, Polynomial.Monic,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr0_ne)]
  | succ fuel ih =>
      intro r0 r1 s0 s1 t0 t1 hr0 hr1 hs0 hs1 ht0 ht1 hlen hbez0 hbez1
      simp only [polyExtGcdFuel]
      set r1t := polyTrim K r1
      by_cases hr1e : r1t.isEmpty
      · simp only [hr1e, ↓reduceIte]
        have hr1_0 : M.polyToF r1 = 0 := (M.polyToF_eq_zero_iff hr1).mpr (List.isEmpty_iff.mp hr1e)
        set r0t := polyTrim K r0
        by_cases hr0e : r0t.isEmpty
        · simp only [hr0e, ↓reduceIte]
          have hr0_0 : M.polyToF r0 = 0 := (M.polyToF_eq_zero_iff hr0).mpr (List.isEmpty_iff.mp hr0e)
          exact ⟨M.polyValid_nil, M.polyValid_nil, M.polyValid_nil, by simp [polyToF],
            by rw [hr0_0]; exact dvd_zero _, by rw [hr1_0]; exact dvd_zero _,
            fun _ _ _ => dvd_zero _, fun h => by simp [hr0_0, hr1_0] at h⟩
        · simp only [hr0e, Bool.false_eq_true, ↓reduceIte]
          have hr0_ne : M.polyToF r0 ≠ 0 :=
            fun h0 => List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hr0e)
              ((M.polyToF_eq_zero_iff hr0).mp h0)
          have hr0t_v := M.polyValid_trim hr0
          have hc_v := M.valid_inv (M.polyValid_lc hr0t_v)
          have hc_eq : M.toF (K.inv (polyLC K r0t)) = (M.polyToF r0).leadingCoeff⁻¹ := by
            rw [M.toF_inv (M.polyValid_lc hr0t_v), M.polyToF_lc hr0t_v, M.polyToF_trim hr0]
          refine ⟨M.polyValid_scale hc_v hr0t_v, M.polyValid_scale hc_v hs0,
            M.polyValid_scale hc_v ht0, ?_, ?_, by rw [hr1_0]; exact dvd_zero _, ?_, ?_⟩
          · rw [M.polyToF_scale hc_v hs0, M.polyToF_scale hc_v ht0, M.polyToF_scale hc_v hr0t_v,
              M.polyToF_trim hr0, ← hbez0]; ring
          · rw [M.polyToF_scale hc_v hr0t_v, M.polyToF_trim hr0, hc_eq]
            exact ⟨Polynomial.C (M.polyToF r0).leadingCoeff, by
              rw [mul_comm (Polynomial.C _⁻¹ * _), ← mul_assoc, ← Polynomial.C_mul,
                mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr0_ne), map_one, one_mul]⟩
          · intro d hd0 _
            rw [M.polyToF_scale hc_v hr0t_v, M.polyToF_trim hr0]; exact dvd_mul_of_dvd_right hd0 _
          · intro _
            rw [M.polyToF_scale hc_v hr0t_v, M.polyToF_trim hr0, hc_eq, Polynomial.Monic,
              Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr0_ne)]
      · simp only [hr1e, Bool.false_eq_true, ↓reduceIte]
        have hr1t_ne : r1t ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hr1e)
        have hr1t_v : M.PolyValid r1t := M.polyValid_trim hr1
        have hr1t_eq : M.polyToF r1t = M.polyToF r1 := M.polyToF_trim hr1
        have hr1_nz : M.polyToF r1 ≠ 0 := fun h0 => hr1t_ne ((M.polyToF_eq_zero_iff hr1).mp h0)
        have hdm := M.polyDivMod_spec hr0 hr1t_v (by rw [hr1t_eq]; exact hr1_nz)
        rcases hdm_eq : polyDivMod K r0 r1t with ⟨q, r2⟩
        rw [hdm_eq] at hdm
        have ⟨hq_v, hr2_v, hdiv, hr2_deg⟩ := hdm
        rw [hr1t_eq] at hdiv hr2_deg
        set s2 := polySub K s0 (polyMul K q s1)
        set t2 := polySub K t0 (polyMul K q t1)
        have hs2_v : M.PolyValid s2 := M.polyValid_sub hs0 (M.polyValid_mul hq_v hs1)
        have ht2_v : M.PolyValid t2 := M.polyValid_sub ht0 (M.polyValid_mul hq_v ht1)
        have hbez2 : M.polyToF s2 * A + M.polyToF t2 * B = M.polyToF r2 := by
          rw [M.polyToF_sub hs0 (M.polyValid_mul hq_v hs1), M.polyToF_mul hq_v hs1,
            M.polyToF_sub ht0 (M.polyValid_mul hq_v ht1), M.polyToF_mul hq_v ht1]
          linear_combination hbez0 - M.polyToF q * hbez1 - hdiv
        have hr2_len : (polyTrim K r2).length ≤ fuel := by
          by_cases hr20 : polyTrim K r2 = []
          · rw [hr20]; simp
          · have hr2_nz : M.polyToF r2 ≠ 0 := fun h0 => hr20 ((M.polyToF_eq_zero_iff hr2_v).mp h0)
            have hlt := hr2_deg.resolve_left hr2_nz
            have hdeg_r2 : (M.polyToF r2).natDegree = (polyTrim K r2).length - 1 := by
              rw [M.polyToF_natDegree hr2_v]; unfold polyDeg
              have : (polyTrim K r2).isEmpty = false := List.isEmpty_eq_false_iff.mpr hr20
              simp [this]
            have hdeg_r1 : (M.polyToF r1).natDegree = r1t.length - 1 := by
              rw [M.polyToF_natDegree hr1]; unfold polyDeg; simp [r1t, hr1e]
            have hpos : 0 < (polyTrim K r2).length := List.length_pos_iff.mpr hr20
            omega
        have hih := ih r1t r2 s1 s2 t1 t2 hr1t_v hr2_v hs1 hs2_v ht1 ht2_v hr2_len
          (by rw [hr1t_eq]; exact hbez1) hbez2
        rcases hrec : polyExtGcdFuel K fuel r1t r2 s1 s2 t1 t2 with ⟨g, u, v⟩
        rw [hrec] at hih
        dsimp only at hih ⊢
        rw [hr1t_eq] at hih
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, hih.2.2.2.2.1, ?_,
          fun _ => hih.2.2.2.2.2.2.2 (Or.inl hr1_nz)⟩
        · rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_right hih.2.2.2.2.1 _) hih.2.2.2.2.2.1
        · intro d hd0 hd1
          apply hih.2.2.2.2.2.2.1 d hd1
          have : M.polyToF r2 = M.polyToF r0 - M.polyToF q * M.polyToF r1 := by
            linear_combination hdiv
          rw [this]; exact dvd_sub hd0 (dvd_mul_of_dvd_right hd1 _)

lemma polyExtGcd_spec {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b) :
    let (g, u, v) := polyExtGcd K a b
    M.PolyValid g ∧ M.PolyValid u ∧ M.PolyValid v ∧
    M.polyToF u * M.polyToF a + M.polyToF v * M.polyToF b = M.polyToF g ∧
    (M.polyToF g ∣ M.polyToF a) ∧ (M.polyToF g ∣ M.polyToF b) ∧
    (∀ d, d ∣ M.polyToF a → d ∣ M.polyToF b → d ∣ M.polyToF g) ∧
    (M.polyToF a ≠ 0 ∨ M.polyToF b ≠ 0 → (M.polyToF g).Monic) := by
  unfold polyExtGcd
  have h := M.polyExtGcdFuel_spec (M.polyToF a) (M.polyToF b) ((polyTrim K b).length + 1)
    (polyTrim K a) (polyTrim K b) (polyOne K) [] [] (polyOne K)
    (M.polyValid_trim ha) (M.polyValid_trim hb) M.polyValid_one M.polyValid_nil
    M.polyValid_nil M.polyValid_one (by rw [polyTrim_idem]; omega)
    (by simp [M.polyToF_one, polyToF_nil, M.polyToF_trim ha])
    (by simp [M.polyToF_one, polyToF_nil, M.polyToF_trim hb])
  rwa [M.polyToF_trim ha, M.polyToF_trim hb] at h

lemma polyValid_deriv {p : Poly α} (hp : M.PolyValid p) : M.PolyValid (polyDeriv K p) := by
  cases p with
  | nil => exact M.polyValid_nil
  | cons _ rest =>
      apply M.polyValid_trim
      have haux : ∀ (idx : Nat) (l : Poly α), M.PolyValid l →
          M.PolyValid (polyDerivAux K idx l) := by
        intro idx l hl
        induction l generalizing idx with
        | nil => exact M.polyValid_nil
        | cons c rs ih =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hr
            · exact M.valid_mul (M.valid_ofNat idx) (hl c (by simp))
            · exact ih (idx + 1) (fun y hy => hl y (by simp [hy])) x hr
      exact haux 1 rest (fun y hy => hp y (by simp [hy]))

lemma polyToF_deriv {p : Poly α} (hp : M.PolyValid p) :
    M.polyToF (polyDeriv K p) = Polynomial.derivative (M.polyToF p) := by
  cases p with
  | nil => simp [polyDeriv, polyToF]
  | cons a rest =>
      have haux_v : ∀ (idx : Nat) (l : Poly α), M.PolyValid l →
          M.PolyValid (polyDerivAux K idx l) := by
        intro idx l hl
        induction l generalizing idx with
        | nil => exact M.polyValid_nil
        | cons c rs ih =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hr
            · exact M.valid_mul (M.valid_ofNat idx) (hl c (by simp))
            · exact ih (idx + 1) (fun y hy => hl y (by simp [hy])) x hr
      have hrest : M.PolyValid rest := fun y hy => hp y (by simp [hy])
      simp only [polyDeriv]
      rw [M.polyToF_trim (haux_v 1 rest hrest)]
      have hcoeff : ∀ (idx : Nat) (l : Poly α) (k : Nat), M.PolyValid l →
          (M.polyToF (polyDerivAux K idx l)).coeff k =
            match l[k]? with | some c => ((idx + k : Nat) : F) * M.toF c | none => 0 := by
        intro idx l k hl
        induction l generalizing idx k with
        | nil => simp [polyDerivAux, polyToF]
        | cons c rs ih =>
            cases k with
            | zero =>
                simp only [polyDerivAux, polyToF, Polynomial.coeff_add, Polynomial.coeff_C_zero,
                  Polynomial.coeff_X_mul_zero, add_zero, List.getElem?_cons_zero, Nat.add_zero]
                rw [M.toF_mul (M.valid_ofNat idx) (hl c (by simp)), M.toF_ofNat]
            | succ k =>
                simp only [polyDerivAux, polyToF, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                  zero_add, Polynomial.coeff_X_mul, List.getElem?_cons_succ]
                rw [ih (idx + 1) k (fun y hy => hl y (by simp [hy]))]
                have hadd : idx + 1 + k = idx + (k + 1) := by omega
                rw [hadd]
      apply Polynomial.ext
      intro k
      rw [hcoeff 1 rest k hrest, Polynomial.coeff_derivative, M.polyToF_coeff]
      simp only [List.getElem?_cons_succ]
      cases rest[k]? with
      | none => simp
      | some c => simp [Nat.add_comm 1 k, mul_comm, Nat.cast_add]

lemma polyValid_sqfreePart {p : Poly α} (hp : M.PolyValid p) :
    M.PolyValid (polySqfreePart K p) := by
  unfold polySqfreePart; dsimp only; split_ifs with h
  · exact M.polyValid_nil
  · have hpt := M.polyValid_trim hp
    have hg := (M.polyGcd_spec hpt (M.polyValid_deriv hpt)).1
    have hpt_ne : polyTrim K p ≠ [] :=
      List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
    have hpt_nz : M.polyToF (polyTrim K p) ≠ 0 := by
      rw [M.polyToF_trim hp]; exact fun h0 => hpt_ne ((M.polyToF_eq_zero_iff hp).mp h0)
    have hg_mon := (M.polyGcd_spec hpt (M.polyValid_deriv hpt)).2.2.2.2 (Or.inl hpt_nz)
    exact M.polyValid_monic (M.polyDivMod_spec hpt hg hg_mon.ne_zero).1

lemma polySqfreePart_spec [CharZero F] {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    M.PolyValid (polySqfreePart K p) ∧
    (M.polyToF (polySqfreePart K p)).Monic ∧
    (M.polyToF (polySqfreePart K p) ∣ M.polyToF p) ∧
    (∀ u : Polynomial F, Irreducible u →
      (u ∣ M.polyToF (polySqfreePart K p) ↔ u ∣ M.polyToF p)) ∧
    IsCoprime (M.polyToF (polySqfreePart K p)) (Polynomial.derivative (M.polyToF (polySqfreePart K p))) := by
  have hpt_ne : polyTrim K p ≠ [] := fun h => hp_nz ((M.polyToF_eq_zero_iff hp).mpr h)
  have hpt_v : M.PolyValid (polyTrim K p) := M.polyValid_trim hp
  have hpt_eq : M.polyToF (polyTrim K p) = M.polyToF p := M.polyToF_trim hp
  have ⟨hg_v, hg_dvd_p, hg_dvd_dp, hg_max, hg_mon_fn⟩ :=
    M.polyGcd_spec hpt_v (M.polyValid_deriv hpt_v)
  rw [M.polyToF_deriv hpt_v, hpt_eq] at hg_dvd_dp hg_max hg_mon_fn
  rw [hpt_eq] at hg_dvd_p
  have hg_mon : (M.polyToF (polyGcd K (polyTrim K p) (polyDeriv K (polyTrim K p)))).Monic :=
    hg_mon_fn (Or.inl hp_nz)
  have ⟨hq_v, hq_exact⟩ := M.polyDiv_exact hpt_v hg_v hg_mon.ne_zero (by rw [hpt_eq]; exact hg_dvd_p)
  rw [hpt_eq] at hq_exact
  set g := polyGcd K (polyTrim K p) (polyDeriv K (polyTrim K p))
  set q := polyDiv K (polyTrim K p) g
  have hq_nz : M.polyToF q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_exact; exact hp_nz hq_exact
  have hsf_def : polySqfreePart K p = polyMonic K q := by
    unfold polySqfreePart; simp [List.isEmpty_iff, hpt_ne, q, g]
  rw [hsf_def]
  have ⟨hsf_eq, hsf_mon⟩ := M.polyToF_monic hq_v hq_nz
  have hsf_dvd : M.polyToF (polyMonic K q) ∣ M.polyToF p := by
    refine ⟨Polynomial.C (M.polyToF q).leadingCoeff * M.polyToF g, ?_⟩
    rw [hsf_eq]
    calc M.polyToF p = M.polyToF g * M.polyToF q := hq_exact
      _ = (Polynomial.C (M.polyToF q).leadingCoeff⁻¹ * Polynomial.C (M.polyToF q).leadingCoeff) *
            (M.polyToF g * M.polyToF q) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_nz),
            map_one, one_mul]
      _ = Polynomial.C (M.polyToF q).leadingCoeff⁻¹ * M.polyToF q *
            (Polynomial.C (M.polyToF q).leadingCoeff * M.polyToF g) := by ring
  -- For any irreducible `u ∣ p`, `u ∣ q` and `¬ u^2 ∣ q`:
  have hmult : ∀ u : Polynomial F, Irreducible u → u ∣ M.polyToF p →
      u ∣ M.polyToF q ∧ ¬ u ^ 2 ∣ M.polyToF q := by
    intro u hu_irred hu_p
    have hu_deg_pos : 0 < u.natDegree := by
      by_contra h0; have hdeg0 : u.natDegree = 0 := by omega
      exact hu_irred.not_isUnit (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.mpr fun hc => hu_irred.ne_zero
          (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
    have hud_ne : Polynomial.derivative u ≠ 0 := by
      intro h0
      have hlc : (Polynomial.derivative u).coeff (u.natDegree - 1) =
          (u.natDegree : F) * u.leadingCoeff := by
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
    -- Factor out the highest power `u^k ∣ p` with `¬ u^(k+1) ∣ p`:
    obtain ⟨k, hk_pos, hk_dvd, hk_ndvd⟩ : ∃ k : ℕ, 1 ≤ k ∧ u ^ k ∣ M.polyToF p ∧ ¬ u ^ (k + 1) ∣ M.polyToF p := by
      have hbound : ∀ m : ℕ, u ^ m ∣ M.polyToF p → m ≤ (M.polyToF p).natDegree := by
        intro m hm
        have h1 := Polynomial.natDegree_le_of_dvd hm hp_nz
        rw [Polynomial.natDegree_pow] at h1
        have : m * 1 ≤ m * u.natDegree := Nat.mul_le_mul_left m hu_deg_pos
        omega
      -- Pick maximal `k` in `1 .. deg p`:
      suffices hmax : ∀ n : ℕ, 1 ≤ n → u ^ n ∣ M.polyToF p →
          ∃ k, n ≤ k ∧ u ^ k ∣ M.polyToF p ∧ ¬ u ^ (k + 1) ∣ M.polyToF p by
        obtain ⟨k, h1, h2, h3⟩ := hmax 1 (le_refl 1) (by simpa using hu_p)
        exact ⟨k, h1, h2, h3⟩
      intro n hn hdvd
      induction hrem : (M.polyToF p).natDegree - n generalizing n with
      | zero =>
          refine ⟨n, le_refl _, hdvd, fun hsucc => ?_⟩
          have := hbound (n + 1) hsucc; omega
      | succ d ih =>
          by_cases hsucc : u ^ (n + 1) ∣ M.polyToF p
          · obtain ⟨k, hk1, hk2, hk3⟩ := ih (n + 1) (by omega) hsucc (by omega)
            exact ⟨k, by omega, hk2, hk3⟩
          · exact ⟨n, le_refl _, hdvd, hsucc⟩
    obtain ⟨r, hr⟩ := hk_dvd
    have hu_ndvd_r : ¬ u ∣ r := fun ⟨w, hw⟩ => hk_ndvd ⟨w, by rw [hr, hw]; ring⟩
    have hdp : Polynomial.derivative (M.polyToF p) =
        Polynomial.C (k : F) * u ^ (k - 1) * Polynomial.derivative u * r +
        u ^ k * Polynomial.derivative r := by
      rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have huk1_dvd_g : u ^ (k - 1) ∣ M.polyToF g := by
      apply hg_max
      · exact dvd_trans (pow_dvd_pow u (by omega)) ⟨r, hr⟩
      · rw [hdp]
        apply dvd_add
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        · exact dvd_mul_of_dvd_left (pow_dvd_pow u (by omega)) _
    have huk_ndvd_g : ¬ u ^ k ∣ M.polyToF g := by
      intro hg_k
      have hdp_k : u ^ k ∣ Polynomial.derivative (M.polyToF p) := dvd_trans hg_k hg_dvd_dp
      rw [hdp] at hdp_k
      have hterm : u ^ k ∣ Polynomial.C (k : F) * u ^ (k - 1) * Polynomial.derivative u * r := by
        have : Polynomial.C (k : F) * u ^ (k - 1) * Polynomial.derivative u * r =
            (Polynomial.C (k : F) * u ^ (k - 1) * Polynomial.derivative u * r +
              u ^ k * Polynomial.derivative r) - u ^ k * Polynomial.derivative r := by ring
        rw [this]; exact dvd_sub hdp_k (dvd_mul_right _ _)
      have huk_eq : u ^ k = u ^ (k - 1) * u := by
        cases k with | zero => omega | succ m => simp [pow_succ]
      rw [huk_eq] at hterm
      have hterm' : u ∣ Polynomial.C (k : F) * Polynomial.derivative u * r := by
        obtain ⟨w, hw⟩ := hterm
        have hcancel : u ^ (k - 1) * (Polynomial.C (k : F) * Polynomial.derivative u * r) =
            u ^ (k - 1) * (u * w) := by linear_combination hw
        exact ⟨w, mul_left_cancel₀ (pow_ne_zero _ hu_irred.ne_zero) hcancel⟩
      rcases hu_irred.prime.dvd_or_dvd hterm' with h1 | h2
      · rcases hu_irred.prime.dvd_or_dvd h1 with hkC | hud
        · have hk_ne : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hunit : IsUnit (Polynomial.C (k : F)) := (isUnit_iff_ne_zero.mpr hk_ne).map Polynomial.C
          exact hu_irred.not_isUnit (isUnit_of_dvd_unit hkC hunit)
        · exact hu_ndvd_ud hud
      · exact hu_ndvd_r h2
    constructor
    · -- `u ∣ q`:
      obtain ⟨w, hw⟩ := huk1_dvd_g
      have hu_ndvd_w : ¬ u ∣ w := by
        intro ⟨w', hw'⟩; apply huk_ndvd_g
        refine ⟨w', ?_⟩
        rw [hw, hw']
        cases k with | zero => omega | succ m => simp [pow_succ]; ring
      have heq : u ^ (k - 1) * (u * r) = u ^ (k - 1) * (w * M.polyToF q) := by
        have huk_eq : u ^ (k - 1) * u = u ^ k := by
          cases k with | zero => omega | succ m => simp [pow_succ]
        calc u ^ (k - 1) * (u * r) = u ^ k * r := by rw [← mul_assoc, huk_eq]
          _ = M.polyToF p := hr.symm
          _ = M.polyToF g * M.polyToF q := hq_exact
          _ = u ^ (k - 1) * (w * M.polyToF q) := by rw [hw, mul_assoc]
      have hur : u * r = w * M.polyToF q := mul_left_cancel₀ (pow_ne_zero _ hu_irred.ne_zero) heq
      rcases hu_irred.prime.dvd_or_dvd ⟨r, hur.symm⟩ with h1 | h2
      · exact absurd h1 hu_ndvd_w
      · exact h2
    · -- `¬ u^2 ∣ q`:
      intro ⟨w2, hw2⟩
      obtain ⟨w1, hw1⟩ := huk1_dvd_g
      apply hk_ndvd
      refine ⟨w1 * w2, ?_⟩
      calc M.polyToF p = M.polyToF g * M.polyToF q := hq_exact
        _ = (u ^ (k - 1) * w1) * (u ^ 2 * w2) := by rw [hw1, hw2]
        _ = (u ^ (k - 1) * u ^ 2) * (w1 * w2) := by ring
        _ = u ^ (k + 1) * (w1 * w2) := by rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
  -- Coprimality of `sf` and `sf'` via EuclideanDomain.gcd:
  have hcop : IsCoprime (M.polyToF (polyMonic K q)) (Polynomial.derivative (M.polyToF (polyMonic K q))) := by
    classical
    have hgcd_unit : IsUnit (EuclideanDomain.gcd (M.polyToF (polyMonic K q))
        (Polynomial.derivative (M.polyToF (polyMonic K q)))) := by
      by_contra hnot_unit
      have hgcd_ne0 : EuclideanDomain.gcd (M.polyToF (polyMonic K q))
          (Polynomial.derivative (M.polyToF (polyMonic K q))) ≠ 0 := fun h0 =>
        hsf_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hgcd_ne0
      have hu_sf := dvd_trans hu_dvd (EuclideanDomain.gcd_dvd_left _ _)
      have hu_sfd := dvd_trans hu_dvd (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨w, hw⟩ := hu_sf
      have hu_deg_pos : 0 < u.natDegree := by
        by_contra h0; have hdeg0 : u.natDegree = 0 := by omega
        exact hu_irred.not_isUnit (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
          exact (isUnit_iff_ne_zero.mpr fun hc => hu_irred.ne_zero
            (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
      have hud_ne : Polynomial.derivative u ≠ 0 := by
        intro h0
        have hlc : (Polynomial.derivative u).coeff (u.natDegree - 1) =
            (u.natDegree : F) * u.leadingCoeff := by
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
        have hd : Polynomial.derivative (M.polyToF (polyMonic K q)) =
            Polynomial.derivative u * w + u * Polynomial.derivative w := by
          rw [hw, Polynomial.derivative_mul]
        rw [hd] at hu_sfd
        have h1 : u ∣ Polynomial.derivative u * w := by
          have : Polynomial.derivative u * w =
              (Polynomial.derivative u * w + u * Polynomial.derivative w) -
              u * Polynomial.derivative w := by ring
          rw [this]; exact dvd_sub hu_sfd (dvd_mul_right _ _)
        exact (hu_irred.prime.dvd_or_dvd h1).resolve_left hu_ndvd_ud
      obtain ⟨w', hw'⟩ := hu_dvd_w
      have hu2_q : u ^ 2 ∣ M.polyToF q := by
        refine ⟨Polynomial.C (M.polyToF q).leadingCoeff * w', ?_⟩
        have h1 : M.polyToF q = Polynomial.C (M.polyToF q).leadingCoeff * M.polyToF (polyMonic K q) := by
          rw [hsf_eq, ← mul_assoc, ← Polynomial.C_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq_nz), map_one, one_mul]
        conv_lhs => rw [h1, hw, hw']
        ring
      exact (hmult u hu_irred (dvd_trans ⟨w, hw⟩ hsf_dvd)).2 hu2_q
    obtain ⟨ug, hug⟩ := hgcd_unit
    refine ⟨ug.inv * EuclideanDomain.gcdA (M.polyToF (polyMonic K q))
      (Polynomial.derivative (M.polyToF (polyMonic K q))),
      ug.inv * EuclideanDomain.gcdB (M.polyToF (polyMonic K q))
      (Polynomial.derivative (M.polyToF (polyMonic K q))), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (M.polyToF (polyMonic K q))
      (Polynomial.derivative (M.polyToF (polyMonic K q)))
    calc ug.inv * EuclideanDomain.gcdA _ _ * M.polyToF (polyMonic K q) +
            ug.inv * EuclideanDomain.gcdB _ _ * Polynomial.derivative (M.polyToF (polyMonic K q))
        = ug.inv * (M.polyToF (polyMonic K q) * EuclideanDomain.gcdA _ _ +
            Polynomial.derivative (M.polyToF (polyMonic K q)) * EuclideanDomain.gcdB _ _) := by ring
      _ = ug.inv * ug := by rw [← hbez, ← hug]
      _ = 1 := ug.inv_val
  refine ⟨M.polyValid_monic hq_v, hsf_mon, hsf_dvd, ?_, hcop⟩
  intro u hu_irred
  exact ⟨fun hu => dvd_trans hu hsf_dvd, fun hu_p => by
    rw [hsf_eq]; exact dvd_mul_of_dvd_right (hmult u hu_irred hu_p).1 _⟩

/-! ## Section 4: Extension Field Model `extFieldModel` -/

/-- Model `extField K m` in `AdjoinRoot (M.polyToF m)` for irreducible `m`. -/
noncomputable def extFieldModel (m : Poly α) (hm_v : M.PolyValid m)
    [hm_fact : Fact (Irreducible (M.polyToF m))] :
    CompFieldModel (extField K m) (AdjoinRoot (M.polyToF m)) := by
  have hm_irred : Irreducible (M.polyToF m) := hm_fact.out
  have hm_nz : M.polyToF m ≠ 0 := hm_irred.ne_zero
  have hm_deg_pos : 0 < (M.polyToF m).natDegree := by
    by_contra h0; have hdeg0 : (M.polyToF m).natDegree = 0 := by omega
    exact hm_irred.not_isUnit (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (isUnit_iff_ne_zero.mpr fun hc => hm_nz
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero])).map Polynomial.C)
  let valid : Poly α → Prop := fun a =>
    M.PolyValid a ∧ (M.polyToF a = 0 ∨ (M.polyToF a).natDegree < (M.polyToF m).natDegree)
  let toE : Poly α → AdjoinRoot (M.polyToF m) := fun a =>
    AdjoinRoot.mk (M.polyToF m) (M.polyToF a)
  have hmk_eq_zero : ∀ {a}, valid a → (toE a = 0 ↔ M.polyToF a = 0) := by
    intro a ⟨_, ha_deg⟩
    change AdjoinRoot.mk (M.polyToF m) (M.polyToF a) = 0 ↔ M.polyToF a = 0
    rw [AdjoinRoot.mk_eq_zero]
    constructor
    · intro hdvd
      rcases ha_deg with h0 | hlt
      · exact h0
      · by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        omega
    · intro h0; rw [h0]; exact dvd_zero _
  refine {
    valid := valid
    toF := toE
    valid_zero := ⟨M.polyValid_nil, Or.inl rfl⟩
    toF_zero := by simp [toE, extField, polyToF]
    valid_one := ⟨M.polyValid_one, Or.inr (by
      change (M.polyToF (polyOne K)).natDegree < (M.polyToF m).natDegree
      rw [M.polyToF_one, Polynomial.natDegree_one]; exact hm_deg_pos)⟩
    toF_one := by simp [toE, extField, M.polyToF_one]
    valid_add := fun {a b} ⟨ha_v, ha_d⟩ ⟨hb_v, hb_d⟩ => by
      change valid (polyAdd K a b)
      refine ⟨M.polyValid_add ha_v hb_v, ?_⟩
      by_cases h0 : M.polyToF (polyAdd K a b) = 0
      · exact Or.inl h0
      · right; rw [M.polyToF_add ha_v hb_v]
        apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        apply max_lt
        · rcases ha_d with ha0 | hlt; · rw [ha0, Polynomial.natDegree_zero]; exact hm_deg_pos
          · exact hlt
        · rcases hb_d with hb0 | hlt; · rw [hb0, Polynomial.natDegree_zero]; exact hm_deg_pos
          · exact hlt
    toF_add := fun {a b} ⟨ha_v, _⟩ ⟨hb_v, _⟩ => by
      change AdjoinRoot.mk _ (M.polyToF (polyAdd K a b)) = _
      rw [M.polyToF_add ha_v hb_v, map_add]
    valid_sub := fun {a b} ⟨ha_v, ha_d⟩ ⟨hb_v, hb_d⟩ => by
      change valid (polySub K a b)
      refine ⟨M.polyValid_sub ha_v hb_v, ?_⟩
      by_cases h0 : M.polyToF (polySub K a b) = 0
      · exact Or.inl h0
      · right; rw [M.polyToF_sub ha_v hb_v]
        apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        apply max_lt
        · rcases ha_d with ha0 | hlt; · rw [ha0, Polynomial.natDegree_zero]; exact hm_deg_pos
          · exact hlt
        · rcases hb_d with hb0 | hlt; · rw [hb0, Polynomial.natDegree_zero]; exact hm_deg_pos
          · exact hlt
    toF_sub := fun {a b} ⟨ha_v, _⟩ ⟨hb_v, _⟩ => by
      change AdjoinRoot.mk _ (M.polyToF (polySub K a b)) = _
      rw [M.polyToF_sub ha_v hb_v, map_sub]
    valid_neg := fun {a} ⟨ha_v, ha_d⟩ => by
      change valid (polyNeg K a)
      refine ⟨M.polyValid_neg ha_v, ?_⟩
      rw [M.polyToF_neg ha_v, Polynomial.natDegree_neg]
      rcases ha_d with ha0 | hlt
      · exact Or.inl (by rw [ha0, neg_zero])
      · exact Or.inr hlt
    toF_neg := fun {a} ⟨ha_v, _⟩ => by
      change AdjoinRoot.mk _ (M.polyToF (polyNeg K a)) = _
      rw [M.polyToF_neg ha_v, map_neg]
    valid_mul := fun {a b} ⟨ha_v, _⟩ ⟨hb_v, _⟩ => by
      have ⟨hr_v, _, hr_deg⟩ := M.polyMod_spec (M.polyValid_mul ha_v hb_v) hm_v hm_nz
      exact ⟨hr_v, hr_deg⟩
    toF_mul := fun {a b} ⟨ha_v, _⟩ ⟨hb_v, _⟩ => by
      change AdjoinRoot.mk _ (M.polyToF (polyMod K (polyMul K a b) m)) = _
      have ⟨_, ⟨q, hdiv⟩, _⟩ := M.polyMod_spec (M.polyValid_mul ha_v hb_v) hm_v hm_nz
      rw [M.polyToF_mul ha_v hb_v] at hdiv
      have hsub : M.polyToF (polyMod K (polyMul K a b) m) = M.polyToF a * M.polyToF b - q * M.polyToF m := by
        linear_combination -hdiv
      rw [hsub, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
    valid_inv := fun {a} ⟨ha_v, _⟩ => by
      change valid (let (g, u, _) := polyExtGcd K a m;
        if polyDeg K g == 0 && !polyIsZero K g then polyMod K u m else [])
      have hspec := M.polyExtGcd_spec ha_v hm_v
      rcases h : polyExtGcd K a m with ⟨g, u, v⟩
      rw [h] at hspec
      dsimp only at hspec ⊢
      split_ifs
      · have ⟨hr_v, _, hr_deg⟩ := M.polyMod_spec hspec.2.1 hm_v hm_nz
        exact ⟨hr_v, hr_deg⟩
      · exact ⟨M.polyValid_nil, Or.inl rfl⟩
    toF_inv := fun {a} ha => by
      have ⟨ha_v, ha_d⟩ := ha
      change toE (let (g, u, _) := polyExtGcd K a m;
        if polyDeg K g == 0 && !polyIsZero K g then polyMod K u m else []) = (toE a)⁻¹
      have hspec := M.polyExtGcd_spec ha_v hm_v
      rcases h : polyExtGcd K a m with ⟨g, u, v⟩
      rw [h] at hspec
      dsimp only at hspec ⊢
      have ⟨hg_v, hu_v, hv_v, hbez, hg_a, hg_m, hg_max, hg_mon_fn⟩ := hspec
      have hg_mon := hg_mon_fn (Or.inr hm_nz)
      by_cases ha0 : M.polyToF a = 0
      · have hzero : toE a = 0 := (hmk_eq_zero ha).mpr ha0
        rw [hzero, inv_zero]
        -- Since `a = 0`, `g` is associate to `m` so `deg g = deg m ≥ 1`, hence `if` is false!
        have hm_dvd_g : M.polyToF m ∣ M.polyToF g := hg_max _ (by rw [ha0]; exact dvd_zero _) (dvd_refl _)
        have hdeg_g : (M.polyToF m).natDegree ≤ (M.polyToF g).natDegree :=
          Polynomial.natDegree_le_of_dvd hm_dvd_g hg_mon.ne_zero
        have hdeg_ne0 : polyDeg K g ≠ 0 := by rw [← M.polyToF_natDegree hg_v]; omega
        have hcond : (polyDeg K g == 0 && !polyIsZero K g) = false := by
          rw [beq_false_of_ne hdeg_ne0, Bool.false_and]
        rw [hcond, if_neg Bool.false_ne_true]
        simp [toE, polyToF]
      · have hnz : toE a ≠ 0 := mt (hmk_eq_zero ha).mp ha0
        -- Since `m` is irreducible and `¬ m ∣ a`, `g` is a monic unit, hence `g = 1`!
        have hm_ndvd_a : ¬ M.polyToF m ∣ M.polyToF a := fun hdvd =>
          hnz (AdjoinRoot.mk_eq_zero.mpr hdvd)
        have hg_unit : IsUnit (M.polyToF g) := by
          obtain ⟨w, hw⟩ := hg_m
          rcases hm_irred.isUnit_or_isUnit hw with hu | hu
          · exact hu
          · exfalso; apply hm_ndvd_a
            have : M.polyToF m ∣ M.polyToF g := by
              obtain ⟨uw, huw⟩ := hu
              refine ⟨uw.inv, ?_⟩
              rw [hw, ← huw, mul_assoc, uw.val_inv, mul_one]
            exact dvd_trans this hg_a
        have hg1 : M.polyToF g = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero hg_mon (Polynomial.natDegree_eq_zero_of_isUnit hg_unit)
        have hdeg0 : polyDeg K g = 0 := by rw [← M.polyToF_natDegree hg_v, hg1, Polynomial.natDegree_one]
        have hnz_b : polyIsZero K g = false := by
          by_contra h1
          have := (M.polyIsZero_iff hg_v).mp (Bool.eq_true_of_not_eq_false h1)
          rw [hg1] at this; exact one_ne_zero this
        have hcond : (polyDeg K g == 0 && !polyIsZero K g) = true := by
          simp [hdeg0, hnz_b]
        rw [hcond, if_pos rfl]
        have ⟨_, ⟨q, hdiv⟩, _⟩ := M.polyMod_spec hu_v hm_v hm_nz
        have hmod_eq : toE (polyMod K u m) = AdjoinRoot.mk (M.polyToF m) (M.polyToF u) := by
          have : M.polyToF (polyMod K u m) = M.polyToF u - q * M.polyToF m := by
            linear_combination -hdiv
          change AdjoinRoot.mk _ _ = _
          rw [this, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
        rw [hmod_eq]
        apply eq_inv_of_mul_eq_one_left
        change AdjoinRoot.mk (M.polyToF m) (M.polyToF u) * AdjoinRoot.mk (M.polyToF m) (M.polyToF a) = 1
        rw [← map_mul]
        have : M.polyToF u * M.polyToF a = 1 - M.polyToF v * M.polyToF m := by
          linear_combination hbez + hg1
        rw [this, map_sub, map_one, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
    isZero_iff := fun {a} ha => by
      change polyIsZero K a = true ↔ toE a = 0
      rw [M.polyIsZero_iff ha.1, hmk_eq_zero ha]
    eq_iff := fun {a b} ha hb => by
      change polyEq K a b = true ↔ toE a = toE b
      rw [M.polyEq_iff ha.1 hb.1]
      constructor
      · intro h; simp [toE, h]
      · intro h
        have hsub : toE (polySub K a b) = 0 := by
          change AdjoinRoot.mk _ (M.polyToF (polySub K a b)) = 0
          rw [M.polyToF_sub ha.1 hb.1, map_sub, sub_eq_zero]; exact h
        have hsub_v : valid (polySub K a b) := by
          refine ⟨M.polyValid_sub ha.1 hb.1, ?_⟩
          by_cases h0 : M.polyToF (polySub K a b) = 0
          · exact Or.inl h0
          · right; rw [M.polyToF_sub ha.1 hb.1]
            apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            apply max_lt
            · rcases ha.2 with h1 | h1; · rw [h1, Polynomial.natDegree_zero]; exact hm_deg_pos
              · exact h1
            · rcases hb.2 with h1 | h1; · rw [h1, Polynomial.natDegree_zero]; exact hm_deg_pos
              · exact h1
        have := (hmk_eq_zero hsub_v).mp hsub
        rw [M.polyToF_sub ha.1 hb.1, sub_eq_zero] at this
        exact this
  }

/-! ## Section 5: Generic Lagrange Interpolation `lagrangeInterpGen` -/

lemma lagrangeBasisGen_spec (pts : List (α × α))
    (hpts : ∀ p ∈ pts, M.valid p.1 ∧ M.valid p.2)
    (hdist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → M.toF (pts[i]).1 ≠ M.toF (pts[j]).1)
    (i : Nat) (hi : i < pts.length) :
    let xi := (pts[i]).1
    let basis := (List.range pts.length).foldl (fun prod j =>
      if j == i then prod
      else match pts.drop j with
        | (xj, _) :: _ =>
            let denom := K.inv (K.sub xi xj)
            polyMul K prod [K.mul (K.neg xj) denom, denom]
        | [] => prod) (polyOne K)
    M.PolyValid basis ∧
    (M.polyToF basis).natDegree < pts.length ∧
    (∀ k (hk : k < pts.length),
      (M.polyToF basis).eval (M.toF (pts[k]).1) = if k = i then 1 else 0) := by
  intro xi basis
  have hxi_v : M.valid xi := (hpts _ (List.getElem_mem hi)).1
  suffices hacc : ∀ (l : List Nat) (init : Poly α),
      (∀ j ∈ l, j < pts.length) → M.PolyValid init →
      let b := l.foldl (fun prod j =>
        if j == i then prod
        else match pts.drop j with
          | (xj, _) :: _ =>
              let denom := K.inv (K.sub xi xj)
              polyMul K prod [K.mul (K.neg xj) denom, denom]
          | [] => prod) init
      M.PolyValid b ∧
      (M.polyToF b).natDegree ≤ (M.polyToF init).natDegree + (l.filter (· ≠ i)).length ∧
      (∀ x : F, (M.polyToF b).eval x =
        (M.polyToF init).eval x *
          (l.filter (· ≠ i)).foldl (fun acc j =>
            if hj : j < pts.length then
              acc * ((x - M.toF (pts[j]).1) * (M.toF xi - M.toF (pts[j]).1)⁻¹)
            else acc) 1) by
    have h := hacc (List.range pts.length) (polyOne K)
      (fun j hj => List.mem_range.mp hj) M.polyValid_one
    refine ⟨h.1, ?_, ?_⟩
    · have h1 := h.2.1
      rw [M.polyToF_one, Polynomial.natDegree_one, zero_add] at h1
      have hlt : ((List.range pts.length).filter (· ≠ i)).length < pts.length := by
        have hlen := List.length_filter_lt_length_iff_exists (p := (· ≠ i))
          (l := List.range pts.length)
        rw [List.length_range] at hlen
        exact hlen.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
      exact lt_of_le_of_lt h1 hlt
    · intro k hk
      have hev := h.2.2 (M.toF (pts[k]).1)
      rw [M.polyToF_one, Polynomial.eval_one, one_mul] at hev
      rw [hev]
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl]
        have hprod1 : ∀ (m : List Nat) (acc : F),
            (∀ j ∈ m, j < pts.length ∧ j ≠ k) →
            m.foldl (fun acc j =>
              if hj : j < pts.length then
                acc * ((M.toF (pts[k]).1 - M.toF (pts[j]).1) *
                  (M.toF xi - M.toF (pts[j]).1)⁻¹)
              else acc) acc = acc := by
          intro m acc hm
          induction m generalizing acc with
          | nil => rfl
          | cons j rest ih =>
              simp only [List.foldl_cons]
              have ⟨hj_lt, hj_ne⟩ := hm j (by simp)
              rw [dif_pos hj_lt]
              have hne : M.toF xi - M.toF (pts[j]).1 ≠ 0 :=
                sub_ne_zero.mpr (hdist k j hi hj_lt (Ne.symm hj_ne))
              rw [mul_inv_cancel₀ hne, mul_one]
              exact ih acc (fun j' hj' => hm j' (by simp [hj']))
        exact hprod1 _ 1 (fun j hj => by
          have ⟨hjl, hjne⟩ := List.mem_filter.mp hj
          exact ⟨List.mem_range.mp hjl, of_decide_eq_true hjne⟩)
      · rw [if_neg hki]
        have hk_filt : k ∈ (List.range pts.length).filter (· ≠ i) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true hki⟩
        have hfold_zero : ∀ (m : List Nat) (acc : F), k ∈ m →
            m.foldl (fun acc j =>
              if hj : j < pts.length then
                acc * ((M.toF (pts[k]).1 - M.toF (pts[j]).1) *
                  (M.toF xi - M.toF (pts[j]).1)⁻¹)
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
                | cons j' r' ihr => simp only [List.foldl_cons]; split_ifs <;> simp [ihr]
              · exact ih _ hrest
        exact hfold_zero _ 1 hk_filt
  intro l
  induction l with
  | nil => intro init _ hinit; simp [hinit]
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
        rw [List.drop_eq_getElem_cons hj_lt]
        set xj := (pts[j]).1
        have hxj_v : M.valid xj := (hpts _ (List.getElem_mem hj_lt)).1
        set denom := K.inv (K.sub xi xj)
        have hdenom_v : M.valid denom := M.valid_inv (M.valid_sub hxi_v hxj_v)
        have hfac_v : M.PolyValid [K.mul (K.neg xj) denom, denom] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact M.valid_mul (M.valid_neg hxj_v) hdenom_v
          · exact hdenom_v
        have hstep_v := M.polyValid_mul hinit hfac_v
        have hih := ih _ hrest hstep_v
        refine ⟨hih.1, ?_, ?_⟩
        · have hdeg_fac : (M.polyToF [K.mul (K.neg xj) denom, denom]).natDegree ≤ 1 := by
            have : M.polyToF [K.mul (K.neg xj) denom, denom] =
                Polynomial.C (M.toF (K.mul (K.neg xj) denom)) +
                Polynomial.C (M.toF denom) * Polynomial.X := by simp [polyToF]
            rw [this]
            calc (Polynomial.C (M.toF (K.mul (K.neg xj) denom)) +
                    Polynomial.C (M.toF denom) * Polynomial.X).natDegree
                ≤ max (Polynomial.C (M.toF (K.mul (K.neg xj) denom))).natDegree
                    (Polynomial.C (M.toF denom) * Polynomial.X).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ max 0 (0 + 1) := by
                  apply max_le_max (by simp)
                  calc (Polynomial.C (M.toF denom) * Polynomial.X).natDegree
                      ≤ (Polynomial.C (M.toF denom)).natDegree + Polynomial.X.natDegree :=
                        Polynomial.natDegree_mul_le
                    _ = 0 + 1 := by simp
              _ = 1 := by simp
          have hdeg_mul : (M.polyToF (polyMul K init [K.mul (K.neg xj) denom, denom])).natDegree ≤
              (M.polyToF init).natDegree + 1 := by
            rw [M.polyToF_mul hinit hfac_v]
            exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hdeg_fac _)
          have h1 := hih.2.1
          simp only [List.length_cons]
          exact le_trans h1 (by omega)
        · intro x
          rw [hih.2.2 x, M.polyToF_mul hinit hfac_v, Polynomial.eval_mul]
          simp only [List.foldl_cons, dif_pos hj_lt, one_mul]
          have hfac_eval : (M.polyToF [K.mul (K.neg xj) denom, denom]).eval x =
              (x - M.toF xj) * (M.toF xi - M.toF xj)⁻¹ := by
            simp only [polyToF, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_X, mul_zero, add_zero]
            rw [M.toF_mul (M.valid_neg hxj_v) hdenom_v, M.toF_neg hxj_v,
              M.toF_inv (M.valid_sub hxi_v hxj_v), M.toF_sub hxi_v hxj_v]
            ring
          rw [hfac_eval]
          have hfold_mul : ∀ (m : List Nat) (a b : F),
              m.foldl (fun acc j' =>
                if hj' : j' < pts.length then
                  acc * ((x - M.toF (pts[j']).1) * (M.toF xi - M.toF (pts[j']).1)⁻¹)
                else acc) (a * b) =
              a * m.foldl (fun acc j' =>
                if hj' : j' < pts.length then
                  acc * ((x - M.toF (pts[j']).1) * (M.toF xi - M.toF (pts[j']).1)⁻¹)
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
            ((x - M.toF xj) * (M.toF xi - M.toF xj)⁻¹) 1
          rw [mul_one] at hmul_eq
          change (M.polyToF init).eval x * ((x - M.toF xj) * (M.toF xi - M.toF xj)⁻¹) * _ = _
          rw [mul_assoc, ← hmul_eq]

/-- Specification of generic Lagrange interpolation `lagrangeInterpGen`. -/
theorem lagrangeInterpGen_spec (pts : List (α × α))
    (hpts : ∀ p ∈ pts, M.valid p.1 ∧ M.valid p.2)
    (hdist : ∀ i j (hi : i < pts.length) (hj : j < pts.length),
      i ≠ j → M.toF (pts[i]).1 ≠ M.toF (pts[j]).1)
    (hne : 0 < pts.length) :
    M.PolyValid (lagrangeInterpGen K pts) ∧
    (M.polyToF (lagrangeInterpGen K pts)).natDegree < pts.length ∧
    (∀ k (hk : k < pts.length),
      (M.polyToF (lagrangeInterpGen K pts)).eval (M.toF (pts[k]).1) = M.toF (pts[k]).2) := by
  unfold lagrangeInterpGen
  dsimp only
  suffices hgen : ∀ (l : List Nat) (init : Poly α),
      (∀ i ∈ l, i < pts.length) → l.Nodup → M.PolyValid init →
      (M.polyToF init).natDegree < pts.length →
      let res := l.foldl (fun acc i =>
        match pts.drop i with
        | (xi, yi) :: _ =>
            let basis := (List.range pts.length).foldl (fun prod j =>
              if j == i then prod
              else match pts.drop j with
                | (xj, _) :: _ =>
                    let denom := K.inv (K.sub xi xj)
                    polyMul K prod [K.mul (K.neg xj) denom, denom]
                | [] => prod) (polyOne K)
            polyAdd K acc (polyScale K yi basis)
        | [] => acc) init
      M.PolyValid res ∧
      (M.polyToF res).natDegree < pts.length ∧
      (∀ k (hk : k < pts.length),
        (M.polyToF res).eval (M.toF (pts[k]).1) =
          (M.polyToF init).eval (M.toF (pts[k]).1) +
            if k ∈ l then M.toF (pts[k]).2 else 0) by
    have h := hgen (List.range pts.length) [] (fun i hi => List.mem_range.mp hi)
      List.nodup_range M.polyValid_nil (by simp [polyToF, hne])
    refine ⟨h.1, h.2.1, fun k hk => ?_⟩
    have hev := h.2.2 k hk
    rw [polyToF_nil, Polynomial.eval_zero, zero_add, if_pos (List.mem_range.mpr hk)] at hev
    exact hev
  intro l
  induction l with
  | nil => intro init _ _ hinit hdeg; simp [hinit, hdeg]
  | cons i rest ih =>
      intro init hl hnodup hinit hdeg
      have hi : i < pts.length := hl i (by simp)
      have hrest : ∀ j ∈ rest, j < pts.length := fun j hj => hl j (by simp [hj])
      have ⟨hi_not_mem, hnodup_rest⟩ := List.nodup_cons.mp hnodup
      simp only [List.foldl_cons]
      rw [List.drop_eq_getElem_cons hi]
      have ⟨hb_v, hb_deg, hb_ev⟩ := M.lagrangeBasisGen_spec pts hpts hdist i hi
      set basis := (List.range pts.length).foldl (fun prod j =>
        if j == i then prod
        else match pts.drop j with
          | (xj, _) :: _ =>
              let denom := K.inv (K.sub (pts[i]).1 xj)
              polyMul K prod [K.mul (K.neg xj) denom, denom]
          | [] => prod) (polyOne K)
      have hyi_v : M.valid (pts[i]).2 := (hpts _ (List.getElem_mem hi)).2
      have hsc_v := M.polyValid_scale hyi_v hb_v
      have hnext_v := M.polyValid_add hinit hsc_v
      have hnext_deg : (M.polyToF (polyAdd K init (polyScale K (pts[i]).2 basis))).natDegree <
          pts.length := by
        rw [M.polyToF_add hinit hsc_v, M.polyToF_scale hyi_v hb_v]
        exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          (max_lt hdeg (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hb_deg))
      have hih := ih _ hrest hnodup_rest hnext_v hnext_deg
      refine ⟨hih.1, hih.2.1, fun k hk => ?_⟩
      have hev := hih.2.2 k hk
      rw [M.polyToF_add hinit hsc_v, M.polyToF_scale hyi_v hb_v,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hb_ev k hk] at hev
      rw [hev]
      by_cases hki : k = i
      · subst hki; simp [hi_not_mem]
      · simp only [hki, ↓reduceIte, mul_zero, add_zero, List.mem_cons, false_or]

/-! ## Section 6: Resultant Specification `polyResultant_spec` -/

/-- Algebraic resultant of two polynomials `p, q ∈ F[X]` computed in an algebraically closed
field `Ω` containing `F`: `lc(p)^deg(q) * ∏_{α ∈ roots(p)} q(α)` (or `0` if `p = 0 ∨ q = 0`). -/
noncomputable def algResultant {Ω : Type*} [Field Ω] (ι : F →+* Ω) (p q : Polynomial F) : Ω := by
  classical
  exact if p = 0 ∨ q = 0 then 0
  else ι p.leadingCoeff ^ q.natDegree *
    ((p.map ι).roots.map (fun r => (q.map ι).eval r)).prod

lemma algResultant_swap {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    (p q : Polynomial F) :
    algResultant ι p q = (-1 : Ω) ^ (p.natDegree * q.natDegree) * algResultant ι q p := by
  classical
  unfold algResultant
  by_cases hpq : p = 0 ∨ q = 0
  · rw [if_pos hpq, if_pos hpq.symm, mul_zero]
  · rw [if_neg hpq, if_neg (mt Or.symm hpq)]
    push Not at hpq
    have hp_map_ne : p.map ι ≠ 0 := Polynomial.map_ne_zero hpq.1
    have hq_map_ne : q.map ι ≠ 0 := Polynomial.map_ne_zero hpq.2
    have hsplit_p := IsAlgClosed.splits (p.map ι)
    have hsplit_q := IsAlgClosed.splits (q.map ι)
    have hp_eq := hsplit_p.eq_prod_roots
    have hq_eq := hsplit_q.eq_prod_roots
    have hdeg_p : (p.map ι).roots.card = p.natDegree := by
      rw [← hsplit_p.natDegree_eq_card_roots,
        Polynomial.natDegree_map_eq_of_injective ι.injective]
    have hdeg_q : (q.map ι).roots.card = q.natDegree := by
      rw [← hsplit_q.natDegree_eq_card_roots,
        Polynomial.natDegree_map_eq_of_injective ι.injective]
    have hlc_p : (p.map ι).leadingCoeff = ι p.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective ι.injective p
    have hlc_q : (q.map ι).leadingCoeff = ι q.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective ι.injective q
    -- Expand `∏_{r ∈ roots p} q(r)` using `q = lc(q) * ∏_{s ∈ roots q} (X - s)`:
    have hprod_p : ((p.map ι).roots.map (fun r => (q.map ι).eval r)).prod =
        ι q.leadingCoeff ^ p.natDegree *
          ((p.map ι).roots.map fun r => ((q.map ι).roots.map fun s => r - s).prod).prod := by
      have hev : ∀ r : Ω, (q.map ι).eval r =
          ι q.leadingCoeff * ((q.map ι).roots.map fun s => r - s).prod := by
        intro r
        conv_lhs => rw [hq_eq]
        rw [Polynomial.eval_mul, Polynomial.eval_C, hlc_q, Polynomial.eval_multiset_prod,
          Multiset.map_map]
        congr 2; ext s; simp
      simp_rw [hev]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hdeg_p]
    have hprod_q : ((q.map ι).roots.map (fun s => (p.map ι).eval s)).prod =
        ι p.leadingCoeff ^ q.natDegree *
          ((q.map ι).roots.map fun s => ((p.map ι).roots.map fun r => s - r).prod).prod := by
      have hev : ∀ s : Ω, (p.map ι).eval s =
          ι p.leadingCoeff * ((p.map ι).roots.map fun r => s - r).prod := by
        intro s
        conv_lhs => rw [hp_eq]
        rw [Polynomial.eval_mul, Polynomial.eval_C, hlc_p, Polynomial.eval_multiset_prod,
          Multiset.map_map]
        congr 2; ext r; simp
      simp_rw [hev]
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hdeg_q]
    -- Double product swap with `r - s = (-1) * (s - r)`:
    have hdouble : ∀ (A B : Multiset Ω),
        (A.map fun r => (B.map fun s => r - s).prod).prod =
        (-1 : Ω) ^ (A.card * B.card) * (B.map fun s => (A.map fun r => s - r).prod).prod := by
      intro A B
      induction A using Multiset.induction with
      | empty => simp
      | cons a A ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
          have hneg : (B.map fun s => a - s).prod = (-1 : Ω) ^ B.card * (B.map fun s => s - a).prod := by
            have : (fun s : Ω => a - s) = (fun s : Ω => (-1 : Ω) * (s - a)) := by ext s; ring
            rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          have hpull : (B.map fun s => (s - a) * (A.map fun r => s - r).prod).prod =
              (B.map fun s => s - a).prod * (B.map fun s => (A.map fun r => s - r).prod).prod :=
            Multiset.prod_map_mul
          rw [hneg, hpull, show (A.card + 1) * B.card = B.card + A.card * B.card by ring, pow_add]
          ring
    rw [hprod_p, hprod_q, hdouble, hdeg_p, hdeg_q]
    ring

/-- Specification of `polyResultantFuel`: matches `algResultant ι (M.polyToF a) (M.polyToF b)`
in any algebraically closed extension `Ω` of `F`. -/
lemma polyResultantFuel_spec {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω) :
    ∀ (fuel : ℕ) (a b : Poly α), M.PolyValid a → M.PolyValid b →
    (polyTrim K b).length + 1 ≤ fuel →
    M.valid (polyResultantFuel K fuel a b) ∧
    ι (M.toF (polyResultantFuel K fuel a b)) = algResultant ι (M.polyToF a) (M.polyToF b) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
      intro a b ha hb hlen
      simp only [polyResultantFuel]
      set at' := polyTrim K a
      set bt := polyTrim K b
      have hat_v := M.polyValid_trim ha
      have hbt_v := M.polyValid_trim hb
      have hat_eq : M.polyToF at' = M.polyToF a := M.polyToF_trim ha
      have hbt_eq : M.polyToF bt = M.polyToF b := M.polyToF_trim hb
      by_cases hab_e : (at'.isEmpty || bt.isEmpty) = true
      · simp only [hab_e, ↓reduceIte]
        have hab0 : M.polyToF a = 0 ∨ M.polyToF b = 0 := by
          rcases Bool.or_eq_true_iff.mp hab_e with h1 | h2
          · exact Or.inl ((M.polyToF_eq_zero_iff ha).mpr (List.isEmpty_iff.mp h1))
          · exact Or.inr ((M.polyToF_eq_zero_iff hb).mpr (List.isEmpty_iff.mp h2))
        exact ⟨M.valid_zero, by rw [M.toF_zero, map_zero, algResultant, if_pos hab0]⟩
      · simp only [hab_e, Bool.false_eq_true, ↓reduceIte]
        have hat_ne : at' ≠ [] := fun h => hab_e (by simp [h])
        have hbt_ne : bt ≠ [] := fun h => hab_e (by simp [h])
        have ha_nz : M.polyToF a ≠ 0 := fun h0 => hat_ne ((M.polyToF_eq_zero_iff ha).mp h0)
        have hb_nz : M.polyToF b ≠ 0 := fun h0 => hbt_ne ((M.polyToF_eq_zero_iff hb).mp h0)
        have hda : (M.polyToF a).natDegree = at'.length - 1 := by
          rw [M.polyToF_natDegree ha]; unfold polyDeg
          simp [at', List.isEmpty_eq_false_iff.mpr hat_ne]
        have hdb : (M.polyToF b).natDegree = bt.length - 1 := by
          rw [M.polyToF_natDegree hb]; unfold polyDeg
          simp [bt, List.isEmpty_eq_false_iff.mpr hbt_ne]
        by_cases hdb0 : (bt.length - 1 == 0) = true
        · simp only [hdb0, ↓reduceIte]
          have hdb_eq0 : (M.polyToF b).natDegree = 0 := by rw [hdb]; exact beq_iff_eq.mp hdb0
          have hb_C : M.polyToF b = Polynomial.C (M.polyToF b).leadingCoeff := by
            conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdb_eq0]
            rw [Polynomial.leadingCoeff, hdb_eq0]
          refine ⟨M.valid_pow (M.polyValid_lc hbt_v) _, ?_⟩
          rw [M.toF_pow (M.polyValid_lc hbt_v), M.polyToF_lc hbt_v, hbt_eq, map_pow, algResultant,
            if_neg (not_or.mpr ⟨ha_nz, hb_nz⟩), hdb_eq0, pow_zero, one_mul]
          have hsplit_a := IsAlgClosed.splits ((M.polyToF a).map ι)
          have hcard : ((M.polyToF a).map ι).roots.card = (M.polyToF a).natDegree := by
            rw [← hsplit_a.natDegree_eq_card_roots,
              Polynomial.natDegree_map_eq_of_injective ι.injective]
          conv_rhs => rw [hb_C, Polynomial.map_C]
          simp [Multiset.map_const', hcard, hda]
        · simp only [hdb0, Bool.false_eq_true, ↓reduceIte]
          by_cases hda0 : (at'.length - 1 == 0) = true
          · simp only [hda0, ↓reduceIte]
            have hda_eq0 : (M.polyToF a).natDegree = 0 := by rw [hda]; exact beq_iff_eq.mp hda0
            have ha_C : M.polyToF a = Polynomial.C (M.polyToF a).leadingCoeff := by
              conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hda_eq0]
              rw [Polynomial.leadingCoeff, hda_eq0]
            refine ⟨M.valid_pow (M.polyValid_lc hat_v) _, ?_⟩
            rw [M.toF_pow (M.polyValid_lc hat_v), M.polyToF_lc hat_v, hat_eq, map_pow, algResultant,
              if_neg (not_or.mpr ⟨ha_nz, hb_nz⟩)]
            conv_rhs => rw [ha_C, Polynomial.map_C]
            simp [Polynomial.roots_C, hdb]
          · simp only [hda0, Bool.false_eq_true, ↓reduceIte]
            set r := polyMod K at' bt
            have ⟨hr_v, ⟨q, hdiv⟩, hr_deg⟩ := M.polyMod_spec hat_v hbt_v (by rw [hbt_eq]; exact hb_nz)
            rw [hat_eq, hbt_eq] at hdiv
            rw [hbt_eq] at hr_deg
            by_cases hre : (polyTrim K r).isEmpty = true
            · simp only [hre, ↓reduceIte]
              have hr0 : M.polyToF r = 0 := (M.polyToF_eq_zero_iff hr_v).mpr (List.isEmpty_iff.mp hre)
              rw [hr0, add_zero] at hdiv
              refine ⟨M.valid_zero, ?_⟩
              rw [M.toF_zero, map_zero, algResultant_swap, algResultant,
                if_neg (not_or.mpr ⟨hb_nz, ha_nz⟩)]
              -- Since `b ∣ a` and `deg b ≥ 1`, `b` has a root `s` in `Ω`, and `a(s) = 0`:
              have hdb_pos : 0 < ((M.polyToF b).map ι).natDegree := by
                rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hdb]
                have hne : bt.length - 1 ≠ 0 := fun h => hdb0 (beq_iff_eq.mpr h)
                omega
              obtain ⟨s, hs⟩ := IsAlgClosed.exists_root ((M.polyToF b).map ι) (by
                intro hdeg; rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hb_nz)] at hdeg
                have h0 : ((M.polyToF b).map ι).natDegree = 0 := WithBot.coe_eq_coe.mp hdeg
                omega)
              have hs_mem : s ∈ ((M.polyToF b).map ι).roots :=
                (Polynomial.mem_roots (Polynomial.map_ne_zero hb_nz)).mpr hs
              have h0_mem : (0 : Ω) ∈ (((M.polyToF b).map ι).roots.map
                  fun x => ((M.polyToF a).map ι).eval x) := by
                refine Multiset.mem_map.mpr ⟨s, hs_mem, ?_⟩
                rw [hdiv, Polynomial.map_mul, Polynomial.eval_mul, hs, mul_zero]
              rw [Multiset.prod_eq_zero h0_mem, mul_zero, mul_zero]
            · simp only [hre, Bool.false_eq_true, ↓reduceIte]
              have hr_ne : polyTrim K r ≠ [] :=
                List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hre)
              have hr_nz : M.polyToF r ≠ 0 := fun h0 => hr_ne ((M.polyToF_eq_zero_iff hr_v).mp h0)
              have hdr : (M.polyToF r).natDegree = (polyTrim K r).length - 1 := by
                rw [M.polyToF_natDegree hr_v]; unfold polyDeg
                change (if (polyTrim K r).isEmpty then 0 else (polyTrim K r).length - 1) = _
                simp [hre]
              have hr_lt : (M.polyToF r).natDegree < (M.polyToF b).natDegree :=
                hr_deg.resolve_left hr_nz
              have hr_len : (polyTrim K r).length + 1 ≤ fuel := by
                have hpos : 0 < (polyTrim K r).length := List.length_pos_iff.mpr hr_ne
                omega
              have ⟨hrec_v, hrec_eq⟩ := ih bt r hbt_v hr_v hr_len
              rw [hbt_eq] at hrec_eq
              set sign := if ((at'.length - 1) * (bt.length - 1)) % 2 == 1 then K.neg K.one else K.one
              have hsign_v : M.valid sign := by
                dsimp only [sign]; split_ifs
                · exact M.valid_neg M.valid_one
                · exact M.valid_one
              have hsign_eq : ι (M.toF sign) = (-1 : Ω) ^ ((M.polyToF a).natDegree * (M.polyToF b).natDegree) := by
                rw [hda, hdb]; dsimp only [sign]
                rcases Nat.mod_two_eq_zero_or_one ((at'.length - 1) * (bt.length - 1)) with hmod | hmod
                · have hne : (((at'.length - 1) * (bt.length - 1)) % 2 == 1) = false := by simp [hmod]
                  rw [hne, if_neg Bool.false_ne_true, M.toF_one, map_one]
                  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
                  rw [hk, pow_mul, neg_one_sq, one_pow]
                · have heq : (((at'.length - 1) * (bt.length - 1)) % 2 == 1) = true := by simp [hmod]
                  rw [heq, if_pos rfl, M.toF_neg M.valid_one, M.toF_one, map_neg, map_one]
                  have hk : (at'.length - 1) * (bt.length - 1) =
                      2 * (((at'.length - 1) * (bt.length - 1)) / 2) + 1 := by omega
                  rw [hk, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
              have hpow_v := M.valid_pow (M.polyValid_lc hbt_v) (at'.length - 1 - ((polyTrim K r).length - 1))
              have hfac_v := M.valid_mul hsign_v hpow_v
              refine ⟨M.valid_mul hfac_v hrec_v, ?_⟩
              rw [M.toF_mul hfac_v hrec_v, map_mul, M.toF_mul hsign_v hpow_v, map_mul, hsign_eq,
                M.toF_pow (M.polyValid_lc hbt_v), M.polyToF_lc hbt_v, hbt_eq, map_pow, hrec_eq]
              rw [algResultant_swap ι (M.polyToF a) (M.polyToF b)]
              unfold algResultant
              rw [if_neg (not_or.mpr ⟨hb_nz, hr_nz⟩), if_neg (not_or.mpr ⟨hb_nz, ha_nz⟩)]
              -- Since `a = q * b + r`, for every root `s` of `b`, `a(s) = r(s)`!
              have hev_eq : (((M.polyToF b).map ι).roots.map fun s => ((M.polyToF a).map ι).eval s) =
                  (((M.polyToF b).map ι).roots.map fun s => ((M.polyToF r).map ι).eval s) := by
                apply Multiset.map_congr rfl
                intro s hs
                have hbs : ((M.polyToF b).map ι).eval s = 0 :=
                  (Polynomial.mem_roots (Polynomial.map_ne_zero hb_nz)).mp hs
                rw [hdiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
                  Polynomial.eval_mul, hbs, mul_zero, zero_add]
              rw [hev_eq]
              have hda_ge_dr : (M.polyToF r).natDegree ≤ (M.polyToF a).natDegree := by
                -- Wait: what if `deg a < deg b`? Then `r = a`, so `deg r = deg a`!
                by_cases hab : (M.polyToF a).natDegree < (M.polyToF b).natDegree
                · -- When `deg a < deg b`, `q = 0` and `r = a`:
                  have hq0 : q = 0 := by
                    by_contra hq_ne
                    have hqb : (q * M.polyToF b).natDegree ≥ (M.polyToF b).natDegree := by
                      rw [Polynomial.natDegree_mul hq_ne hb_nz]; omega
                    have : (q * M.polyToF b).natDegree = (M.polyToF a - M.polyToF r).natDegree := by
                      congr 1; linear_combination -hdiv
                    have hle : (M.polyToF a - M.polyToF r).natDegree < (M.polyToF b).natDegree :=
                      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hab hr_lt)
                    omega
                  rw [hq0, zero_mul, zero_add] at hdiv
                  rw [hdiv]
                · omega
              have hpow_add : (ι (M.polyToF b).leadingCoeff) ^ (at'.length - 1 - ((polyTrim K r).length - 1)) *
                  (ι (M.polyToF b).leadingCoeff) ^ (M.polyToF r).natDegree =
                  (ι (M.polyToF b).leadingCoeff) ^ (M.polyToF a).natDegree := by
                rw [← pow_add, ← hda, ← hdr, Nat.sub_add_cancel hda_ge_dr]
              calc (-1 : Ω) ^ ((M.polyToF a).natDegree * (M.polyToF b).natDegree) *
                      ι (M.polyToF b).leadingCoeff ^ (at'.length - 1 - ((polyTrim K r).length - 1)) *
                      (ι (M.polyToF b).leadingCoeff ^ (M.polyToF r).natDegree *
                        (((M.polyToF b).map ι).roots.map fun s => ((M.polyToF r).map ι).eval s).prod)
                  = (-1 : Ω) ^ ((M.polyToF a).natDegree * (M.polyToF b).natDegree) *
                      ((ι (M.polyToF b).leadingCoeff ^ (at'.length - 1 - ((polyTrim K r).length - 1)) *
                        ι (M.polyToF b).leadingCoeff ^ (M.polyToF r).natDegree) *
                        (((M.polyToF b).map ι).roots.map fun s => ((M.polyToF r).map ι).eval s).prod) := by ring
                _ = (-1 : Ω) ^ ((M.polyToF a).natDegree * (M.polyToF b).natDegree) *
                      (ι (M.polyToF b).leadingCoeff ^ (M.polyToF a).natDegree *
                        (((M.polyToF b).map ι).roots.map fun s => ((M.polyToF r).map ι).eval s).prod) := by
                    rw [hpow_add]

/-- **Main Specification of `polyResultant`**:
`polyResultant K a b` is valid and equals `algResultant ι (M.polyToF a) (M.polyToF b)` in any
algebraically closed extension `Ω` of `F`. -/
theorem polyResultant_spec {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ι : F →+* Ω)
    {a b : Poly α} (ha : M.PolyValid a) (hb : M.PolyValid b) :
    M.valid (polyResultant K a b) ∧
    ι (M.toF (polyResultant K a b)) = algResultant ι (M.polyToF a) (M.polyToF b) := by
  unfold polyResultant
  have h := M.polyResultantFuel_spec ι ((polyTrim K b).length + 2) (polyTrim K a) (polyTrim K b)
    (M.polyValid_trim ha) (M.polyValid_trim hb) (by rw [polyTrim_idem]; omega)
  rwa [M.polyToF_trim ha, M.polyToF_trim hb] at h

end CompFieldModel

end FODecide.FinFields
