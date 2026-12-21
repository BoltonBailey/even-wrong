/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFuncField
public import NotWrong.Tactics.Procedures.FinFieldsGeomMainProof
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Iterated Rational Function Field Model `fracMPolyModel`

Constructs the iterated rational function field `RatFuncIter n` (`ℚ` at `0`, `RatFunc (RatFuncIter n)`
at `n + 1`) and the `CompFieldModel (fracMPolyField n) (RatFuncIter n)` bridge, together with
specifications for `MPolyQ` operations, `mpolyToPolyFrac`, `polyFracToMPoly`, `polyFracToFrac`,
and `clearDenomToBiv`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Iterated Rational Function Field `RatFuncIter n` -/

/-- Bundled iterated rational function field and its `Field` instance. -/
noncomputable def RatFuncIterAux : ℕ → Σ (T : Type), Field T
  | 0 => ⟨ℚ, inferInstance⟩
  | n + 1 =>
      letI : Field (RatFuncIterAux n).1 := (RatFuncIterAux n).2
      ⟨RatFunc (RatFuncIterAux n).1, inferInstance⟩

/-- Iterated rational function field: `RatFuncIter 0 = ℚ`,
`RatFuncIter (n + 1) = RatFunc (RatFuncIter n)`. -/
noncomputable abbrev RatFuncIter (n : ℕ) : Type := (RatFuncIterAux n).1

noncomputable instance ratFuncIterField (n : ℕ) : Field (RatFuncIter n) := (RatFuncIterAux n).2

noncomputable instance ratFuncIterCharZero : (n : ℕ) → CharZero (RatFuncIter n)
  | 0 => inferInstanceAs (CharZero ℚ)
  | n + 1 =>
      letI : CharZero (RatFuncIter n) := ratFuncIterCharZero n
      charZero_of_injective_algebraMap (R := RatFuncIter n) (A := RatFunc (RatFuncIter n))
        (by
          have h : (algebraMap (RatFuncIter n) (RatFunc (RatFuncIter n)) :
              RatFuncIter n → RatFunc (RatFuncIter n)) =
              algebraMap (Polynomial (RatFuncIter n)) (RatFunc (RatFuncIter n)) ∘ Polynomial.C := by
            funext x
            exact IsScalarTower.algebraMap_apply (RatFuncIter n) (Polynomial (RatFuncIter n))
              (RatFunc (RatFuncIter n)) x
          rw [h]
          exact (IsFractionRing.injective (Polynomial (RatFuncIter n))
            (RatFunc (RatFuncIter n))).comp Polynomial.C_injective)

/-- The canonical embedding `Polynomial (RatFuncIter n) →+* RatFuncIter (n + 1)`. -/
noncomputable def polyToRatFunc (n : ℕ) : Polynomial (RatFuncIter n) →+* RatFuncIter (n + 1) :=
  algebraMap (Polynomial (RatFuncIter n)) (RatFunc (RatFuncIter n))

lemma polyToRatFunc_injective (n : ℕ) : Function.Injective (polyToRatFunc n) :=
  IsFractionRing.injective (Polynomial (RatFuncIter n)) (RatFunc (RatFuncIter n))

lemma polyToRatFunc_eq_zero_iff (n : ℕ) (p : Polynomial (RatFuncIter n)) :
    polyToRatFunc n p = 0 ↔ p = 0 :=
  ⟨fun h => polyToRatFunc_injective n (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-! ## Section 2: Semantics of `MPolyQ n` in `RatFuncIter n` -/

/-- Validity predicate for `MPolyQ n`: every `RatQ` leaf satisfies `RatQ.Valid`. -/
def mpValid : (n : ℕ) → MPolyQ n → Prop
  | 0, q => q.Valid
  | n + 1, (p : List (MPolyQ n)) => ∀ c ∈ p, mpValid n c

/-- Interpret `MPolyQ n` in `RatFuncIter n`. -/
noncomputable def mpToF : (n : ℕ) → MPolyQ n → RatFuncIter n
  | 0, q => q.toRat
  | n + 1, (p : List (MPolyQ n)) =>
      polyToRatFunc n (p.foldr (fun c acc => Polynomial.C (mpToF n c) + Polynomial.X * acc) 0)

/-- Interpret a list of `MPolyQ n` (= `MPolyQ (n + 1)`) as a univariate polynomial in
`Polynomial (RatFuncIter n)`. -/
noncomputable def mpToPoly (n : ℕ) (p : List (MPolyQ n)) : Polynomial (RatFuncIter n) :=
  p.foldr (fun c acc => Polynomial.C (mpToF n c) + Polynomial.X * acc) 0

@[simp] lemma mpValid_zero (q : RatQ) : mpValid 0 q ↔ q.Valid := Iff.rfl

@[simp] lemma mpValid_succ (n : ℕ) (p : List (MPolyQ n)) :
    mpValid (n + 1) p ↔ ∀ c ∈ p, mpValid n c := Iff.rfl

@[simp] lemma mpToF_zero_val (q : RatQ) : mpToF 0 q = q.toRat := rfl

@[simp] lemma mpToF_succ (n : ℕ) (p : MPolyQ (n + 1)) :
    mpToF (n + 1) p = polyToRatFunc n (mpToPoly n p) := rfl

@[simp] lemma mpToF_succ_list (n : ℕ) (p : List (MPolyQ n)) :
    mpToF (n + 1) p = polyToRatFunc n (mpToPoly n p) := rfl

@[simp] lemma mpToPoly_nil (n : ℕ) : mpToPoly n [] = 0 := rfl

@[simp] lemma mpToPoly_cons (n : ℕ) (a : MPolyQ n) (rest : List (MPolyQ n)) :
    mpToPoly n (a :: rest) = Polynomial.C (mpToF n a) + Polynomial.X * mpToPoly n rest := rfl

lemma mpToPoly_eq_zero_iff_all (n : ℕ) (p : List (MPolyQ n)) :
    mpToPoly n p = 0 ↔ ∀ c ∈ p, mpToF n c = 0 := by
  induction p with
  | nil => simp
  | cons a rest ih =>
      simp only [mpToPoly_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h
        have h0 : (Polynomial.C (mpToF n a) + Polynomial.X * mpToPoly n rest).coeff 0 = 0 := by
          rw [h, Polynomial.coeff_zero]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, add_zero] at h0
        refine ⟨h0, ih.mp ?_⟩
        rw [h0, map_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
      · rintro ⟨ha, hrest⟩
        rw [ha, map_zero, zero_add, ih.mpr hrest, mul_zero]

lemma mpZero_valid (n : ℕ) : mpValid n (mpZero n) := by
  cases n with
  | zero => exact RatQ.valid_zero
  | succ n => intro c hc; simp [mpZero] at hc

@[simp] lemma mpToF_zero (n : ℕ) : mpToF n (mpZero n) = 0 := by
  cases n with
  | zero => exact RatQ.toRat_zero
  | succ n => simp [mpZero]

lemma mpOne_valid (n : ℕ) : mpValid n (mpOne n) := by
  induction n with
  | zero => exact RatQ.valid_one
  | succ n ih => intro c hc; simp only [mpOne, List.mem_singleton] at hc; subst c; exact ih

@[simp] lemma mpToF_one (n : ℕ) : mpToF n (mpOne n) = 1 := by
  induction n with
  | zero => exact RatQ.toRat_one
  | succ n ih => simp [mpOne, ih]

lemma mpIsZero_spec : ∀ (n : ℕ) (p : MPolyQ n), mpValid n p →
    (mpIsZero n p = true ↔ mpToF n p = 0)
  | 0, q, hq => RatQ.isZero_iff hq
  | n + 1, (p : List (MPolyQ n)), hp => by
      simp only [mpIsZero, List.all_eq_true, mpToF_succ_list, polyToRatFunc_eq_zero_iff,
        mpToPoly_eq_zero_iff_all]
      constructor
      · intro h c hc; exact (mpIsZero_spec n c (hp c hc)).mp (h c hc)
      · intro h c hc; exact (mpIsZero_spec n c (hp c hc)).mpr (h c hc)

lemma mpTrim_spec : ∀ (n : ℕ) (p : MPolyQ n), mpValid n p →
    mpValid n (mpTrim n p) ∧ mpToF n (mpTrim n p) = mpToF n p
  | 0, q, hq => by simp [mpTrim, hq]
  | n + 1, (p : List (MPolyQ n)), hp => by
      suffices h : ∀ l : List (MPolyQ n), (∀ c ∈ l, mpValid n c) →
          (∀ c ∈ mpTrim.go n l, mpValid n c) ∧ mpToPoly n (mpTrim.go n l) = mpToPoly n l by
        have ⟨hv, heq⟩ := h p hp
        have hdef : mpTrim (n + 1) p = mpTrim.go n p := mpTrim.eq_2 n p
        rw [hdef]
        exact ⟨hv, by simp only [mpToF_succ_list, heq]⟩
      intro l hl
      induction l with
      | nil => exact ⟨by intro c hc; simp [mpTrim.go] at hc, by simp [mpTrim.go]⟩
      | cons a rest ih =>
          have ha := hl a (by simp)
          have hrest : ∀ c ∈ rest, mpValid n c := fun c hc => hl c (by simp [hc])
          obtain ⟨hrv, hreq⟩ := ih hrest
          obtain ⟨hav, haeq⟩ := mpTrim_spec n a ha
          unfold mpTrim.go
          dsimp only
          by_cases hcond : (mpTrim.go n rest).isEmpty = true ∧ mpIsZero n (mpTrim n a) = true
          · simp only [hcond.1, hcond.2, Bool.and_self, ↓reduceIte]
            refine ⟨by intro c hc; simp at hc, ?_⟩
            have hnil : mpTrim.go n rest = [] := List.isEmpty_iff.mp hcond.1
            have ha0 : mpToF n a = 0 := by
              rw [← haeq]; exact (mpIsZero_spec n _ hav).mp hcond.2
            rw [mpToPoly_nil, mpToPoly_cons, ← hreq, hnil, mpToPoly_nil, ha0]
            simp
          · have hfalse : ((mpTrim.go n rest).isEmpty && mpIsZero n (mpTrim n a)) = false := by
              cases hb1 : (mpTrim.go n rest).isEmpty <;> cases hb2 : mpIsZero n (mpTrim n a) <;>
                simp_all
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hav
              · exact hrv c hc'
            · simp only [mpToPoly_cons, haeq, hreq]

lemma mpOfRat_spec : ∀ (n : ℕ) (q : RatQ), q.Valid →
    mpValid n (mpOfRat n q) ∧ mpToF n (mpOfRat n q) = algebraMap ℚ (RatFuncIter n) q.toRat
  | 0, q, hq => ⟨hq, by
      change q.toRat = (algebraMap ℚ ℚ) q.toRat
      simp⟩
  | n + 1, q, hq => by
      obtain ⟨hv, heq⟩ := mpOfRat_spec n q hq
      unfold mpOfRat
      by_cases hz : q.isZero = true
      · simp only [hz, ↓reduceIte]
        have hq0 : q.toRat = 0 := (RatQ.isZero_iff hq).mp hz
        refine ⟨by intro c hc; simp at hc, ?_⟩
        simp [mpToF_succ_list, hq0]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro c hc; simp only [List.mem_singleton] at hc; subst c; exact hv
        · simp only [mpToF_succ_list, mpToPoly_cons, mpToPoly_nil, mul_zero, add_zero, heq]
          change (algebraMap (Polynomial (RatFuncIter n)) (RatFunc (RatFuncIter n)))
              (Polynomial.C (algebraMap ℚ (RatFuncIter n) q.toRat)) =
            algebraMap ℚ (RatFunc (RatFuncIter n)) q.toRat
          rw [Polynomial.C_eq_algebraMap,
            ← IsScalarTower.algebraMap_apply (RatFuncIter n) (Polynomial (RatFuncIter n))
              (RatFunc (RatFuncIter n)),
            ← IsScalarTower.algebraMap_apply ℚ (RatFuncIter n) (RatFunc (RatFuncIter n))]

lemma mpLift_spec {n : ℕ} {p : MPolyQ n} (hp : mpValid n p) :
    mpValid (n + 1) (mpLift p) ∧ mpToPoly n (mpLift p) = Polynomial.C (mpToF n p) := by
  obtain ⟨hv, heq⟩ := mpTrim_spec n p hp
  unfold mpLift
  dsimp only
  by_cases hz : mpIsZero n (mpTrim n p) = true
  · simp only [hz, ↓reduceIte]
    have hp0 : mpToF n p = 0 := by rw [← heq]; exact (mpIsZero_spec n _ hv).mp hz
    exact ⟨by intro c hc; simp at hc, by simp [hp0]⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro c hc; simp only [List.mem_singleton] at hc; subst c; exact hv
    · simp [heq]

lemma mpNeg_spec : ∀ (n : ℕ) (p : MPolyQ n), mpValid n p →
    mpValid n (mpNeg n p) ∧ mpToF n (mpNeg n p) = -(mpToF n p)
  | 0, q, hq => ⟨RatQ.valid_neg hq, RatQ.toRat_neg q⟩
  | n + 1, (p : List (MPolyQ n)), hp => by
      have hmap : ∀ l : List (MPolyQ n), (∀ c ∈ l, mpValid n c) →
          (∀ c ∈ l.map (mpNeg n), mpValid n c) ∧
          mpToPoly n (l.map (mpNeg n)) = -(mpToPoly n l) := by
        intro l hl
        induction l with
        | nil => exact ⟨by intro c hc; simp at hc, by simp⟩
        | cons a rest ih =>
            obtain ⟨hav, haeq⟩ := mpNeg_spec n a (hl a (by simp))
            obtain ⟨hrv, hreq⟩ := ih (fun c hc => hl c (by simp [hc]))
            refine ⟨?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hav
              · exact hrv c hc'
            · simp only [List.map_cons, mpToPoly_cons, haeq, hreq, map_neg]
              ring
      obtain ⟨hmv, hmeq⟩ := hmap p hp
      obtain ⟨htv, hteq⟩ := mpTrim_spec (n + 1) (p.map (mpNeg n)) hmv
      refine ⟨htv, ?_⟩
      change mpToF (n + 1) (mpTrim (n + 1) (p.map (mpNeg n))) = _
      rw [hteq, mpToF_succ_list, hmeq, map_neg, mpToF_succ_list]

lemma mpAddRaw_spec : ∀ (n : ℕ) (a b : MPolyQ n), mpValid n a → mpValid n b →
    mpValid n (mpAddRaw n a b) ∧ mpToF n (mpAddRaw n a b) = mpToF n a + mpToF n b
  | 0, a, b, ha, hb => by unfold mpAddRaw; exact ⟨RatQ.valid_add a b, RatQ.toRat_add ha hb⟩
  | n + 1, (p : List (MPolyQ n)), (q : List (MPolyQ n)), hp, hq => by
      suffices h : ∀ l₁ l₂ : List (MPolyQ n),
          (∀ c ∈ l₁, mpValid n c) → (∀ c ∈ l₂, mpValid n c) →
          (∀ c ∈ mpAddRaw.go n l₁ l₂, mpValid n c) ∧
          mpToPoly n (mpAddRaw.go n l₁ l₂) = mpToPoly n l₁ + mpToPoly n l₂ by
        obtain ⟨hv, heq⟩ := h p q hp hq
        have hdef : mpAddRaw (n + 1) p q = mpAddRaw.go n p q := mpAddRaw.eq_2 n p q
        rw [hdef]
        exact ⟨hv, by simp only [mpToF_succ_list, heq, map_add]⟩
      intro l₁
      induction l₁ with
      | nil => intro l₂ _ hl₂; exact ⟨by simpa [mpAddRaw.go] using hl₂, by simp [mpAddRaw.go]⟩
      | cons a xs ih =>
          intro l₂ hl₁ hl₂
          cases l₂ with
          | nil => exact ⟨by simpa [mpAddRaw.go] using hl₁, by simp [mpAddRaw.go]⟩
          | cons b ys =>
              obtain ⟨habv, habeq⟩ := mpAddRaw_spec n a b (hl₁ a (by simp)) (hl₂ b (by simp))
              obtain ⟨htv, hteq⟩ := ih ys (fun c hc => hl₁ c (by simp [hc]))
                (fun c hc => hl₂ c (by simp [hc]))
              refine ⟨?_, ?_⟩
              · intro c hc
                simp only [mpAddRaw.go, List.mem_cons] at hc
                rcases hc with rfl | hc'
                · exact habv
                · exact htv c hc'
              · simp only [mpAddRaw.go, mpToPoly_cons, habeq, hteq, map_add]
                ring

lemma mpAdd_spec (n : ℕ) {a b : MPolyQ n} (ha : mpValid n a) (hb : mpValid n b) :
    mpValid n (mpAdd n a b) ∧ mpToF n (mpAdd n a b) = mpToF n a + mpToF n b := by
  obtain ⟨hv1, heq1⟩ := mpAddRaw_spec n a b ha hb
  obtain ⟨hv2, heq2⟩ := mpTrim_spec n _ hv1
  exact ⟨hv2, by rw [mpAdd, heq2, heq1]⟩

lemma mpSub_spec (n : ℕ) {a b : MPolyQ n} (ha : mpValid n a) (hb : mpValid n b) :
    mpValid n (mpSub n a b) ∧ mpToF n (mpSub n a b) = mpToF n a - mpToF n b := by
  obtain ⟨hnv, hneq⟩ := mpNeg_spec n b hb
  obtain ⟨hav, haeq⟩ := mpAdd_spec n ha hnv
  exact ⟨hav, by rw [mpSub, haeq, hneq, sub_eq_add_neg]⟩

lemma mpMul_spec : ∀ (n : ℕ) (a b : MPolyQ n), mpValid n a → mpValid n b →
    mpValid n (mpMul n a b) ∧ mpToF n (mpMul n a b) = mpToF n a * mpToF n b
  | 0, a, b, ha, hb => by unfold mpMul; exact ⟨RatQ.valid_mul a b, RatQ.toRat_mul ha hb⟩
  | n + 1, (p : List (MPolyQ n)), (q : List (MPolyQ n)), hp, hq => by
      have hhead : ∀ (a : MPolyQ n) (ha : mpValid n a) (l₂ : List (MPolyQ n)),
          (∀ c ∈ l₂, mpValid n c) →
          (∀ c ∈ l₂.map (mpMul n a), mpValid n c) ∧
          mpToPoly n (l₂.map (mpMul n a)) = Polynomial.C (mpToF n a) * mpToPoly n l₂ := by
        intro a ha l₂
        induction l₂ with
        | nil => intro _; exact ⟨by intro c hc; simp at hc, by simp⟩
        | cons b ys ihy =>
            intro hl₂
            obtain ⟨habv, habeq⟩ := mpMul_spec n a b ha (hl₂ b (by simp))
            obtain ⟨hyv, hyeq⟩ := ihy (fun c hc => hl₂ c (by simp [hc]))
            refine ⟨?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact habv
              · exact hyv c hc'
            · simp only [List.map_cons, mpToPoly_cons, habeq, hyeq, map_mul]
              ring
      suffices h : ∀ l₁ l₂ : List (MPolyQ n),
          (∀ c ∈ l₁, mpValid n c) → (∀ c ∈ l₂, mpValid n c) →
          (∀ c ∈ mpMul.go n l₁ l₂, mpValid n c) ∧
          mpToPoly n (mpMul.go n l₁ l₂) = mpToPoly n l₁ * mpToPoly n l₂ by
        obtain ⟨hv, heq⟩ := h p q hp hq
        have hdef : mpMul (n + 1) p q = mpMul.go n p q := mpMul.eq_2 n p q
        rw [hdef]
        exact ⟨hv, by simp only [mpToF_succ_list, heq, map_mul]⟩
      intro l₁
      induction l₁ with
      | nil => intro l₂ _ _; exact ⟨by intro c hc; simp [mpMul.go] at hc, by simp [mpMul.go]⟩
      | cons a rest ih =>
          intro l₂ hl₁ hl₂
          have ha := hl₁ a (by simp)
          obtain ⟨hrv, hreq⟩ := ih l₂ (fun c hc => hl₁ c (by simp [hc])) hl₂
          have hhd := hhead a ha l₂ hl₂
          have htail_v : mpValid (n + 1) (mpZero n :: mpMul.go n rest l₂) := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact mpZero_valid n
            · exact hrv c hc'
          obtain ⟨hadd_v, hadd_eq⟩ := mpAdd_spec (n + 1)
            (show mpValid (n + 1) (l₂.map (mpMul n a)) from hhd.1) htail_v
          refine ⟨by unfold mpMul.go; exact hadd_v, ?_⟩
          have hadd_poly : mpToPoly n (mpMul.go n (a :: rest) l₂) =
              mpToPoly n (l₂.map (mpMul n a)) + mpToPoly n (mpZero n :: mpMul.go n rest l₂) := by
            apply polyToRatFunc_injective n
            rw [map_add]
            have hdef : mpMul.go n (a :: rest) l₂ =
                mpAdd (n + 1) (l₂.map (mpMul n a)) (mpZero n :: mpMul.go n rest l₂) := by
              rw [mpMul.go.eq_2]; rfl
            rw [hdef]
            exact hadd_eq
          rw [hadd_poly, hhd.2, mpToPoly_cons, mpToF_zero, map_zero, zero_add, hreq, mpToPoly_cons]
          ring

/-! ## Section 3: `CompFieldModel (fracMPolyField n) (RatFuncIter n)` -/

/-- The computable field model `fracMPolyField n` representing `RatFuncIter n`. -/
noncomputable def fracMPolyModel (n : ℕ) : CompFieldModel (fracMPolyField n) (RatFuncIter n) where
  valid f := mpValid n f.num ∧ mpValid n f.den ∧ mpToF n f.den ≠ 0
  toF f := mpToF n f.num / mpToF n f.den
  valid_zero := ⟨mpZero_valid n, mpOne_valid n, by simp [fracMPolyField, fracZero]⟩
  toF_zero := by simp [fracMPolyField, fracZero]
  valid_one := ⟨mpOne_valid n, mpOne_valid n, by simp [fracMPolyField, fracOne]⟩
  toF_one := by simp [fracMPolyField, fracOne]
  valid_add {a b} ha hb := by
    simp only [fracMPolyField]
    by_cases h1 : mpIsZero n a.num = true
    · simp only [h1, ↓reduceIte]; exact hb
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : mpIsZero n b.num = true
      · simp only [h2, ↓reduceIte]; exact ha
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hm1 := mpMul_spec n a.num b.den ha.1 hb.2.1
        have hm2 := mpMul_spec n b.num a.den hb.1 ha.2.1
        have hm3 := mpMul_spec n a.den b.den ha.2.1 hb.2.1
        have hadd := mpAdd_spec n hm1.1 hm2.1
        exact ⟨hadd.1, hm3.1, by rw [hm3.2]; exact mul_ne_zero ha.2.2 hb.2.2⟩
  toF_add {a b} ha hb := by
    simp only [fracMPolyField]
    by_cases h1 : mpIsZero n a.num = true
    · simp only [h1, ↓reduceIte]
      have ha0 : mpToF n a.num = 0 := (mpIsZero_spec n a.num ha.1).mp h1
      simp [ha0]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : mpIsZero n b.num = true
      · simp only [h2, ↓reduceIte]
        have hb0 : mpToF n b.num = 0 := (mpIsZero_spec n b.num hb.1).mp h2
        simp [hb0]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hm1 := mpMul_spec n a.num b.den ha.1 hb.2.1
        have hm2 := mpMul_spec n b.num a.den hb.1 ha.2.1
        have hm3 := mpMul_spec n a.den b.den ha.2.1 hb.2.1
        have hadd := mpAdd_spec n hm1.1 hm2.1
        rw [hadd.2, hm1.2, hm2.2, hm3.2]
        field_simp [ha.2.2, hb.2.2]
  valid_sub {a b} ha hb := by
    simp only [fracMPolyField]
    by_cases h2 : mpIsZero n b.num = true
    · simp only [h2, ↓reduceIte]; exact ha
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hm1 := mpMul_spec n a.num b.den ha.1 hb.2.1
      have hm2 := mpMul_spec n b.num a.den hb.1 ha.2.1
      have hm3 := mpMul_spec n a.den b.den ha.2.1 hb.2.1
      have hsub := mpSub_spec n hm1.1 hm2.1
      exact ⟨hsub.1, hm3.1, by rw [hm3.2]; exact mul_ne_zero ha.2.2 hb.2.2⟩
  toF_sub {a b} ha hb := by
    simp only [fracMPolyField]
    by_cases h2 : mpIsZero n b.num = true
    · simp only [h2, ↓reduceIte]
      have hb0 : mpToF n b.num = 0 := (mpIsZero_spec n b.num hb.1).mp h2
      simp [hb0]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hm1 := mpMul_spec n a.num b.den ha.1 hb.2.1
      have hm2 := mpMul_spec n b.num a.den hb.1 ha.2.1
      have hm3 := mpMul_spec n a.den b.den ha.2.1 hb.2.1
      have hsub := mpSub_spec n hm1.1 hm2.1
      rw [hsub.2, hm1.2, hm2.2, hm3.2]
      field_simp [ha.2.2, hb.2.2]
  valid_neg {a} ha := by
    simp only [fracMPolyField]
    exact ⟨(mpNeg_spec n a.num ha.1).1, ha.2.1, ha.2.2⟩
  toF_neg {a} ha := by
    simp only [fracMPolyField, (mpNeg_spec n a.num ha.1).2, neg_div]
  valid_mul {a b} ha hb := by
    simp only [fracMPolyField]
    by_cases h : (mpIsZero n a.num || mpIsZero n b.num) = true
    · simp only [h, ↓reduceIte]; exact ⟨mpZero_valid n, mpOne_valid n, by simp [fracZero]⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hm1 := mpMul_spec n a.num b.num ha.1 hb.1
      have hm2 := mpMul_spec n a.den b.den ha.2.1 hb.2.1
      exact ⟨hm1.1, hm2.1, by rw [hm2.2]; exact mul_ne_zero ha.2.2 hb.2.2⟩
  toF_mul {a b} ha hb := by
    simp only [fracMPolyField]
    by_cases h : (mpIsZero n a.num || mpIsZero n b.num) = true
    · simp only [h, ↓reduceIte, fracZero, mpToF_zero, mpToF_one, zero_div]
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · rw [(mpIsZero_spec n a.num ha.1).mp h1, zero_div, zero_mul]
      · rw [(mpIsZero_spec n b.num hb.1).mp h2, zero_div, mul_zero]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [(mpMul_spec n a.num b.num ha.1 hb.1).2, (mpMul_spec n a.den b.den ha.2.1 hb.2.1).2]
      ring
  valid_inv {a} ha := by
    simp only [fracMPolyField]
    by_cases h : mpIsZero n a.num = true
    · simp only [h, ↓reduceIte]; exact ⟨mpZero_valid n, mpOne_valid n, by simp [fracZero]⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ha.2.1, ha.1, fun h0 => h ((mpIsZero_spec n a.num ha.1).mpr h0)⟩
  toF_inv {a} ha := by
    simp only [fracMPolyField]
    by_cases h : mpIsZero n a.num = true
    · simp only [h, ↓reduceIte, fracZero, mpToF_zero, mpToF_one, zero_div]
      rw [(mpIsZero_spec n a.num ha.1).mp h, zero_div, inv_zero]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, inv_div]
  isZero_iff {a} ha := by
    simp only [fracMPolyField]
    rw [mpIsZero_spec n a.num ha.1, div_eq_zero_iff]
    exact ⟨Or.inl, fun h => h.resolve_right ha.2.2⟩
  eq_iff {a b} ha hb := by
    simp only [fracMPolyField]
    have hm1 := mpMul_spec n a.num b.den ha.1 hb.2.1
    have hm2 := mpMul_spec n b.num a.den hb.1 ha.2.1
    have hsub := mpSub_spec n hm1.1 hm2.1
    rw [mpIsZero_spec n _ hsub.1, hsub.2, hm1.2, hm2.2, sub_eq_zero]
    exact (div_eq_div_iff ha.2.2 hb.2.2).symm

/-! ## Section 4: Conversion Specifications (`mpolyToPolyFrac`, `polyFracToFrac`, `clearDenomToBiv`) -/

lemma fracOfMPoly_spec {n : ℕ} {p : MPolyQ n} (hp : mpValid n p) :
    (fracMPolyModel n).valid (fracOfMPoly p) ∧
    (fracMPolyModel n).toF (fracOfMPoly p) = mpToF n p := by
  obtain ⟨hv, heq⟩ := mpTrim_spec n p hp
  exact ⟨⟨hv, mpOne_valid n, by simp [fracOfMPoly]⟩, by simp [fracMPolyModel, fracOfMPoly, heq]⟩

lemma fracOfRat_spec (n : ℕ) {q : RatQ} (hq : q.Valid) :
    (fracMPolyModel n).valid (fracOfRat n q) ∧
    (fracMPolyModel n).toF (fracOfRat n q) = algebraMap ℚ (RatFuncIter n) q.toRat := by
  obtain ⟨hv, heq⟩ := mpOfRat_spec n q hq
  exact ⟨⟨hv, mpOne_valid n, by simp [fracOfRat]⟩, by simp [fracMPolyModel, fracOfRat, heq]⟩

lemma mpolyToPolyFrac_spec {n : ℕ} {p : MPolyQ (n + 1)} (hp : mpValid (n + 1) p) :
    (fracMPolyModel n).PolyValid (mpolyToPolyFrac p) ∧
    (fracMPolyModel n).polyToF (mpolyToPolyFrac p) = mpToPoly n p := by
  suffices h : ∀ (l : List (MPolyQ n)), (∀ c ∈ l, mpValid n c) →
      (fracMPolyModel n).PolyValid (l.map fracOfMPoly) ∧
      (fracMPolyModel n).polyToF (l.map fracOfMPoly) = mpToPoly n l from h p hp
  intro l
  induction l with
  | nil => intro _; exact ⟨by intro c hc; simp at hc, rfl⟩
  | cons a rest ih =>
      intro hl
      obtain ⟨hav, haeq⟩ := fracOfMPoly_spec (hl a (by simp))
      obtain ⟨hrv, hreq⟩ := ih (fun c hc => hl c (by simp [hc]))
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hav
        · exact hrv c hc'
      · simp only [List.map_cons, CompFieldModel.polyToF_cons, haeq, hreq, mpToPoly_cons]

lemma foldl_den_spec {n : ℕ} (init : MPolyQ n) (hinit : mpValid n init) (hinit_ne : mpToF n init ≠ 0)
    (p : Poly (FracMPoly n)) (hp : (fracMPolyModel n).PolyValid p) :
    let d := p.foldl (fun acc f => mpMul n acc f.den) init
    mpValid n d ∧ mpToF n d = mpToF n init * (p.map fun f => mpToF n f.den).prod ∧ mpToF n d ≠ 0 := by
  induction p generalizing init with
  | nil => exact ⟨hinit, by simp, hinit_ne⟩
  | cons a rest ih =>
      have ha : mpValid n a.num ∧ mpValid n a.den ∧ mpToF n a.den ≠ 0 := hp a (by simp)
      obtain ⟨hmv, hmeq⟩ := mpMul_spec n init a.den hinit ha.2.1
      have hm_ne : mpToF n (mpMul n init a.den) ≠ 0 := by
        rw [hmeq]; exact mul_ne_zero hinit_ne ha.2.2
      obtain ⟨hv, heq, hne⟩ := ih _ hmv hm_ne (fun c hc => hp c (by simp [hc]))
      refine ⟨hv, ?_, hne⟩
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [heq, hmeq]; ring

lemma polyFracToMPoly_spec {n : ℕ} {p : Poly (FracMPoly n)} (hp : (fracMPolyModel n).PolyValid p) :
    let d := p.foldl (fun acc f => mpMul n acc f.den) (mpOne n)
    mpValid (n + 1) (polyFracToMPoly p) ∧
    mpToPoly n (polyFracToMPoly p) = Polynomial.C (mpToF n d) * (fracMPolyModel n).polyToF p := by
  suffices h : ∀ (pref : MPolyQ n) (hpref : mpValid n pref) (hpref_ne : mpToF n pref ≠ 0)
      (l : Poly (FracMPoly n)) (hl : (fracMPolyModel n).PolyValid l),
      mpValid (n + 1) (polyFracToMPoly.buildCoeffs pref l) ∧
      mpToPoly n (polyFracToMPoly.buildCoeffs pref l) =
        Polynomial.C (mpToF n pref * (l.map fun f => mpToF n f.den).prod) *
          (fracMPolyModel n).polyToF l by
    obtain ⟨hbv, hbeq⟩ := h (mpOne n) (mpOne_valid n) (by simp) p hp
    obtain ⟨htv, hteq⟩ := mpTrim_spec (n + 1) (polyFracToMPoly.buildCoeffs (mpOne n) p) hbv
    have ⟨_, hd_eq, _⟩ := foldl_den_spec (mpOne n) (mpOne_valid n) (by simp) p hp
    refine ⟨htv, ?_⟩
    apply polyToRatFunc_injective n
    rw [← mpToF_succ, polyFracToMPoly, hteq, mpToF_succ_list, hbeq, hd_eq]
  intro pref hpref hpref_ne l hl
  induction l generalizing pref with
  | nil =>
      exact ⟨by intro c hc; simp [polyFracToMPoly.buildCoeffs] at hc,
        by simp [polyFracToMPoly.buildCoeffs, CompFieldModel.polyToF]⟩
  | cons a rest ih =>
      have ha : mpValid n a.num ∧ mpValid n a.den ∧ mpToF n a.den ≠ 0 := hl a (by simp)
      have hrest : (fracMPolyModel n).PolyValid rest := fun c hc => hl c (by simp [hc])
      obtain ⟨hsuff_v, hsuff_eq, _⟩ := foldl_den_spec (mpOne n) (mpOne_valid n) (by simp) rest hrest
      obtain ⟨hps_v, hps_eq⟩ := mpMul_spec n pref _ hpref hsuff_v
      obtain ⟨hc_v, hc_eq⟩ := mpMul_spec n a.num _ ha.1 hps_v
      obtain ⟨hp'_v, hp'_eq⟩ := mpMul_spec n pref a.den hpref ha.2.1
      have hp'_ne : mpToF n (mpMul n pref a.den) ≠ 0 := by
        rw [hp'_eq]; exact mul_ne_zero hpref_ne ha.2.2
      obtain ⟨hr_v, hr_eq⟩ := ih _ hp'_v hp'_ne hrest
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hc_v
        · exact hr_v c hc'
      · simp only [polyFracToMPoly.buildCoeffs, mpToPoly_cons, CompFieldModel.polyToF_cons,
          List.map_cons, List.prod_cons, hc_eq, hps_eq, hsuff_eq, mpToF_one, one_mul, hr_eq, hp'_eq]
        have ha_toF : (fracMPolyModel n).toF a = mpToF n a.num / mpToF n a.den := rfl
        rw [ha_toF]
        have hden := ha.2.2
        have h1 : mpToF n a.num * (mpToF n pref * (List.map (fun f => mpToF n f.den) rest).prod) =
            mpToF n pref * (mpToF n a.den * (List.map (fun f => mpToF n f.den) rest).prod) *
              (mpToF n a.num / mpToF n a.den) := by
          field_simp [hden]
        have h2 : mpToF n pref * mpToF n a.den * (List.map (fun f => mpToF n f.den) rest).prod =
            mpToF n pref * (mpToF n a.den * (List.map (fun f => mpToF n f.den) rest).prod) := by
          ring
        rw [h1, h2, map_mul]
        ring

lemma polyFracToFrac_spec {n : ℕ} {p : Poly (FracMPoly n)} (hp : (fracMPolyModel n).PolyValid p) :
    (fracMPolyModel (n + 1)).valid (polyFracToFrac p) ∧
    (fracMPolyModel (n + 1)).toF (polyFracToFrac p) =
      polyToRatFunc n ((fracMPolyModel n).polyToF p) := by
  have ⟨hd_v, _, hd_ne⟩ := foldl_den_spec (mpOne n) (mpOne_valid n) (by simp) p hp
  obtain ⟨hp_v, hp_eq⟩ := polyFracToMPoly_spec hp
  obtain ⟨hl_v, hl_eq⟩ := mpLift_spec hd_v
  have hl_ne : mpToF (n + 1) (mpLift (p.foldl (fun acc f => mpMul n acc f.den) (mpOne n))) ≠ 0 := by
    rw [mpToF_succ, hl_eq, ne_eq, polyToRatFunc_eq_zero_iff, Polynomial.C_eq_zero]
    exact hd_ne
  refine ⟨⟨hp_v, hl_v, hl_ne⟩, ?_⟩
  change mpToF (n + 1) (polyFracToMPoly p) / mpToF (n + 1) (mpLift _) = _
  rw [mpToF_succ, mpToF_succ, hp_eq, hl_eq, map_mul]
  have hne : polyToRatFunc n
      (Polynomial.C (mpToF n (p.foldl (fun acc f => mpMul n acc f.den) (mpOne n)))) ≠ 0 := by
    rw [ne_eq, polyToRatFunc_eq_zero_iff, Polynomial.C_eq_zero]; exact hd_ne
  field_simp [hne]

/-- Specification of `clearDenomToBiv`: returns a valid bivariate polynomial in `(FracMPoly n)[x_0][Z]`
of the same length as `F`, whose image in `(RatFuncIter (n + 1))[Z]` equals
`C (mpToF (n + 1) commonDen) * (fracMPolyModel (n + 1)).polyToF F` with `commonDen ≠ 0`. -/
lemma clearDenomToBiv_spec {n : ℕ} {F : Poly (FracMPoly (n + 1))}
    (hF : (fracMPolyModel (n + 1)).PolyValid F) :
    let B := clearDenomToBiv F
    let d := F.foldl (fun acc g => mpMul (n + 1) acc g.den) (mpOne (n + 1))
    (fracMPolyModel n).BivValid B ∧
    B.length = F.length ∧
    mpValid (n + 1) d ∧ mpToF (n + 1) d ≠ 0 ∧
    ((fracMPolyModel n).bivToF B).map (polyToRatFunc n) =
      Polynomial.C (mpToF (n + 1) d) * (fracMPolyModel (n + 1)).polyToF F := by
  have hone_ne : mpToF (n + 1) (mpOne (n + 1)) ≠ 0 := by rw [mpToF_one]; exact one_ne_zero
  suffices h : ∀ (pref : MPolyQ (n + 1)) (hpref : mpValid (n + 1) pref)
      (hpref_ne : mpToF (n + 1) pref ≠ 0)
      (l : Poly (FracMPoly (n + 1))) (hl : (fracMPolyModel (n + 1)).PolyValid l),
      let B := clearDenomToBiv.buildBiv pref l
      (fracMPolyModel n).BivValid B ∧
      B.length = l.length ∧
      ((fracMPolyModel n).bivToF B).map (polyToRatFunc n) =
        Polynomial.C (mpToF (n + 1) pref * (l.map fun g => mpToF (n + 1) g.den).prod) *
          (fracMPolyModel (n + 1)).polyToF l by
    obtain ⟨hbv, hblen, hbeq⟩ := h (mpOne (n + 1)) (mpOne_valid (n + 1)) hone_ne F hF
    obtain ⟨hd_v, hd_eq, hd_ne⟩ := foldl_den_spec (mpOne (n + 1)) (mpOne_valid (n + 1)) hone_ne F hF
    refine ⟨hbv, hblen, hd_v, hd_ne, ?_⟩
    rw [clearDenomToBiv, hbeq, hd_eq]
  intro pref hpref hpref_ne l hl
  induction l generalizing pref with
  | nil =>
      exact ⟨by intro c hc; simp [clearDenomToBiv.buildBiv] at hc, rfl,
        by simp [clearDenomToBiv.buildBiv, CompFieldModel.bivToF, CompFieldModel.polyToF]⟩
  | cons a rest ih =>
      have ha : mpValid (n + 1) a.num ∧ mpValid (n + 1) a.den ∧ mpToF (n + 1) a.den ≠ 0 :=
        hl a (by simp)
      have hrest : (fracMPolyModel (n + 1)).PolyValid rest := fun c hc => hl c (by simp [hc])
      obtain ⟨hsuff_v, hsuff_eq, _⟩ :=
        foldl_den_spec (mpOne (n + 1)) (mpOne_valid (n + 1)) hone_ne rest hrest
      obtain ⟨hps_v, hps_eq⟩ := mpMul_spec (n + 1) pref _ hpref hsuff_v
      obtain ⟨hc_v, hc_eq⟩ := mpMul_spec (n + 1) a.num _ ha.1 hps_v
      obtain ⟨hm_v, hm_eq⟩ := mpolyToPolyFrac_spec hc_v
      obtain ⟨hp'_v, hp'_eq⟩ := mpMul_spec (n + 1) pref a.den hpref ha.2.1
      have hp'_ne : mpToF (n + 1) (mpMul (n + 1) pref a.den) ≠ 0 := by
        rw [hp'_eq]; exact mul_ne_zero hpref_ne ha.2.2
      obtain ⟨hr_v, hr_len, hr_eq⟩ := ih _ hp'_v hp'_ne hrest
      refine ⟨?_, by simp [clearDenomToBiv.buildBiv, hr_len], ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hm_v
        · exact hr_v c hc'
      · simp only [clearDenomToBiv.buildBiv, CompFieldModel.bivToF_cons, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, hm_eq, ← mpToF_succ, hc_eq,
          hps_eq, hsuff_eq, mpToF_one, one_mul, hr_eq, hp'_eq, CompFieldModel.polyToF_cons,
          List.map_cons, List.prod_cons]
        have ha_toF : (fracMPolyModel (n + 1)).toF a = mpToF (n + 1) a.num / mpToF (n + 1) a.den := rfl
        rw [ha_toF]
        have hden := ha.2.2
        have h1 : mpToF (n + 1) a.num *
            (mpToF (n + 1) pref * (List.map (fun g => mpToF (n + 1) g.den) rest).prod) =
            mpToF (n + 1) pref *
              (mpToF (n + 1) a.den * (List.map (fun g => mpToF (n + 1) g.den) rest).prod) *
              (mpToF (n + 1) a.num / mpToF (n + 1) a.den) := by
          field_simp [hden]
        have h2 : mpToF (n + 1) pref * mpToF (n + 1) a.den *
            (List.map (fun g => mpToF (n + 1) g.den) rest).prod =
            mpToF (n + 1) pref *
              (mpToF (n + 1) a.den * (List.map (fun g => mpToF (n + 1) g.den) rest).prod) := by
          ring
        rw [h1, h2, map_mul]
        ring

end FODecide.FinFields
