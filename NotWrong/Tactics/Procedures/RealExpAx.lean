module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Ax's Differential Schanuel Theorem (Ax 1971)

This module proves Ax's Theorem for any field `K` of characteristic 0 equipped with a derivation
`D : K → K` and constant subfield `C = ker D`.
-/

namespace FODecide.RealExp

open Polynomial

/-! ## Section 1: Field Derivations Vanishing on a Subfield `C` -/

/-- A derivation on a field `F` vanishing on a subfield `C`. -/
structure FieldDeriv {F : Type*} [Field F] (C : Subfield F) where
  toFun : F → F
  map_add' : ∀ a b : F, toFun (a + b) = toFun a + toFun b
  map_mul' : ∀ a b : F, toFun (a * b) = a * toFun b + b * toFun a
  map_const' : ∀ c : F, c ∈ C → toFun c = 0

namespace FieldDeriv

variable {F : Type*} [Field F] {C : Subfield F}

instance : CoeFun (FieldDeriv C) (fun _ => F → F) := ⟨FieldDeriv.toFun⟩

@[ext]
lemma ext {δ₁ δ₂ : FieldDeriv C} (h : ∀ x, δ₁ x = δ₂ x) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; simp only [mk.injEq]; exact funext h

lemma map_add (δ : FieldDeriv C) (a b : F) : δ (a + b) = δ a + δ b := δ.map_add' a b
lemma map_mul (δ : FieldDeriv C) (a b : F) : δ (a * b) = a * δ b + b * δ a := δ.map_mul' a b
lemma map_const (δ : FieldDeriv C) {c : F} (hc : c ∈ C) : δ c = 0 := δ.map_const' c hc
lemma map_zero (δ : FieldDeriv C) : δ 0 = 0 := δ.map_const C.zero_mem
lemma map_one (δ : FieldDeriv C) : δ 1 = 0 := δ.map_const C.one_mem

lemma map_neg (δ : FieldDeriv C) (a : F) : δ (-a) = -δ a := by
  have h := δ.map_add a (-a)
  rw [add_neg_cancel, δ.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma map_sub (δ : FieldDeriv C) (a b : F) : δ (a - b) = δ a - δ b := by
  rw [sub_eq_add_neg, δ.map_add, δ.map_neg, ← sub_eq_add_neg]

lemma map_inv (δ : FieldDeriv C) {a : F} (ha : a ≠ 0) : δ a⁻¹ = -δ a / a ^ 2 := by
  have h := δ.map_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, δ.map_one] at h
  have h1 : a * δ a⁻¹ = -(a⁻¹ * δ a) := eq_neg_of_add_eq_zero_left h.symm
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [eq_div_iff ha2]
  calc δ a⁻¹ * a ^ 2 = a * (a * δ a⁻¹) := by ring
    _ = a * -(a⁻¹ * δ a) := by rw [h1]
    _ = -(a * a⁻¹) * δ a := by ring
    _ = -δ a := by rw [mul_inv_cancel₀ ha]; ring

lemma map_div (δ : FieldDeriv C) (a : F) {b : F} (hb : b ≠ 0) :
    δ (a / b) = (b * δ a - a * δ b) / b ^ 2 := by
  rw [div_eq_mul_inv, δ.map_mul, δ.map_inv hb]
  field_simp [hb]; ring

lemma map_pow (δ : FieldDeriv C) (a : F) (k : ℕ) : δ (a ^ k) = k * a ^ (k - 1) * δ a := by
  induction k with
  | zero => simp [δ.map_one]
  | succ m ih =>
      rw [pow_succ, δ.map_mul, ih]
      cases m with
      | zero => simp
      | succ m' =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [pow_succ]; ring

lemma map_zpow (δ : FieldDeriv C) {a : F} (ha : a ≠ 0) (k : ℤ) :
    δ (a ^ k) = k * a ^ (k - 1) * δ a := by
  cases k with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      cases n with
      | zero => simp [δ.map_one]
      | succ m =>
          rw [δ.map_pow]
          have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
          rw [this, zpow_natCast]; simp
  | negSucc n =>
      rw [zpow_negSucc, δ.map_inv (pow_ne_zero _ ha), δ.map_pow]
      have h1 : (Int.negSucc n : F) = -((n + 1 : ℕ) : F) := by simp
      have h2 : Int.negSucc n - 1 = -((n + 2 : ℕ) : ℤ) := by omega
      rw [h1, h2, zpow_neg, zpow_natCast, show n + 1 - 1 = n from Nat.add_sub_cancel n 1]
      have hpow : a ^ (n + 2) = a ^ n * a ^ 2 := by rw [← pow_add]
      have hpow2 : (a ^ (n + 1)) ^ 2 = a ^ n * a ^ (n + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      field_simp [ha]
      rw [hpow2, hpow]; ring

lemma map_sum {ι : Type*} (δ : FieldDeriv C) (s : Finset ι) (f : ι → F) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [δ.map_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, δ.map_add, ih]

lemma map_prod_logDeriv {ι : Type*} (δ : FieldDeriv C) (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    δ (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, δ (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [δ.map_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, δ.map_mul]
      have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      rw [← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      field_simp [ha0, hs0]
      ring

/-- Polynomial coefficientwise derivation `P^δ`. -/
noncomputable def mapPoly (δ : FieldDeriv C) (P : F[X]) : F[X] :=
  ∑ k ∈ P.support, Polynomial.monomial k (δ (P.coeff k))

lemma coeff_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → F[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → F[X]) (a : F) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, Polynomial.eval_add, ih]

lemma coeff_mapPoly (δ : FieldDeriv C) (P : F[X]) (k : ℕ) :
    (δ.mapPoly P).coeff k = δ (P.coeff k) := by
  simp only [mapPoly, coeff_finset_sum', Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hk'; exact absurd hk hk'
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, δ.map_zero]
    · intro b hb; simp [show b ≠ k from fun h => hk (h ▸ hb)]

lemma mapPoly_add (δ : FieldDeriv C) (P Q : F[X]) :
    δ.mapPoly (P + Q) = δ.mapPoly P + δ.mapPoly Q := by
  ext k; simp [coeff_mapPoly, Polynomial.coeff_add, δ.map_add]

lemma mapPoly_sub (δ : FieldDeriv C) (P Q : F[X]) :
    δ.mapPoly (P - Q) = δ.mapPoly P - δ.mapPoly Q := by
  ext k; simp [coeff_mapPoly, Polynomial.coeff_sub, δ.map_sub]

lemma mapPoly_monomial (δ : FieldDeriv C) (k : ℕ) (c : F) :
    δ.mapPoly (Polynomial.monomial k c) = Polynomial.monomial k (δ c) := by
  ext j
  rw [coeff_mapPoly, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases hkj : k = j
  · simp [hkj]
  · simp [hkj, δ.map_zero]

lemma mapPoly_C (δ : FieldDeriv C) (c : F) :
    δ.mapPoly (Polynomial.C c) = Polynomial.C (δ c) := by
  ext j
  rw [coeff_mapPoly, Polynomial.coeff_C, Polynomial.coeff_C]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, δ.map_zero]

lemma mapPoly_mul (δ : FieldDeriv C) (P Q : F[X]) :
    δ.mapPoly (P * Q) = δ.mapPoly P * Q + P * δ.mapPoly Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, mapPoly_add, ih₁, ih₂, mapPoly_add]; ring
  | monomial k c =>
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ => rw [mul_add, mapPoly_add, ih₁, ih₂, mapPoly_add]; ring
      | monomial l d =>
          rw [Polynomial.monomial_mul_monomial, mapPoly_monomial, mapPoly_monomial,
            mapPoly_monomial, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
            δ.map_mul]
          ext j
          simp only [Polynomial.coeff_monomial, Polynomial.coeff_add]
          by_cases h : k + l = j
          · simp [h]; ring
          · simp [h]

lemma eval_mapPoly_add (δ : FieldDeriv C) (P : F[X]) (a : F) :
    δ (P.eval a) = (δ.mapPoly P).eval a + P.derivative.eval a * δ a := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
      rw [Polynomial.eval_add, δ.map_add, ihP, ihQ, Polynomial.derivative_add, Polynomial.eval_add,
        mapPoly_add, Polynomial.eval_add]
      ring
  | monomial k c =>
      rw [mapPoly_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial, δ.map_mul,
        δ.map_pow, Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring

/-- `F`-vector space structure on `FieldDeriv C`. -/
instance : Zero (FieldDeriv C) :=
  ⟨⟨fun _ => 0, fun _ _ => (add_zero 0).symm, fun _ _ => by simp, fun _ _ => rfl⟩⟩

instance : Add (FieldDeriv C) :=
  ⟨fun δ₁ δ₂ =>
    ⟨fun x => δ₁ x + δ₂ x,
     fun a b => by simp [δ₁.map_add, δ₂.map_add]; ring,
     fun a b => by simp [δ₁.map_mul, δ₂.map_mul]; ring,
     fun c hc => by simp [δ₁.map_const hc, δ₂.map_const hc]⟩⟩

instance : Neg (FieldDeriv C) :=
  ⟨fun δ =>
    ⟨fun x => -δ x,
     fun a b => by simp [δ.map_add]; ring,
     fun a b => by simp [δ.map_mul]; ring,
     fun c hc => by simp [δ.map_const hc]⟩⟩

instance : SMul F (FieldDeriv C) :=
  ⟨fun f δ =>
    ⟨fun x => f * δ x,
     fun a b => by simp [δ.map_add, mul_add],
     fun a b => by simp [δ.map_mul]; ring,
     fun c hc => by simp [δ.map_const hc]⟩⟩

instance : AddCommGroup (FieldDeriv C) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _

instance : Module F (FieldDeriv C) where
  one_smul δ := by ext x; exact one_mul _
  mul_smul f g δ := by ext x; exact mul_assoc f g (δ x)
  smul_zero f := by ext x; exact mul_zero f
  smul_add f δ₁ δ₂ := by ext x; exact mul_add f (δ₁ x) (δ₂ x)
  add_smul f g δ := by ext x; exact add_mul f g (δ x)
  zero_smul δ := by ext x; exact zero_mul (δ x)

/-- Lie bracket `[D, δ] = D ∘ δ - δ ∘ D` of two `C`-derivations on `F`. -/
def bracket (D δ : FieldDeriv C) : FieldDeriv C where
  toFun x := D (δ x) - δ (D x)
  map_add' a b := by simp [D.map_add, δ.map_add]; ring
  map_mul' a b := by
    simp only [δ.map_mul, D.map_add, D.map_mul, δ.map_add]
    ring
  map_const' c hc := by simp [D.map_const hc, δ.map_const hc, D.map_zero, δ.map_zero]

/-- **Algebraic Uniqueness**: if `a ∈ F` is algebraic over a subfield `E ⊆ F` (`CharZero F`),
and `δ₁, δ₂ : FieldDeriv C` agree on `E`, then `δ₁ a = δ₂ a`. -/
lemma eq_of_isAlgebraic [CharZero F] {E : Subfield F} {δ₁ δ₂ : FieldDeriv C}
    (hE : ∀ e ∈ E, δ₁ e = δ₂ e) {a : F} (halg : IsAlgebraic E a) :
    δ₁ a = δ₂ a := by
  let P : E[X] := minpoly E a
  have hP0 : Polynomial.aeval a P = 0 := minpoly.aeval E a
  have hP'_ne : Polynomial.aeval a P.derivative ≠ 0 := by
    intro h0
    have hdiv : P ∣ P.derivative := minpoly.dvd E a h0
    have hdeg_lt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt (ne_of_gt (minpoly.natDegree_pos halg.isIntegral))
    have hder0 : P.derivative = 0 := by
      by_contra hne
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdiv hne) hdeg_lt
    have hdeg0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hder0
    exact (ne_of_gt (minpoly.natDegree_pos halg.isIntegral)) hdeg0
  let PF : F[X] := P.map (algebraMap E F)
  have hPF0 : PF.eval a = 0 := by
    rw [← Polynomial.eval₂_eq_eval_map]
    exact hP0
  have hPF'_ne : PF.derivative.eval a ≠ 0 := by
    have hder : PF.derivative = P.derivative.map (algebraMap E F) :=
      Polynomial.derivative_map P (algebraMap E F)
    rw [hder, ← Polynomial.eval₂_eq_eval_map]
    exact hP'_ne
  have hmp_eq : δ₁.mapPoly PF = δ₂.mapPoly PF := by
    ext k
    rw [coeff_mapPoly, coeff_mapPoly, Polynomial.coeff_map]
    exact hE (P.coeff k).1 (P.coeff k).2
  have h1 := δ₁.eval_mapPoly_add PF a
  have h2 := δ₂.eval_mapPoly_add PF a
  rw [hPF0, δ₁.map_zero] at h1
  rw [hPF0, δ₂.map_zero, ← hmp_eq] at h2
  have hdiff : PF.derivative.eval a * (δ₁ a - δ₂ a) = 0 := by linear_combination h2 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hPF'_ne)

/-- If `a` is algebraic over `C`, then every `δ : FieldDeriv C` vanishes on `a`. -/
lemma map_eq_zero_of_isAlgebraic [CharZero F] (δ : FieldDeriv C) {a : F}
    (halg : IsAlgebraic C a) : δ a = 0 :=
  eq_of_isAlgebraic (δ₁ := δ) (δ₂ := 0) (fun _ hc => δ.map_const hc) halg

end FieldDeriv

/-! ## Section 2: Extending Derivations to Finite Algebraic Extensions -/

/-- Transport a `FieldDeriv` across an equality of subfields. -/
def congrSubfield {L : Type*} [Field L] {C E₁ E₂ : Subfield L} (h : E₁ = E₂)
    (d : FieldDeriv (C.comap E₁.subtype)) : FieldDeriv (C.comap E₂.subtype) :=
  h ▸ d

lemma congrSubfield_apply {L : Type*} [Field L] {C E₁ E₂ : Subfield L} (h : E₁ = E₂)
    (d : FieldDeriv (C.comap E₁.subtype)) (x : E₁) :
    (congrSubfield h d ⟨x.1, h ▸ x.2⟩).1 = (d x).1 := by
  subst h; rfl

/-- Extend a `FieldDeriv C` on `E` to a simple algebraic extension `E(α) ⊆ L` (`CharZero L`). -/
lemma exists_extend_simple {L : Type*} [Field L] [CharZero L]
    (C : Subfield L) (E : Subfield L) (hCE : C ≤ E) (α : L) (hα : IsAlgebraic E α)
    (dE : FieldDeriv (C.comap E.subtype)) :
    let E' : Subfield L := Subfield.closure ((E : Set L) ∪ {α})
    ∃ dE' : FieldDeriv (C.comap E'.subtype),
      ∀ (e : E), (dE' ⟨e.1, Subfield.subset_closure (Or.inl e.2)⟩).1 = (dE e).1 := by
  intro E'
  let ev : E[X] →ₐ[E] L := Polynomial.aeval α
  let P : E[X] := minpoly E α
  have hP0 : ev P = 0 := minpoly.aeval E α
  have hP'_ne : ev P.derivative ≠ 0 := by
    intro h0
    have hdiv : P ∣ P.derivative := minpoly.dvd E α h0
    have hdeg_lt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt (ne_of_gt (minpoly.natDegree_pos hα.isIntegral))
    have hder0 : P.derivative = 0 := by
      by_contra hne
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdiv hne) hdeg_lt
    exact (ne_of_gt (minpoly.natDegree_pos hα.isIntegral))
      (Polynomial.derivative_eq_zero.mp hder0)
  have hsurj : ∀ x : E', ∃ Q : E[X], ev Q = x.1 := by
    intro ⟨x, hx⟩
    let R : Set L := Set.range ev
    have hR_inv : ∀ y ∈ R, y⁻¹ ∈ R := by
      rintro _ ⟨Q, rfl⟩
      by_cases hQ0 : ev Q = 0
      · rw [hQ0, inv_zero]; exact ⟨0, map_zero ev⟩
      · have hndvd : ¬ P ∣ Q := fun hd => hQ0 (by obtain ⟨S, rfl⟩ := hd; rw [map_mul, hP0, zero_mul])
        have hcop : IsCoprime P Q := (minpoly.irreducible hα.isIntegral).coprime_iff_not_dvd.mpr hndvd
        obtain ⟨U, V, hUV⟩ := hcop
        have hev := congr_arg ev hUV
        rw [map_add, map_mul, map_mul, map_one, hP0, mul_zero, zero_add] at hev
        exact ⟨V, eq_inv_of_mul_eq_one_left hev⟩
    let Rsub : Subfield L :=
      { carrier := R
        zero_mem' := ⟨0, map_zero ev⟩
        one_mem' := ⟨1, map_one ev⟩
        add_mem' := fun ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ => ⟨Q₁ + Q₂, by rw [map_add, h₁, h₂]⟩
        neg_mem' := fun ⟨Q, h⟩ => ⟨-Q, by rw [map_neg, h]⟩
        mul_mem' := fun ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ => ⟨Q₁ * Q₂, by rw [map_mul, h₁, h₂]⟩
        inv_mem' := fun {y} hy => hR_inv y hy }
    have hle : E' ≤ Rsub := by
      rw [Subfield.closure_le]
      rintro y (hyE | hy)
      · exact ⟨Polynomial.C ⟨y, hyE⟩, Polynomial.aeval_C α (⟨y, hyE⟩ : E)⟩
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact ⟨Polynomial.X, Polynomial.aeval_X α⟩
    exact hle hx
  have hα_mem : α ∈ E' := Subfield.subset_closure (Or.inr rfl)
  have hE_le : E ≤ E' := fun y hy => Subfield.subset_closure (Or.inl hy)
  have haeval_mem : ∀ Q : E[X], ev Q ∈ E' := fun Q => by
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ => rw [map_add]; exact E'.add_mem ih₁ ih₂
    | monomial k c =>
        change Polynomial.aeval α (Polynomial.monomial k c) ∈ E'
        rw [Polynomial.aeval_monomial]
        exact E'.mul_mem (hE_le c.2) (E'.pow_mem hα_mem k)
  let dα_val : L := -(ev (dE.mapPoly P)) / (ev P.derivative)
  have hdα_mem : dα_val ∈ E' :=
    E'.div_mem (E'.neg_mem (haeval_mem _)) (haeval_mem _)
  have hwd_zero : ∀ Q : E[X], ev Q = 0 →
      ev (dE.mapPoly Q) + ev Q.derivative * dα_val = 0 := by
    intro Q hQ0
    obtain ⟨S, rfl⟩ := minpoly.dvd E α hQ0
    rw [dE.mapPoly_mul, map_add, map_mul, map_mul, Polynomial.derivative_mul, map_add, map_mul,
      map_mul, hP0, zero_mul, add_zero, zero_mul, add_zero]
    dsimp only [dα_val]
    field_simp [hP'_ne]
    ring
  let evalD (Q : E[X]) : E' :=
    ⟨ev (dE.mapPoly Q) + ev Q.derivative * dα_val,
      E'.add_mem (haeval_mem _) (E'.mul_mem (haeval_mem _) hdα_mem)⟩
  have hevalD_eq : ∀ Q₁ Q₂ : E[X], ev Q₁ = ev Q₂ → evalD Q₁ = evalD Q₂ := by
    intro Q₁ Q₂ h12
    have hdiff : ev (Q₁ - Q₂) = 0 := by rw [map_sub, h12, sub_self]
    have h0 := hwd_zero (Q₁ - Q₂) hdiff
    rw [dE.mapPoly_sub, map_sub, Polynomial.derivative_sub, map_sub] at h0
    apply Subtype.ext
    change (evalD Q₁).1 = (evalD Q₂).1
    dsimp only [evalD]
    linear_combination h0
  let dE' : FieldDeriv (C.comap E'.subtype) :=
    { toFun := fun x => evalD (hsurj x).choose
      map_add' := fun x y => by
        let Qx := (hsurj x).choose; let Qy := (hsurj y).choose
        have hxy : ev (hsurj (x + y)).choose = ev (Qx + Qy) := by
          rw [(hsurj (x + y)).choose_spec, map_add, (hsurj x).choose_spec, (hsurj y).choose_spec]
          rfl
        rw [hevalD_eq _ _ hxy]
        apply Subtype.ext
        change (evalD (Qx + Qy)).1 = (evalD Qx).1 + (evalD Qy).1
        dsimp only [evalD]
        rw [dE.mapPoly_add, map_add, Polynomial.derivative_add, map_add]; ring
      map_mul' := fun x y => by
        let Qx := (hsurj x).choose; let Qy := (hsurj y).choose
        have hxy : ev (hsurj (x * y)).choose = ev (Qx * Qy) := by
          rw [(hsurj (x * y)).choose_spec, map_mul, (hsurj x).choose_spec, (hsurj y).choose_spec]
          rfl
        rw [hevalD_eq _ _ hxy]
        apply Subtype.ext
        change (evalD (Qx * Qy)).1 = x.1 * (evalD Qy).1 + y.1 * (evalD Qx).1
        rw [← (hsurj x).choose_spec, ← (hsurj y).choose_spec]
        dsimp only [evalD]
        rw [dE.mapPoly_mul, map_add, map_mul, map_mul, Polynomial.derivative_mul, map_add, map_mul,
          map_mul]
        ring
      map_const' := fun c hc => by
        have hcE : c.1 ∈ E := hCE hc
        have hceq : ev (hsurj c).choose = ev (Polynomial.C (⟨c.1, hcE⟩ : E)) := by
          rw [(hsurj c).choose_spec]; exact (Polynomial.aeval_C α (⟨c.1, hcE⟩ : E)).symm
        rw [hevalD_eq _ _ hceq]
        apply Subtype.ext
        change (evalD (Polynomial.C (⟨c.1, hcE⟩ : E))).1 = 0
        dsimp only [evalD]
        have h0 : dE ⟨c.1, hcE⟩ = 0 := dE.map_const hc
        rw [dE.mapPoly_C, h0, map_zero, map_zero, Polynomial.derivative_C, map_zero,
          zero_mul, add_zero] }
  refine ⟨dE', fun e => ?_⟩
  have heq : ev (hsurj ⟨e.1, hE_le e.2⟩).choose = ev (Polynomial.C e) := by
    rw [(hsurj ⟨e.1, hE_le e.2⟩).choose_spec]; exact (Polynomial.aeval_C α e).symm
  change (evalD (hsurj ⟨e.1, hE_le e.2⟩).choose).1 = (dE e).1
  rw [hevalD_eq _ _ heq]
  dsimp only [evalD]
  rw [dE.mapPoly_C, Polynomial.derivative_C, map_zero, zero_mul, add_zero]
  exact Polynomial.aeval_C α (dE e)

/-- Extend a `FieldDeriv C` on `E` to `E(s)` for any finite set `s` of elements algebraic over `E`. -/
lemma exists_extend_finset {L : Type*} [Field L] [CharZero L]
    (C : Subfield L) (s : Finset L) :
    ∀ (E : Subfield L) (_hCE : C ≤ E) (_hs : ∀ α ∈ s, IsAlgebraic E α)
      (dE : FieldDeriv (C.comap E.subtype)),
    let E' : Subfield L := Subfield.closure ((E : Set L) ∪ (s : Set L))
    ∃ dE' : FieldDeriv (C.comap E'.subtype),
      ∀ (e : E), (dE' ⟨e.1, Subfield.subset_closure (Or.inl e.2)⟩).1 = (dE e).1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro E _ _ dE E'
      have hEE' : E = E' := by simp [E', Subfield.closure_eq]
      exact ⟨congrSubfield hEE' dE, fun e => congrSubfield_apply hEE' dE e⟩
  | insert a s ha ih =>
      intro E hCE hs dE E'
      let E₁ : Subfield L := Subfield.closure ((E : Set L) ∪ {a})
      have hCE₁ : C ≤ E₁ := le_trans hCE (fun x hx => Subfield.subset_closure (Or.inl hx))
      obtain ⟨dE₁, hdE₁⟩ := exists_extend_simple C E hCE a (hs a (Finset.mem_insert_self a s)) dE
      have hs₁ : ∀ α ∈ s, IsAlgebraic E₁ α := by
        intro α hα
        have hE_le_E₁ : E ≤ E₁ := fun x hx => Subfield.subset_closure (Or.inl hx)
        obtain ⟨P, hP_ne, hP0⟩ := hs α (Finset.mem_insert_of_mem hα)
        refine ⟨P.map (Subfield.inclusion hE_le_E₁), Polynomial.map_ne_zero hP_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hP0
      obtain ⟨dE₂, hdE₂⟩ := ih E₁ hCE₁ hs₁ dE₁
      let E₂ : Subfield L := Subfield.closure ((E₁ : Set L) ∪ (s : Set L))
      have hE₂_eq : E₂ = E' := by
        apply le_antisymm
        · rw [Subfield.closure_le]
          rintro x (hxE₁ | hxs)
          · exact (Subfield.closure_le.mpr (by
              rintro y (hyE | hy)
              · exact Subfield.subset_closure (Or.inl hyE)
              · rw [Set.mem_singleton_iff] at hy; rw [hy]
                exact Subfield.subset_closure (Or.inr (Finset.mem_insert_self a s)))) hxE₁
          · exact Subfield.subset_closure (Or.inr (Finset.mem_insert_of_mem hxs))
        · rw [Subfield.closure_le]
          rintro x (hxE | hxs)
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hxE)))
          · simp only [Finset.coe_insert, Set.mem_insert_iff] at hxs
            rcases hxs with rfl | hxs'
            · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr rfl)))
            · exact Subfield.subset_closure (Or.inr hxs')
      refine ⟨congrSubfield hE₂_eq dE₂, fun e => ?_⟩
      have h1 := congrSubfield_apply hE₂_eq dE₂
        ⟨e.1, Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl e.2)))⟩
      exact h1.trans ((hdE₂ ⟨e.1, Subfield.subset_closure (Or.inl e.2)⟩).trans (hdE₁ e))

/-! ## Section 3: Trace & Norm Compatibility with Derivations -/

/-- If `F / E` is a finite extension of fields of characteristic 0 and `dF : FieldDeriv C`
preserves `E`, then `dF (Tr_{F/E} u) = Tr_{F/E} (dF u)` and
`dF (N_{F/E} y) / N_{F/E} y = Tr_{F/E} (dF y / y)`. -/
lemma trace_and_norm_deriv {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] [FiniteDimensional E F]
    {C : Subfield F} (dF : FieldDeriv C)
    (hE_closed : ∀ e : E, ∃ e' : E, dF (algebraMap E F e) = algebraMap E F e') :
    (∀ u : F, dF (algebraMap E F (Algebra.trace E F u)) =
      algebraMap E F (Algebra.trace E F (dF u))) ∧
    (∀ y : F, y ≠ 0 →
      dF (algebraMap E F (Algebra.norm E y)) / algebraMap E F (Algebra.norm E y) =
        algebraMap E F (Algebra.trace E F (dF y / y))) := by
  classical
  let L := AlgebraicClosure E
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  letI : Fintype (F →ₐ[E] L) := minpoly.AlgHom.fintype E F L
  let b := Module.finBasis E F
  let E_sub : Subfield L := (algebraMap E L).fieldRange
  let gens : Finset L := Finset.univ.biUnion fun σ : F →ₐ[E] L => Finset.univ.image fun i => σ (b i)
  let N_cl : Subfield L := Subfield.closure ((E_sub : Set L) ∪ (gens : Set L))
  have hσ_mem : ∀ (σ : F →ₐ[E] L) (x : F), σ x ∈ N_cl := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine N_cl.sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    refine N_cl.mul_mem (Subfield.subset_closure (Or.inl ⟨b.repr x i, rfl⟩)) ?_
    exact Subfield.subset_closure (Or.inr (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩))
  have hE_inj : Function.Injective (algebraMap E F) := (algebraMap E F).injective
  have hEL_inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  let dE_fun (e : E) : E := (hE_closed e).choose
  have hdE_spec : ∀ e : E, algebraMap E F (dE_fun e) = dF (algebraMap E F e) :=
    fun e => (hE_closed e).choose_spec.symm
  let C_L : Subfield L := ⊥
  let dE_sub : FieldDeriv (C_L.comap E_sub.subtype) :=
    { toFun := fun x => ⟨algebraMap E L (dE_fun x.2.choose), ⟨dE_fun x.2.choose, rfl⟩⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change algebraMap E L (dE_fun (E_sub.add_mem x.2 y.2).choose) =
          algebraMap E L (dE_fun x.2.choose) + algebraMap E L (dE_fun y.2.choose)
        have hsum_e : (E_sub.add_mem x.2 y.2).choose = x.2.choose + y.2.choose := by
          apply hEL_inj
          have hsum : algebraMap E L (E_sub.add_mem x.2 y.2).choose = x.1 + y.1 :=
            (E_sub.add_mem x.2 y.2).choose_spec
          have hx : algebraMap E L x.2.choose = x.1 := x.2.choose_spec
          have hy : algebraMap E L y.2.choose = y.1 := y.2.choose_spec
          rw [hsum, map_add, hx, hy]
        rw [hsum_e, ← map_add]; congr 1; apply hE_inj
        rw [map_add, hdE_spec, hdE_spec, hdE_spec, map_add, dF.map_add]
      map_mul' := fun x y => by
        apply Subtype.ext
        change algebraMap E L (dE_fun (E_sub.mul_mem x.2 y.2).choose) =
          x.1 * algebraMap E L (dE_fun y.2.choose) + y.1 * algebraMap E L (dE_fun x.2.choose)
        have hx : algebraMap E L x.2.choose = x.1 := x.2.choose_spec
        have hy : algebraMap E L y.2.choose = y.1 := y.2.choose_spec
        have hprod_e : (E_sub.mul_mem x.2 y.2).choose = x.2.choose * y.2.choose := by
          apply hEL_inj
          have hprod : algebraMap E L (E_sub.mul_mem x.2 y.2).choose = x.1 * y.1 :=
            (E_sub.mul_mem x.2 y.2).choose_spec
          rw [hprod, map_mul, hx, hy]
        have hgoal : algebraMap E L (dE_fun (x.2.choose * y.2.choose)) =
            algebraMap E L x.2.choose * algebraMap E L (dE_fun y.2.choose) +
            algebraMap E L y.2.choose * algebraMap E L (dE_fun x.2.choose) := by
          rw [← map_mul, ← map_mul, ← map_add]
          congr 1; apply hE_inj
          rw [map_add, map_mul, map_mul, hdE_spec, hdE_spec, hdE_spec, map_mul, dF.map_mul]
        rw [hx, hy] at hgoal
        rw [hprod_e]
        exact hgoal
      map_const' := fun c hc => by
        apply Subtype.ext
        change algebraMap E L (dE_fun c.2.choose) = 0
        have hc_rat_mem : c.1 ∈ (algebraMap ℚ L).fieldRange :=
          (bot_le : (⊥ : Subfield L) ≤ (algebraMap ℚ L).fieldRange) hc
        obtain ⟨q, hq⟩ := hc_rat_mem
        have hc_rat : c.2.choose = algebraMap ℚ E q := by
          apply hEL_inj
          have hcc : algebraMap E L c.2.choose = c.1 := c.2.choose_spec
          rw [hcc, ← hq, ← IsScalarTower.algebraMap_apply ℚ E L]
        have hdq : dE_fun (algebraMap ℚ E q) = 0 := by
          apply hE_inj
          rw [hdE_spec, map_zero, ← IsScalarTower.algebraMap_apply ℚ E F]
          have hqC : algebraMap ℚ F q ∈ C := by
            have : algebraMap ℚ F q = (q.num : F) / (q.den : F) := by simp [Rat.cast_def]
            rw [this]; exact C.div_mem (intCast_mem C _) (natCast_mem C _)
          exact dF.map_const hqC
        rw [hc_rat, hdq, map_zero] }
  have hgens_alg : ∀ α ∈ gens, IsAlgebraic E_sub α := by
    intro α _
    obtain ⟨P, hP_ne, hP0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) α
    let toEsub : E →+* E_sub := (algebraMap E L).codRestrict E_sub (fun e => ⟨e, rfl⟩)
    refine ⟨P.map toEsub, Polynomial.map_ne_zero hP_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP0
  obtain ⟨dN, hdN_E⟩ := exists_extend_finset C_L gens E_sub bot_le hgens_alg dE_sub
  have hdN_alg : ∀ e : E,
      (dN ⟨algebraMap E L e, Subfield.subset_closure (Or.inl ⟨e, rfl⟩)⟩).1 =
        algebraMap E L (dE_fun e) := by
    intro e
    have h := hdN_E ⟨algebraMap E L e, ⟨e, rfl⟩⟩
    have hch : (⟨e, rfl⟩ : algebraMap E L e ∈ E_sub).choose = e :=
      hEL_inj (⟨e, rfl⟩ : algebraMap E L e ∈ E_sub).choose_spec
    change (dN ⟨algebraMap E L e, Subfield.subset_closure (Or.inl ⟨e, rfl⟩)⟩).1 = _
    rw [h]
    change algebraMap E L (dE_fun (⟨e, rfl⟩ : algebraMap E L e ∈ E_sub).choose) = _
    rw [hch]
  have hcomm : ∀ (σ : F →ₐ[E] L) (u : F),
      (dN ⟨σ u, hσ_mem σ u⟩).1 = σ (dF u) := by
    intro σ u
    let σ_inj : Function.Injective σ := σ.toRingHom.injective
    let P : E[X] := minpoly E u
    have hP0 : Polynomial.aeval u P = 0 := minpoly.aeval E u
    have hP'_ne : Polynomial.aeval u P.derivative ≠ 0 := by
      intro h0
      have hdiv : P ∣ P.derivative := minpoly.dvd E u h0
      have hdeg_lt : P.derivative.natDegree < P.natDegree :=
        Polynomial.natDegree_derivative_lt
          (ne_of_gt (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral u)))
      have hder0 : P.derivative = 0 := by
        by_contra hne
        exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdiv hne) hdeg_lt
      exact (ne_of_gt (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral u)))
        (Polynomial.derivative_eq_zero.mp hder0)
    let PF : F[X] := P.map (algebraMap E F)
    have h1 := dF.eval_mapPoly_add PF u
    have hPF0 : PF.eval u = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact hP0
    rw [hPF0, dF.map_zero] at h1
    let toN : E →+* N_cl :=
      (algebraMap E L).codRestrict N_cl (fun e => Subfield.subset_closure (Or.inl ⟨e, rfl⟩))
    let PN : N_cl[X] := P.map toN
    have h2 := dN.eval_mapPoly_add PN ⟨σ u, hσ_mem σ u⟩
    have hPN0 : PN.eval ⟨σ u, hσ_mem σ u⟩ = 0 := by
      apply Subtype.ext
      change N_cl.subtype (PN.eval ⟨σ u, hσ_mem σ u⟩) = 0
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
      have hval : ∑ i ∈ Finset.range (P.natDegree + 1),
          N_cl.subtype (toN (P.coeff i) * ⟨σ u, hσ_mem σ u⟩ ^ i) = Polynomial.aeval (σ u) P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow]; rfl
      rw [hval, Polynomial.aeval_algHom_apply, hP0, map_zero]
    rw [hPN0, dN.map_zero] at h2
    have h2_val : ((dN.mapPoly PN).eval ⟨σ u, hσ_mem σ u⟩).1 +
        (PN.derivative.eval ⟨σ u, hσ_mem σ u⟩).1 * (dN ⟨σ u, hσ_mem σ u⟩).1 = 0 :=
      (congr_arg Subtype.val h2).symm
    have hmp_eq : ((dN.mapPoly PN).eval ⟨σ u, hσ_mem σ u⟩).1 =
        σ ((dF.mapPoly PF).eval u) := by
      simp only [FieldDeriv.mapPoly, FieldDeriv.eval_finset_sum', Polynomial.eval_monomial]
      change N_cl.subtype (∑ k ∈ PN.support, dN (PN.coeff k) * ⟨σ u, hσ_mem σ u⟩ ^ k) =
        σ (∑ k ∈ PF.support, dF (PF.coeff k) * u ^ k)
      rw [map_sum, map_sum]
      have hsuppN : PN.support = P.support :=
        Polynomial.support_map_of_injective P (fun e₁ e₂ h => hEL_inj (congr_arg Subtype.val h))
      have hsuppF : PF.support = P.support :=
        Polynomial.support_map_of_injective P hE_inj
      rw [hsuppN, hsuppF]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, map_mul, map_pow]
      congr 1
      simp only [PN, PF, Polynomial.coeff_map]
      exact (hdN_alg (P.coeff k)).trans (by rw [← hdE_spec, AlgHom.commutes])
    have hder_eq : (PN.derivative.eval ⟨σ u, hσ_mem σ u⟩).1 =
        σ (PF.derivative.eval u) := by
      have h1' : PN.derivative = P.derivative.map toN := Polynomial.derivative_map P toN
      have h2' : PF.derivative = P.derivative.map (algebraMap E F) :=
        Polynomial.derivative_map P (algebraMap E F)
      rw [h1', h2']
      change N_cl.subtype ((P.derivative.map toN).eval ⟨σ u, hσ_mem σ u⟩) = _
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, map_mul, map_pow, AlgHom.commutes]; rfl
    have h1_σ := congr_arg σ h1
    rw [map_zero, map_add, map_mul] at h1_σ
    rw [hmp_eq, hder_eq] at h2_val
    have hσP'_ne : σ (PF.derivative.eval u) ≠ 0 := by
      intro hz
      apply hP'_ne
      have : PF.derivative.eval u = 0 := σ_inj (hz.trans (map_zero σ).symm)
      have hder : PF.derivative = P.derivative.map (algebraMap E F) :=
        Polynomial.derivative_map P (algebraMap E F)
      rw [hder, ← Polynomial.eval₂_eq_eval_map] at this
      exact this
    have hdiff : σ (PF.derivative.eval u) * ((dN ⟨σ u, hσ_mem σ u⟩).1 - σ (dF u)) = 0 := by
      linear_combination h2_val + h1_σ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hσP'_ne)
  constructor
  · intro u
    rw [← hdE_spec]
    congr 1; apply hEL_inj
    rw [← hdN_alg (Algebra.trace E F u)]
    have htr : algebraMap E L (Algebra.trace E F u) = ∑ σ : F →ₐ[E] L, σ u :=
      trace_eq_sum_embeddings L
    have htr_sub : (⟨algebraMap E L (Algebra.trace E F u),
        Subfield.subset_closure (Or.inl ⟨Algebra.trace E F u, rfl⟩)⟩ : N_cl) =
        ∑ σ : F →ₐ[E] L, (⟨σ u, hσ_mem σ u⟩ : N_cl) := by
      apply Subtype.ext
      change algebraMap E L (Algebra.trace E F u) = N_cl.subtype (∑ σ : F →ₐ[E] L, ⟨σ u, hσ_mem σ u⟩)
      rw [map_sum]; exact htr
    rw [htr_sub, dN.map_sum]
    change N_cl.subtype (∑ σ : F →ₐ[E] L, dN ⟨σ u, hσ_mem σ u⟩) = _
    rw [map_sum, trace_eq_sum_embeddings L]
    refine Finset.sum_congr rfl fun σ _ => hcomm σ u
  · intro y hy
    rw [← hdE_spec, ← map_div₀]
    congr 1; apply hEL_inj
    rw [map_div₀, ← hdN_alg (Algebra.norm E y)]
    have hnm : algebraMap E L (Algebra.norm E y) = ∏ σ : F →ₐ[E] L, σ y :=
      Algebra.norm_eq_prod_embeddings (K := E) (L := F) (E := L) y
    have hnm_sub : (⟨algebraMap E L (Algebra.norm E y),
        Subfield.subset_closure (Or.inl ⟨Algebra.norm E y, rfl⟩)⟩ : N_cl) =
        ∏ σ : F →ₐ[E] L, (⟨σ y, hσ_mem σ y⟩ : N_cl) := by
      apply Subtype.ext
      change algebraMap E L (Algebra.norm E y) = N_cl.subtype (∏ σ : F →ₐ[E] L, ⟨σ y, hσ_mem σ y⟩)
      rw [map_prod]; exact hnm
    have hσy_ne : ∀ σ : F →ₐ[E] L, (⟨σ y, hσ_mem σ y⟩ : N_cl) ≠ 0 := fun σ h0 =>
      hy (σ.toRingHom.injective ((congr_arg Subtype.val h0).trans (_root_.map_zero σ).symm))
    have hlog := dN.map_prod_logDeriv Finset.univ (fun σ : F →ₐ[E] L => (⟨σ y, hσ_mem σ y⟩ : N_cl))
      (fun σ _ => hσy_ne σ)
    have hlog_val := congr_arg N_cl.subtype hlog
    rw [← hnm_sub, map_div₀, map_sum] at hlog_val
    simp only [Subfield.coe_subtype] at hlog_val
    rw [hlog_val, trace_eq_sum_embeddings L]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_div₀]; change (dN ⟨σ y, hσ_mem σ y⟩).1 / σ y = _; rw [hcomm σ y]

/-! ## Section 4: `X`-adic Residue Lemma in `RatFunc K₁` -/

section RatFuncResidue

variable {K₁ : Type*} [Field K₁] [CharZero K₁]

/-- Raw `d/dX` formula on `RatFunc K₁` via `num` and `denom`. -/
noncomputable def ratFuncDerivXRaw (r : RatFunc K₁) : RatFunc K₁ :=
  algebraMap K₁[X] (RatFunc K₁) (r.num.derivative * r.denom - r.num * r.denom.derivative) /
    algebraMap K₁[X] (RatFunc K₁) (r.denom * r.denom)

lemma ratFuncDerivXRaw_div {p q : K₁[X]} (hq : q ≠ 0) :
    ratFuncDerivXRaw (algebraMap K₁[X] (RatFunc K₁) p / algebraMap K₁[X] (RatFunc K₁) q) =
      algebraMap K₁[X] (RatFunc K₁) (p.derivative * q - p * q.derivative) /
        algebraMap K₁[X] (RatFunc K₁) (q * q) := by
  let r := algebraMap K₁[X] (RatFunc K₁) p / algebraMap K₁[X] (RatFunc K₁) q
  have hq0 : algebraMap K₁[X] (RatFunc K₁) q ≠ 0 :=
    fun h => hq (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
  have hd_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hd0 : algebraMap K₁[X] (RatFunc K₁) r.denom ≠ 0 :=
    fun h => hd_ne (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
  have heq_poly : r.num * q = p * r.denom := by
    apply RatFunc.algebraMap_injective K₁
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd0 hq0).mp (RatFunc.num_div_denom r)
  have hder := congr_arg Polynomial.derivative heq_poly
  simp only [Polynomial.derivative_mul] at hder
  have heq_rf : algebraMap K₁[X] (RatFunc K₁) (r.num * q) =
      algebraMap K₁[X] (RatFunc K₁) (p * r.denom) := congr_arg _ heq_poly
  have hd_rf : algebraMap K₁[X] (RatFunc K₁) (r.num.derivative * q + r.num * q.derivative) =
      algebraMap K₁[X] (RatFunc K₁) (p.derivative * r.denom + p * r.denom.derivative) :=
    congr_arg _ hder
  change algebraMap K₁[X] (RatFunc K₁) (r.num.derivative * r.denom - r.num * r.denom.derivative) /
      algebraMap K₁[X] (RatFunc K₁) (r.denom * r.denom) = _
  simp only [map_sub, map_mul, map_add] at heq_rf hd_rf ⊢
  rw [div_eq_div_iff (mul_ne_zero hd0 hd0) (mul_ne_zero hq0 hq0)]
  linear_combination
    (algebraMap K₁[X] (RatFunc K₁) r.denom) * (algebraMap K₁[X] (RatFunc K₁) q) * hd_rf
    - ((algebraMap K₁[X] (RatFunc K₁) r.denom.derivative) * (algebraMap K₁[X] (RatFunc K₁) q)
      + (algebraMap K₁[X] (RatFunc K₁) r.denom) * (algebraMap K₁[X] (RatFunc K₁) q.derivative)) * heq_rf

/-- Standard `d/dX` derivation on `RatFunc K₁` vanishing on `K₁`. -/
noncomputable def ratFuncDerivX : FieldDeriv ((algebraMap K₁ (RatFunc K₁)).fieldRange) where
  toFun := ratFuncDerivXRaw
  map_add' a b := by
    have ha := (RatFunc.num_div_denom a).symm
    have hb := (RatFunc.num_div_denom b).symm
    have hq₁ : a.denom ≠ 0 := RatFunc.denom_ne_zero a
    have hq₂ : b.denom ≠ 0 := RatFunc.denom_ne_zero b
    have h1 : algebraMap K₁[X] (RatFunc K₁) a.denom ≠ 0 :=
      fun h => hq₁ (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
    have h2 : algebraMap K₁[X] (RatFunc K₁) b.denom ≠ 0 :=
      fun h => hq₂ (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
    have hadd : a + b =
        algebraMap K₁[X] (RatFunc K₁) (a.num * b.denom + b.num * a.denom) /
        algebraMap K₁[X] (RatFunc K₁) (a.denom * b.denom) := by
      conv_lhs => rw [ha, hb]
      simp only [map_add, map_mul]; field_simp [h1, h2]
    rw [hadd, ratFuncDerivXRaw_div (mul_ne_zero hq₁ hq₂)]
    dsimp only [ratFuncDerivXRaw]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, map_sub, map_add, map_mul]
    field_simp [h1, h2]; ring
  map_mul' a b := by
    have ha := (RatFunc.num_div_denom a).symm
    have hb := (RatFunc.num_div_denom b).symm
    have hq₁ : a.denom ≠ 0 := RatFunc.denom_ne_zero a
    have hq₂ : b.denom ≠ 0 := RatFunc.denom_ne_zero b
    have h1 : algebraMap K₁[X] (RatFunc K₁) a.denom ≠ 0 :=
      fun h => hq₁ (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
    have h2 : algebraMap K₁[X] (RatFunc K₁) b.denom ≠ 0 :=
      fun h => hq₂ (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
    have hmul : a * b =
        algebraMap K₁[X] (RatFunc K₁) (a.num * b.num) /
        algebraMap K₁[X] (RatFunc K₁) (a.denom * b.denom) := by
      conv_lhs => rw [ha, hb]
      simp only [map_mul]; ring
    rw [hmul, ratFuncDerivXRaw_div (mul_ne_zero hq₁ hq₂)]
    dsimp only [ratFuncDerivXRaw]
    conv_rhs =>
      arg 1; arg 1; rw [ha]
    conv_rhs =>
      arg 2; arg 1; rw [hb]
    simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
    field_simp [h1, h2]; ring
  map_const' c hc := by
    obtain ⟨k, rfl⟩ := hc
    have hC : algebraMap K₁ (RatFunc K₁) k =
        algebraMap K₁[X] (RatFunc K₁) (Polynomial.C k) / algebraMap K₁[X] (RatFunc K₁) 1 := by
      rw [map_one, div_one]; rfl
    rw [hC, ratFuncDerivXRaw_div one_ne_zero]
    simp

lemma ratFuncDerivX_poly (p : K₁[X]) :
    ratFuncDerivX (algebraMap K₁[X] (RatFunc K₁) p) =
      algebraMap K₁[X] (RatFunc K₁) p.derivative := by
  have h : algebraMap K₁[X] (RatFunc K₁) p =
      algebraMap K₁[X] (RatFunc K₁) p / algebraMap K₁[X] (RatFunc K₁) 1 := by
    rw [map_one, div_one]
  change ratFuncDerivXRaw _ = _
  rw [h, ratFuncDerivXRaw_div one_ne_zero]
  simp

/-- `X`-adic valuation `v_X(r) ∈ ℤ` for `r : RatFunc K₁`, defined as
`rootMultiplicity 0 r.num - rootMultiplicity 0 r.denom`. -/
noncomputable def ratFuncValX (r : RatFunc K₁) : ℤ :=
  (r.num.rootMultiplicity 0 : ℤ) - (r.denom.rootMultiplicity 0 : ℤ)

lemma ratFuncValX_mk {p q : K₁[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratFuncValX (algebraMap K₁[X] (RatFunc K₁) p / algebraMap K₁[X] (RatFunc K₁) q) =
      (p.rootMultiplicity 0 : ℤ) - (q.rootMultiplicity 0 : ℤ) := by
  let r := algebraMap K₁[X] (RatFunc K₁) p / algebraMap K₁[X] (RatFunc K₁) q
  have hr_eq : algebraMap K₁[X] (RatFunc K₁) r.num / algebraMap K₁[X] (RatFunc K₁) r.denom =
      algebraMap K₁[X] (RatFunc K₁) p / algebraMap K₁[X] (RatFunc K₁) q :=
    RatFunc.num_div_denom r
  have hr_ne : r ≠ 0 := div_ne_zero
    (fun h => hp (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)))
    (fun h => hq (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)))
  have hnum_ne : r.num ≠ 0 := RatFunc.num_ne_zero hr_ne
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hcross : r.num * q = p * r.denom := by
    apply RatFunc.algebraMap_injective K₁
    rw [map_mul, map_mul]
    have hq0 : algebraMap K₁[X] (RatFunc K₁) q ≠ 0 :=
      fun h => hq (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
    have hd0 : algebraMap K₁[X] (RatFunc K₁) r.denom ≠ 0 :=
      fun h => hden_ne (RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm))
    exact (div_eq_div_iff hd0 hq0).mp hr_eq
  have hrm := congr_arg (fun f : K₁[X] => f.rootMultiplicity 0) hcross
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnum_ne hq),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp hden_ne)] at hrm
  change (r.num.rootMultiplicity 0 : ℤ) - (r.denom.rootMultiplicity 0 : ℤ) =
    (p.rootMultiplicity 0 : ℤ) - (q.rootMultiplicity 0 : ℤ)
  omega

lemma ratFuncValX_mul {a b : RatFunc K₁} (ha : a ≠ 0) (hb : b ≠ 0) :
    ratFuncValX (a * b) = ratFuncValX a + ratFuncValX b := by
  have ha' := (RatFunc.num_div_denom a).symm
  have hb' := (RatFunc.num_div_denom b).symm
  have hmul : a * b = algebraMap K₁[X] (RatFunc K₁) (a.num * b.num) /
      algebraMap K₁[X] (RatFunc K₁) (a.denom * b.denom) := by
    conv_lhs => rw [ha', hb']
    simp only [map_mul]; ring
  rw [hmul, ratFuncValX_mk (mul_ne_zero (RatFunc.num_ne_zero ha) (RatFunc.num_ne_zero hb))
    (mul_ne_zero (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero ha) (RatFunc.num_ne_zero hb)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b))]
  dsimp only [ratFuncValX]; push_cast; ring

lemma ratFuncValX_zpow {a : RatFunc K₁} (ha : a ≠ 0) (m : ℤ) :
    ratFuncValX (a ^ m) = m * ratFuncValX a := by
  have h1val : ratFuncValX (1 : RatFunc K₁) = 0 := by
    have h1 : (1 : RatFunc K₁) =
        algebraMap K₁[X] (RatFunc K₁) 1 / algebraMap K₁[X] (RatFunc K₁) 1 := by simp
    rw [h1, ratFuncValX_mk one_ne_zero one_ne_zero, sub_self]
  have hnat : ∀ n : ℕ, ratFuncValX (a ^ n) = n * ratFuncValX a := by
    intro n; induction n with
    | zero => simp [h1val]
    | succ k ih =>
        rw [pow_succ, ratFuncValX_mul (pow_ne_zero k ha) ha, ih]; push_cast; ring
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
      have hinv : ratFuncValX (a ^ (n + 1))⁻¹ = -ratFuncValX (a ^ (n + 1)) := by
        have h0 : ratFuncValX ((a ^ (n + 1))⁻¹ * a ^ (n + 1)) = 0 := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ ha), h1val]
        rw [ratFuncValX_mul (inv_ne_zero (pow_ne_zero _ ha)) (pow_ne_zero _ ha)] at h0
        omega
      rw [zpow_negSucc, hinv, hnat (n + 1)]
      have : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
      rw [this]; ring

lemma ratFuncValX_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc K₁)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ratFuncValX (∏ i ∈ s, f i) = ∑ i ∈ s, ratFuncValX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have h1 : (1 : RatFunc K₁) =
          algebraMap K₁[X] (RatFunc K₁) 1 / algebraMap K₁[X] (RatFunc K₁) 1 := by simp
      rw [h1, ratFuncValX_mk one_ne_zero one_ne_zero, sub_self]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        ratFuncValX_mul (hf a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Factor out the exact power of `X` from a nonzero polynomial `p : K₁[X]`. -/
lemma poly_factor_X {p : K₁[X]} (hp : p ≠ 0) :
    ∃ p₀ : K₁[X], p = Polynomial.X ^ (p.rootMultiplicity 0) * p₀ ∧ p₀.eval 0 ≠ 0 := by
  have hX0 : Polynomial.X - Polynomial.C (0 : K₁) = Polynomial.X := by simp
  have hdvd : Polynomial.X ^ (p.rootMultiplicity 0) ∣ p := by
    have := Polynomial.pow_rootMultiplicity_dvd p 0
    rwa [hX0] at this
  obtain ⟨p₀, hp₀⟩ := hdvd
  refine ⟨p₀, hp₀, fun h0 => ?_⟩
  have hXdvd : Polynomial.X ∣ p₀ := by
    have := Polynomial.dvd_iff_isRoot.mpr h0
    rwa [hX0] at this
  obtain ⟨p₁, rfl⟩ := hXdvd
  have hdvd1 : (Polynomial.X - Polynomial.C (0 : K₁)) ^ (p.rootMultiplicity 0 + 1) ∣ p := by
    refine ⟨p₁, ?_⟩
    rw [hX0, pow_succ]
    conv_lhs => rw [hp₀]
    ring
  have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd1
  omega

/-- **Rational Function `X`-adic Residue Lemma**:
If `d_X U = ∑ c_j (d_X Y_j / Y_j)` in `RatFunc K₁` (`CharZero K₁`), then `∑ c_j · v_X(Y_j) = 0`. -/
theorem ratFunc_logDeriv_residue {r : ℕ} (U : RatFunc K₁) (c : Fin r → K₁)
    (Y : Fin r → RatFunc K₁) (hY : ∀ j, Y j ≠ 0)
    (heq : ratFuncDerivX U =
      ∑ j : Fin r, algebraMap K₁ (RatFunc K₁) (c j) * (ratFuncDerivX (Y j) / Y j)) :
    ∑ j : Fin r, c j * (ratFuncValX (Y j) : K₁) = 0 := by
  have hX0 : (RatFunc.X : RatFunc K₁) ≠ 0 := RatFunc.X_ne_zero
  have hdX : ratFuncDerivX (RatFunc.X : RatFunc K₁) = 1 := by
    have h := ratFuncDerivX_poly (K₁ := K₁) Polynomial.X
    simpa using h
  have hY_form : ∀ j : Fin r, ∃ (A B : K₁[X]), B.eval 0 ≠ 0 ∧
      RatFunc.X * (ratFuncDerivX (Y j) / Y j) =
        algebraMap K₁ (RatFunc K₁) (ratFuncValX (Y j) : K₁) +
          RatFunc.X * (algebraMap K₁[X] (RatFunc K₁) A / algebraMap K₁[X] (RatFunc K₁) B) := by
    intro j
    have hnum_ne : (Y j).num ≠ 0 := RatFunc.num_ne_zero (hY j)
    have hden_ne : (Y j).denom ≠ 0 := RatFunc.denom_ne_zero (Y j)
    obtain ⟨p₀, hp₀, hp₀0⟩ := poly_factor_X hnum_ne
    obtain ⟨q₀, hq₀, hq₀0⟩ := poly_factor_X hden_ne
    refine ⟨p₀.derivative * q₀ - p₀ * q₀.derivative, p₀ * q₀, by simp [hp₀0, hq₀0], ?_⟩
    have hp0_ne : algebraMap K₁[X] (RatFunc K₁) p₀ ≠ 0 :=
      fun h => hp₀0 (by rw [RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)]; simp)
    have hq0_ne : algebraMap K₁[X] (RatFunc K₁) q₀ ≠ 0 :=
      fun h => hq₀0 (by rw [RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)]; simp)
    have hY_eq : Y j = RatFunc.X ^ (ratFuncValX (Y j)) *
        (algebraMap K₁[X] (RatFunc K₁) p₀ / algebraMap K₁[X] (RatFunc K₁) q₀) := by
      have hnd := (RatFunc.num_div_denom (Y j)).symm
      rw [hp₀, hq₀] at hnd
      conv_lhs => rw [hnd]
      simp only [map_mul, map_pow, ratFuncValX, zpow_sub₀ hX0, zpow_natCast]
      have hX : algebraMap K₁[X] (RatFunc K₁) Polynomial.X = RatFunc.X := rfl
      rw [hX]
      field_simp [hX0, hq0_ne]
    have hdY : ratFuncDerivX (Y j) / Y j =
        (ratFuncValX (Y j) : RatFunc K₁) / RatFunc.X +
          (algebraMap K₁[X] (RatFunc K₁) (p₀.derivative * q₀ - p₀ * q₀.derivative) /
            algebraMap K₁[X] (RatFunc K₁) (p₀ * q₀)) := by
      conv_lhs => rw [hY_eq]
      rw [ratFuncDerivX.map_mul, ratFuncDerivX.map_zpow hX0,
        ratFuncDerivX.map_div _ hq0_ne, ratFuncDerivX_poly, ratFuncDerivX_poly, hdX]
      simp only [map_sub, map_mul, mul_one]
      have hXp : (RatFunc.X : RatFunc K₁) ^ ratFuncValX (Y j) ≠ 0 := zpow_ne_zero _ hX0
      have hXsub : (RatFunc.X : RatFunc K₁) ^ (ratFuncValX (Y j) - 1) =
          (RatFunc.X : RatFunc K₁) ^ ratFuncValX (Y j) / RatFunc.X := by
        rw [zpow_sub₀ hX0, zpow_one]
      rw [hXsub]
      field_simp [hX0, hXp, hp0_ne, hq0_ne]
      ring
    rw [hdY, mul_add]
    congr 1
    · rw [mul_div_cancel₀ _ hX0]
      simp
  choose A B hB0 hY_eq using hY_form
  let Q_rhs : K₁[X] := ∏ j : Fin r, B j
  have hQ_rhs0 : Q_rhs.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hB0 j
  let P_rhs : K₁[X] := ∑ j : Fin r, Polynomial.C (c j) * A j * (∏ l ∈ Finset.univ.erase j, B l)
  let S : K₁ := ∑ j : Fin r, c j * (ratFuncValX (Y j) : K₁)
  have hQ0 : algebraMap K₁[X] (RatFunc K₁) Q_rhs ≠ 0 :=
    fun h => hQ_rhs0 (by rw [RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)]; simp)
  have hRHS : RatFunc.X * ratFuncDerivX U =
      algebraMap K₁ (RatFunc K₁) S +
        RatFunc.X * (algebraMap K₁[X] (RatFunc K₁) P_rhs / algebraMap K₁[X] (RatFunc K₁) Q_rhs) := by
    rw [heq, Finset.mul_sum]
    have h1 : (∑ j : Fin r, RatFunc.X * (algebraMap K₁ (RatFunc K₁) (c j) * (ratFuncDerivX (Y j) / Y j))) =
        ∑ j : Fin r, algebraMap K₁ (RatFunc K₁) (c j) * (RatFunc.X * (ratFuncDerivX (Y j) / Y j)) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp_rw [hY_eq, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [S, map_sum, map_mul]
    · have h2 : (∑ j : Fin r, algebraMap K₁ (RatFunc K₁) (c j) *
          (RatFunc.X * (algebraMap K₁[X] (RatFunc K₁) (A j) / algebraMap K₁[X] (RatFunc K₁) (B j)))) =
          RatFunc.X * (∑ j : Fin r, algebraMap K₁ (RatFunc K₁) (c j) *
            (algebraMap K₁[X] (RatFunc K₁) (A j) / algebraMap K₁[X] (RatFunc K₁) (B j))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h2]; congr 1
      rw [eq_div_iff hQ0, Finset.sum_mul]
      simp only [P_rhs, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hBj0 : algebraMap K₁[X] (RatFunc K₁) (B j) ≠ 0 :=
        fun h => hB0 j (by rw [RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)]; simp)
      have hQfac : Q_rhs = B j * ∏ l ∈ Finset.univ.erase j, B l :=
        (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ j)).symm
      rw [hQfac, map_mul]
      have hC_eq : algebraMap K₁[X] (RatFunc K₁) (Polynomial.C (c j)) =
          algebraMap K₁ (RatFunc K₁) (c j) := rfl
      rw [hC_eq]
      field_simp [hBj0]
  by_cases hU0 : U = 0
  · subst hU0
    rw [ratFuncDerivX.map_zero, mul_zero] at hRHS
    have hpoly : Polynomial.C S * Q_rhs + Polynomial.X * P_rhs = 0 := by
      apply RatFunc.algebraMap_injective K₁
      have h1 := congr_arg (· * algebraMap K₁[X] (RatFunc K₁) Q_rhs) hRHS
      simp only [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hQ0] at h1
      have hS : algebraMap K₁[X] (RatFunc K₁) (Polynomial.C S) = algebraMap K₁ (RatFunc K₁) S := rfl
      have hX : algebraMap K₁[X] (RatFunc K₁) Polynomial.X = RatFunc.X := rfl
      rw [map_add, map_mul, map_mul, hS, hX, map_zero]
      exact h1.symm
    have hev := congr_arg (Polynomial.eval 0) hpoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero, Polynomial.eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right hQ_rhs0
  · obtain ⟨p₀, hp₀, hp₀0⟩ := poly_factor_X (RatFunc.num_ne_zero hU0)
    obtain ⟨q₀, hq₀, hq₀0⟩ := poly_factor_X (RatFunc.denom_ne_zero U)
    let m : ℤ := ratFuncValX U
    have hq0_ne : algebraMap K₁[X] (RatFunc K₁) q₀ ≠ 0 :=
      fun h => hq₀0 (by rw [RatFunc.algebraMap_injective K₁ (h.trans (map_zero _).symm)]; simp)
    have hU_eq : U = RatFunc.X ^ m *
        (algebraMap K₁[X] (RatFunc K₁) p₀ / algebraMap K₁[X] (RatFunc K₁) q₀) := by
      have hnd := (RatFunc.num_div_denom U).symm
      rw [hp₀, hq₀] at hnd
      conv_lhs => rw [hnd]
      simp only [map_mul, map_pow, m, ratFuncValX, zpow_sub₀ hX0, zpow_natCast]
      have hX : algebraMap K₁[X] (RatFunc K₁) Polynomial.X = RatFunc.X := rfl
      rw [hX]
      field_simp [hX0, hq0_ne]
    have hLHS : RatFunc.X * ratFuncDerivX U =
        RatFunc.X ^ m *
          (algebraMap K₁[X] (RatFunc K₁) (Polynomial.C (m : K₁) * p₀ * q₀ +
              Polynomial.X * (p₀.derivative * q₀ - p₀ * q₀.derivative)) /
            algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀)) := by
      rw [hU_eq, ratFuncDerivX.map_mul, ratFuncDerivX.map_zpow hX0,
        ratFuncDerivX.map_div _ hq0_ne, ratFuncDerivX_poly, ratFuncDerivX_poly, hdX]
      have hXsub : (RatFunc.X : RatFunc K₁) ^ (m - 1) = (RatFunc.X : RatFunc K₁) ^ m / RatFunc.X := by
        rw [zpow_sub₀ hX0, zpow_one]
      rw [hXsub]
      simp only [map_add, map_sub, map_mul, mul_one]
      have hCm : algebraMap K₁[X] (RatFunc K₁) (Polynomial.C (m : K₁)) = (m : RatFunc K₁) := by
        change algebraMap K₁ (RatFunc K₁) (m : K₁) = _; simp
      have hX : algebraMap K₁[X] (RatFunc K₁) Polynomial.X = RatFunc.X := rfl
      rw [hCm, hX]
      field_simp [hX0, hq0_ne]
      ring
    let N_lhs : K₁[X] := Polynomial.C (m : K₁) * p₀ * q₀ +
      Polynomial.X * (p₀.derivative * q₀ - p₀ * q₀.derivative)
    cases hm : m with
    | ofNat k =>
        have hLHS' : RatFunc.X * ratFuncDerivX U = RatFunc.X ^ k *
            (algebraMap K₁[X] (RatFunc K₁) N_lhs / algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀)) := by
          simpa [N_lhs, hm] using hLHS
        rw [hLHS'] at hRHS
        have hpoly : Polynomial.X ^ k * N_lhs * Q_rhs =
            (Polynomial.C S * Q_rhs + Polynomial.X * P_rhs) * (q₀ * q₀) := by
          apply RatFunc.algebraMap_injective K₁
          have h1 := congr_arg (· * (algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀) *
            algebraMap K₁[X] (RatFunc K₁) Q_rhs)) hRHS
          have hqq : algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀) ≠ 0 := by
            rw [map_mul]; exact mul_ne_zero hq0_ne hq0_ne
          have hX : algebraMap K₁[X] (RatFunc K₁) Polynomial.X = RatFunc.X := rfl
          have hS : algebraMap K₁[X] (RatFunc K₁) (Polynomial.C S) = algebraMap K₁ (RatFunc K₁) S := rfl
          simp only [map_mul, map_add, map_pow, hX, hS]
          field_simp [hqq, hQ0] at h1
          rw [map_mul] at h1
          linear_combination h1
        have hev := congr_arg (Polynomial.eval 0) hpoly
        cases k with
        | zero =>
            simp only [N_lhs, hm, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, pow_zero,
              map_zero, zero_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_one, one_mul, mul_zero, add_zero, zero_add] at hev
            have hq2 : q₀.eval 0 * q₀.eval 0 ≠ 0 := mul_ne_zero hq₀0 hq₀0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right hq2)).resolve_right hQ_rhs0
        | succ k' =>
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              zero_pow (Nat.succ_ne_zero k'), zero_mul, Polynomial.eval_add, Polynomial.eval_C,
              add_zero] at hev
            have hq2 : q₀.eval 0 * q₀.eval 0 ≠ 0 := mul_ne_zero hq₀0 hq₀0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right hq2)).resolve_right hQ_rhs0
    | negSucc k =>
        exfalso
        have hLHS' : RatFunc.X * ratFuncDerivX U = (RatFunc.X ^ (k + 1))⁻¹ *
            (algebraMap K₁[X] (RatFunc K₁) N_lhs / algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀)) := by
          simpa [N_lhs, hm] using hLHS
        rw [hLHS'] at hRHS
        have hpoly : N_lhs * Q_rhs =
            Polynomial.X ^ (k + 1) * (Polynomial.C S * Q_rhs + Polynomial.X * P_rhs) * (q₀ * q₀) := by
          apply RatFunc.algebraMap_injective K₁
          have h1 := congr_arg (· * (RatFunc.X ^ (k + 1) *
            algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀) * algebraMap K₁[X] (RatFunc K₁) Q_rhs)) hRHS
          have hqq : algebraMap K₁[X] (RatFunc K₁) (q₀ * q₀) ≠ 0 := by
            rw [map_mul]; exact mul_ne_zero hq0_ne hq0_ne
          have hXp : (RatFunc.X : RatFunc K₁) ^ (k + 1) ≠ 0 := pow_ne_zero _ hX0
          have hX : algebraMap K₁[X] (RatFunc K₁) Polynomial.X = RatFunc.X := rfl
          have hS : algebraMap K₁[X] (RatFunc K₁) (Polynomial.C S) = algebraMap K₁ (RatFunc K₁) S := rfl
          simp only [map_mul, map_add, map_pow, hX, hS]
          field_simp [hXp, hqq, hQ0] at h1
          rw [map_mul] at h1
          linear_combination h1
        have hev := congr_arg (Polynomial.eval 0) hpoly
        simp only [N_lhs, hm, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, zero_pow (Nat.succ_ne_zero k), zero_mul,
          add_zero] at hev
        have hm_ne : (Int.negSucc k : K₁) ≠ 0 := by
          have : (Int.negSucc k : ℤ) ≠ 0 := by omega
          exact_mod_cast this
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hp₀0) hq₀0) hQ_rhs0 hev

end RatFuncResidue

/-! ## Section 5: Ax's Differential Schanuel Theorem -/

section AxMain

/-- `FieldDeriv` on integer powers: `δ (a ^ m) / a ^ m = m * (δ a / a)`. -/
lemma FieldDeriv.map_zpow_logDeriv {F : Type*} [Field F] {C : Subfield F}
    (δ : FieldDeriv C) {a : F} (ha : a ≠ 0) (m : ℤ) :
    δ (a ^ m) / a ^ m = (m : F) * (δ a / a) := by
  cases m with
  | ofNat k =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      induction k with
      | zero => simp [δ.map_one]
      | succ k ih =>
          rw [pow_succ, δ.map_mul, add_div, mul_div_mul_left _ _ (pow_ne_zero k ha),
            mul_comm (a ^ k) a, mul_div_mul_left _ _ ha, ih, Nat.cast_succ]
          ring
  | negSucc k =>
      have hp : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha
      have hpos : ∀ m : ℕ, δ (a ^ m) / a ^ m = (m : F) * (δ a / a) := fun m => by
        induction m with
        | zero => simp [δ.map_one]
        | succ m ih =>
            rw [pow_succ, δ.map_mul, add_div, mul_div_mul_left _ _ (pow_ne_zero m ha),
              mul_comm (a ^ m) a, mul_div_mul_left _ _ ha, ih, Nat.cast_succ]
            ring
      have hpos' := hpos (k + 1)
      rw [zpow_negSucc, δ.map_inv hp]
      have hcast : ((Int.negSucc k : ℤ) : F) = -((k + 1 : ℕ) : F) := by
        push_cast; ring
      rw [hcast]
      field_simp [hp, ha] at hpos' ⊢
      linear_combination -hpos'

/-- Any subfield of a `CharZero` field has `CharZero`. -/
lemma subfield_charZero {L : Type*} [Field L] [CharZero L] (S : Subfield L) : CharZero S :=
  ⟨fun m n h => Nat.cast_injective (R := L) (by
    have h' := congr_arg S.subtype h
    simpa only [map_natCast] using h')⟩

/-- `ratFuncValX (RatFunc.X) = 1`. -/
lemma ratFuncValX_X {K₁ : Type*} [Field K₁] [CharZero K₁] :
    ratFuncValX (RatFunc.X : RatFunc K₁) = 1 := by
  have hX : (RatFunc.X : RatFunc K₁) =
      algebraMap K₁[X] (RatFunc K₁) Polynomial.X / algebraMap K₁[X] (RatFunc K₁) 1 := by
    rw [map_one, div_one]; rfl
  rw [hX, ratFuncValX_mk Polynomial.X_ne_zero one_ne_zero]
  have h1 : (Polynomial.X : K₁[X]).rootMultiplicity 0 = 1 := by
    have := Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : K₁))
    simpa [sub_zero] using this
  have h2 : (1 : K₁[X]).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
  rw [h1, h2]; rfl

/-- Given `K₁ : Subfield L` and `t : L` transcendental over `K₁`, the subfield `E = K₁(t)`
is `K₁`-isomorphic to `RatFunc K₁` sending `RatFunc.X ↦ t`, and carries a derivation `d_t`
vanishing on `K₁` with `d_t (e r) = e (ratFuncDerivX r)` and `d_t t = 1`. -/
lemma ratFuncEquivOfTranscendental {L : Type*} [Field L] [CharZero L]
    (K₁ : Subfield L) (t : L) (ht : ¬ IsAlgebraic K₁ t) :
    let E : Subfield L := Subfield.closure ((K₁ : Set L) ∪ {t})
    letI : Algebra K₁ E :=
      (Subfield.inclusion (fun x hx => Subfield.subset_closure (Or.inl hx) : K₁ ≤ E)).toAlgebra
    haveI : CharZero K₁ := subfield_charZero K₁
    ∃ (e : RatFunc K₁ ≃ₐ[K₁] E) (dt : FieldDeriv (K₁.comap E.subtype)),
      (e RatFunc.X).1 = t ∧
      (∀ r : RatFunc K₁, dt (e r) = e (ratFuncDerivX r)) ∧
      (dt ⟨t, Subfield.subset_closure (Or.inr rfl)⟩).1 = 1 := by
  intro E
  letI : Algebra K₁ E :=
    (Subfield.inclusion (fun x hx => Subfield.subset_closure (Or.inl hx) : K₁ ≤ E)).toAlgebra
  haveI : CharZero K₁ := subfield_charZero K₁
  have hK₁E : ∀ k : K₁, (algebraMap K₁ E k).1 = k.1 := fun _ => rfl
  have ht_mem : t ∈ E := Subfield.subset_closure (Or.inr rfl)
  let tE : E := ⟨t, ht_mem⟩
  let φ : K₁[X] →ₐ[K₁] E := Polynomial.aeval tE
  have hφ_val : ∀ P : K₁[X], (φ P).1 = Polynomial.aeval t P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
        change (φ (P₁ + P₂)).1 = _; rw [map_add, map_add]; exact congr_arg₂ (· + ·) ih₁ ih₂
    | monomial k c =>
        change (Polynomial.aeval tE (Polynomial.monomial k c)).1 = _
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        rfl
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hPne
    apply ht
    refine ⟨P, hPne, ?_⟩
    rw [← hφ_val P, hP]; rfl
  have hφ_nz : ∀ y : nonZeroDivisors K₁[X], IsUnit (φ y.1) := by
    intro y
    have hy0 : y.1 ≠ 0 := nonZeroDivisors.ne_zero y.2
    have hφy : φ y.1 ≠ 0 := fun h => hy0 (hφ_inj (h.trans (map_zero φ).symm))
    exact isUnit_iff_ne_zero.mpr hφy
  let ψ_ring : RatFunc K₁ →+* E := IsLocalization.lift hφ_nz
  have hψ_poly : ∀ P : K₁[X], ψ_ring (algebraMap K₁[X] (RatFunc K₁) P) = φ P :=
    fun P => IsLocalization.lift_eq hφ_nz P
  let ψ : RatFunc K₁ →ₐ[K₁] E :=
    { toRingHom := ψ_ring
      commutes' := fun k => by
        have hk : algebraMap K₁ (RatFunc K₁) k =
            algebraMap K₁[X] (RatFunc K₁) (Polynomial.C k) := rfl
        rw [RingHom.toFun_eq_coe, hk, hψ_poly, Polynomial.aeval_C] }
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨ψ.toRingHom.injective, ?_⟩
    intro x
    let R : Subfield L := (E.subtype.comp ψ.toRingHom).fieldRange
    have hle : E ≤ R := by
      rw [Subfield.closure_le]
      rintro y (hyK₁ | hy)
      · refine ⟨algebraMap K₁ (RatFunc K₁) ⟨y, hyK₁⟩, ?_⟩
        change (ψ (algebraMap K₁ (RatFunc K₁) ⟨y, hyK₁⟩)).1 = y
        rw [ψ.commutes]; rfl
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        refine ⟨RatFunc.X, ?_⟩
        change (ψ_ring (algebraMap K₁[X] (RatFunc K₁) Polynomial.X)).1 = t
        rw [hψ_poly, Polynomial.aeval_X]
    obtain ⟨r, hr⟩ := hle x.2
    exact ⟨r, Subtype.ext hr⟩
  let e : RatFunc K₁ ≃ₐ[K₁] E := AlgEquiv.ofBijective ψ hψ_bij
  have heX : e RatFunc.X = tE := by
    change ψ_ring (algebraMap K₁[X] (RatFunc K₁) Polynomial.X) = tE
    rw [hψ_poly, Polynomial.aeval_X]
  let dt : FieldDeriv (K₁.comap E.subtype) :=
    { toFun := fun x => e (ratFuncDerivX (e.symm x))
      map_add' := fun a b => by rw [map_add, ratFuncDerivX.map_add, map_add]
      map_mul' := fun a b => by
        rw [map_mul, ratFuncDerivX.map_mul, map_add, map_mul, map_mul, e.apply_symm_apply,
          e.apply_symm_apply]
      map_const' := fun c hc => by
        have hce : c = algebraMap K₁ E ⟨c.1, hc⟩ := Subtype.ext rfl
        have hsymm : e.symm c = algebraMap K₁ (RatFunc K₁) ⟨c.1, hc⟩ := by
          conv_lhs => rw [hce]
          exact e.symm.commutes ⟨c.1, hc⟩
        have h0 : ratFuncDerivX (algebraMap K₁ (RatFunc K₁) ⟨c.1, hc⟩) = 0 :=
          ratFuncDerivX.map_const ⟨⟨c.1, hc⟩, rfl⟩
        rw [hsymm, h0, map_zero] }
  refine ⟨e, dt, congr_arg Subtype.val heX, ?_, ?_⟩
  · intro r
    change e (ratFuncDerivX (e.symm (e r))) = e (ratFuncDerivX r)
    rw [e.symm_apply_apply]
  · change (dt tE).1 = 1
    rw [← heX]
    change (e (ratFuncDerivX (e.symm (e RatFunc.X)))).1 = 1
    have hdX : ratFuncDerivX (RatFunc.X : RatFunc K₁) = 1 := by
      have hX1 : (RatFunc.X : RatFunc K₁) =
          algebraMap K₁[X] (RatFunc K₁) Polynomial.X / algebraMap K₁[X] (RatFunc K₁) 1 := by
        rw [map_one, div_one]; rfl
      change ratFuncDerivXRaw RatFunc.X = 1
      rw [hX1, ratFuncDerivXRaw_div one_ne_zero]
      simp
    rw [e.symm_apply_apply, hdX, map_one]; rfl

/-- Every element of `Subfield.closure (C ∪ s)` is a ratio of two elements of
`Algebra.adjoin C s`. -/
lemma mem_closure_eq_div_adjoin {K : Type*} [Field K] (C : Subfield K) (s : Set K)
    {a : K} (ha : a ∈ Subfield.closure ((C : Set K) ∪ s)) :
    ∃ u v : Algebra.adjoin C s, v.1 ≠ 0 ∧ a = u.1 / v.1 := by
  let A := Algebra.adjoin C s
  let R : Subfield K :=
    { carrier := { x : K | ∃ u v : A, v.1 ≠ 0 ∧ x = u.1 / v.1 }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := fun ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩ =>
        ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, by
          rw [h₁, h₂]; change _ = (u₁.1 * v₂.1 + u₂.1 * v₁.1) / (v₁.1 * v₂.1)
          field_simp [hv₁, hv₂]⟩
      neg_mem' := fun ⟨u, v, hv, h⟩ => ⟨-u, v, hv, by rw [h]; change _ = (-u.1) / v.1; ring⟩
      mul_mem' := fun ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩ =>
        ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by
          rw [h₁, h₂]; change _ = (u₁.1 * u₂.1) / (v₁.1 * v₂.1); ring⟩
      inv_mem' := fun {x} ⟨u, v, hv, h⟩ => by
        by_cases hu : u.1 = 0
        · exact ⟨0, 1, one_ne_zero, by
            rw [h, hu, zero_div, inv_zero]; change (0 : K) = (0 : K) / 1; simp⟩
        · exact ⟨v, u, hu, by rw [h, inv_div]⟩ }
  have hle : Subfield.closure ((C : Set K) ∪ s) ≤ R := by
    rw [Subfield.closure_le]
    rintro x (hxC | hxs)
    · exact ⟨⟨x, A.algebraMap_mem ⟨x, hxC⟩⟩, 1, one_ne_zero, by simp⟩
    · exact ⟨⟨x, Algebra.subset_adjoin hxs⟩, 1, one_ne_zero, by simp⟩
  exact hle ha

/-- If `z : ι → K` is `C`-algebraically independent, then `z k` is transcendental over
`C(z j | j ≠ k)`. -/
lemma not_isAlgebraic_of_algebraicIndependent {K : Type*} [Field K]
    (C : Subfield K) {ι : Type*} (z : ι → K) (hind : AlgebraicIndependent C z) (k : ι) :
    ¬ IsAlgebraic (Subfield.closure ((C : Set K) ∪ (z '' {j | j ≠ k}))) (z k) := by
  classical
  let K₁ : Subfield K := Subfield.closure ((C : Set K) ∪ (z '' {j | j ≠ k}))
  let A := Algebra.adjoin C (z '' {j | j ≠ k})
  intro ⟨P, hPne, hP0⟩
  have hcoeff : ∀ d : ℕ, ∃ u v : A, v.1 ≠ 0 ∧ (P.coeff d).1 = u.1 / v.1 :=
    fun d => mem_closure_eq_div_adjoin C (z '' {j | j ≠ k}) (P.coeff d).2
  let uA (d : ℕ) : A := (hcoeff d).choose
  let vA (d : ℕ) : A := (hcoeff d).choose_spec.choose
  have hvA_ne : ∀ d : ℕ, (vA d).1 ≠ 0 := fun d => (hcoeff d).choose_spec.choose_spec.1
  have hcoeff_eq : ∀ d : ℕ, (P.coeff d).1 = (uA d).1 / (vA d).1 :=
    fun d => (hcoeff d).choose_spec.choose_spec.2
  let D_den : A := ∏ d ∈ P.support, vA d
  have hD_ne : D_den.1 ≠ 0 := by
    have hval : D_den.1 = ∏ d ∈ P.support, (vA d).1 := map_prod A.val _ _
    rw [hval]
    exact Finset.prod_ne_zero_iff.mpr fun d _ => hvA_ne d
  -- Every element of `A` is `MvPolynomial.aeval z p` for some `p` not involving `k`.
  have hA_repr : ∀ a : A, ∃ p : MvPolynomial ι C,
      MvPolynomial.aeval z p = a.1 ∧ ∀ m ∈ p.support, m k = 0 := by
    intro ⟨a, ha⟩
    let S : Subalgebra C K :=
      { carrier := { x : K | ∃ p : MvPolynomial ι C,
            MvPolynomial.aeval z p = x ∧ ∀ m ∈ p.support, m k = 0 }
        mul_mem' := fun ⟨p₁, hp₁, hk₁⟩ ⟨p₂, hp₂, hk₂⟩ => by
          refine ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂], fun m hm => ?_⟩
          have hmem := MvPolynomial.support_mul p₁ p₂ hm
          rw [Finset.mem_add] at hmem
          obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmem
          simp [hk₁ m₁ hm₁, hk₂ m₂ hm₂]
        one_mem' := ⟨1, map_one _, fun m hm => by
          rw [MvPolynomial.support_one] at hm
          rcases Finset.mem_singleton.mp hm with rfl; simp⟩
        add_mem' := fun ⟨p₁, hp₁, hk₁⟩ ⟨p₂, hp₂, hk₂⟩ => by
          refine ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂], fun m hm => ?_⟩
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h₁ | h₂
          · exact hk₁ m h₁
          · exact hk₂ m h₂
        zero_mem' := ⟨0, map_zero _, fun m hm => by simp at hm⟩
        algebraMap_mem' := fun c => ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ _, fun m hm => by
          have hm0 : m = 0 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hm (MvPolynomial.coeff_C_of_ne_zero hne c)
          rw [hm0]; simp⟩ }
    have hle : A ≤ S := by
      rw [Algebra.adjoin_le_iff]
      rintro x ⟨j, hjk, rfl⟩
      refine ⟨MvPolynomial.X j, MvPolynomial.aeval_X z j, fun m hm => ?_⟩
      rw [MvPolynomial.support_X] at hm
      rcases Finset.mem_singleton.mp hm with rfl
      exact Finsupp.single_eq_of_ne (Ne.symm hjk)
    exact hle ha
  let qA (d : ℕ) : A := uA d * ∏ d' ∈ P.support.erase d, vA d'
  have hqA_val : ∀ d ∈ P.support, (qA d).1 = D_den.1 * (P.coeff d).1 := by
    intro d hd
    have hD_split : D_den.1 = (vA d).1 * ∏ d' ∈ P.support.erase d, (vA d').1 := by
      have hval : D_den.1 = ∏ d' ∈ P.support, (vA d').1 := map_prod A.val _ _
      rw [hval, ← Finset.mul_prod_erase P.support (fun d' => (vA d').1) hd]
    have hqval : (qA d).1 = (uA d).1 * ∏ d' ∈ P.support.erase d, (vA d').1 := by
      change A.val ((uA d) * ∏ d' ∈ P.support.erase d, vA d') = _
      rw [map_mul, map_prod]; rfl
    rw [hqval, hD_split, hcoeff_eq d]
    field_simp [hvA_ne d]
  let p_mv (d : ℕ) : MvPolynomial ι C := (hA_repr (qA d)).choose
  have hp_eval : ∀ d, MvPolynomial.aeval z (p_mv d) = (qA d).1 :=
    fun d => (hA_repr (qA d)).choose_spec.1
  have hp_nok : ∀ d, ∀ m ∈ (p_mv d).support, m k = 0 :=
    fun d => (hA_repr (qA d)).choose_spec.2
  let R : MvPolynomial ι C := ∑ d ∈ P.support, p_mv d * MvPolynomial.X k ^ d
  have hR0 : MvPolynomial.aeval z R = 0 := by
    rw [map_sum]
    have hsum : ∑ d ∈ P.support, MvPolynomial.aeval z (p_mv d * MvPolynomial.X k ^ d) =
        D_den.1 * Polynomial.aeval (z k) P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X, hp_eval d, hqA_val d hd]
      change D_den.1 * (P.coeff d).1 * z k ^ d = D_den.1 * ((P.coeff d).1 * z k ^ d)
      ring
    rw [hsum, hP0, mul_zero]
  have hR_eq0 : R = 0 := by
    rw [algebraicIndependent_iff] at hind
    exact hind R hR0
  obtain ⟨d₀, hd₀⟩ := Polynomial.support_nonempty.mpr hPne
  have hq₀_ne : (qA d₀).1 ≠ 0 := by
    rw [hqA_val d₀ hd₀]
    exact mul_ne_zero hD_ne (fun h => Polynomial.mem_support_iff.mp hd₀ (Subtype.ext h))
  have hp₀_ne : p_mv d₀ ≠ 0 := fun h => hq₀_ne (by rw [← hp_eval d₀, h, map_zero])
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp₀_ne
  let m_tot : ι →₀ ℕ := m₀ + Finsupp.single k d₀
  have hcoeff_R : R.coeff m_tot = (p_mv d₀).coeff m₀ := by
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single d₀]
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      have hle : Finsupp.single k d₀ ≤ m_tot := le_add_self
      rw [if_pos hle, add_tsub_cancel_right, mul_one]
    · intro d hd hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      split_ifs with hle
      · rw [mul_one]
        by_contra hc0
        have hmem : m_tot - Finsupp.single k d ∈ (p_mv d).support :=
          MvPolynomial.mem_support_iff.mpr hc0
        have hk0 : (m_tot - Finsupp.single k d) k = 0 := hp_nok d _ hmem
        have hm₀k : m₀ k = 0 := hp_nok d₀ m₀ hm₀
        have h1 : (m_tot - Finsupp.single k d) k = d₀ - d := by
          simp [m_tot, hm₀k]
        have h2 : d ≤ d₀ := by
          have := hle k
          simp [m_tot, hm₀k] at this
          exact this
        omega
      · rfl
    · intro h; exact absurd hd₀ h
  rw [hR_eq0, AddMonoidAlgebra.coeff_zero] at hcoeff_R
  exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff_R.symm

/-- If `z : s → K` is `C`-algebraically independent, `a : K`, and `Sum.elim z (fun _ : Unit => a)`
is NOT `C`-algebraically independent, then `a` is algebraic over `Subfield.closure (C ∪ range z)`. -/
lemma isAlgebraic_of_not_algebraicIndependent_option {K : Type*} [Field K]
    (C : Subfield K) {ι : Type*} (z : ι → K) (hind : AlgebraicIndependent C z) (a : K)
    (hdep : ¬ AlgebraicIndependent C (Option.elim' a z)) :
    IsAlgebraic (Subfield.closure ((C : Set K) ∪ Set.range z)) a := by
  classical
  let E : Subfield K := Subfield.closure ((C : Set K) ∪ Set.range z)
  rw [algebraicIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨P, hP0, hPne⟩ := hdep
  -- Decompose `P` as a polynomial in `X none` with coefficients in `MvPolynomial ι C`.
  let dmax : ℕ := P.support.sup (fun m => m none)
  let cPoly (d : ℕ) : MvPolynomial ι C :=
    ∑ m ∈ P.support.filter (fun m => m none = d),
      MvPolynomial.monomial (m.comapDomain some (Option.some_injective ι).injOn) (P.coeff m)
  have hP_eval : ∑ d ∈ Finset.range (dmax + 1),
      (MvPolynomial.aeval z (cPoly d)) * a ^ d = MvPolynomial.aeval (Option.elim' a z) P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    have hsplit : ∀ d ∈ Finset.range (dmax + 1),
        MvPolynomial.aeval z (cPoly d) * a ^ d =
          ∑ m ∈ P.support.filter (fun m => m none = d),
            ((P.coeff m : C) : K) * (m.prod fun i e => Option.elim' a z i ^ e) := by
      intro d _
      simp only [cPoly, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmd : m none = d := (Finset.mem_filter.mp hm).2
      rw [MvPolynomial.aeval_monomial]
      have hprod : m.prod (fun i e => Option.elim' a z i ^ e) =
          (m.comapDomain some (Option.some_injective ι).injOn).prod (fun i e => z i ^ e) *
            a ^ (m none) := by
        let m' := m.comapDomain some (Option.some_injective ι).injOn
        change ∏ x ∈ m.support, Option.elim' a z x ^ m x =
          (∏ i ∈ m'.support, z i ^ m' i) * a ^ (m none)
        have hsupp_eq : m.support =
            (if m none = 0 then ∅ else {none}) ∪ m'.support.image some := by
          ext x
          cases x with
          | none =>
              simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image,
                reduceCtorEq, and_false, exists_false, or_false]
              split_ifs with h0 <;> simp [h0]
          | some i =>
              simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image,
                Option.some.injEq, exists_eq_right, m', Finsupp.comapDomain_apply]
              split_ifs <;> simp
        have hdisj : Disjoint (if m none = 0 then ∅ else {none}) (m'.support.image some) := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₂
          split_ifs at hx₁ <;> simp at hx₁
        rw [hsupp_eq, Finset.prod_union hdisj,
          Finset.prod_image (fun _ _ _ _ h => Option.some_injective ι h)]
        have hnone : ∏ x ∈ (if m none = 0 then (∅ : Finset (Option ι)) else {none}),
            Option.elim' a z x ^ m x = a ^ m none := by
          split_ifs with h0
          · simp [h0]
          · simp
        rw [hnone, mul_comm]
        rfl
      rw [hprod, hmd]
      change ((P.coeff m : C) : K) *
        ((m.comapDomain some (Option.some_injective ι).injOn).prod fun i e => z i ^ e) * a ^ d = _
      ring
    rw [Finset.sum_congr rfl hsplit]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨d, _, hm, _⟩; exact hm
      · intro hm
        exact ⟨m none, Nat.lt_succ_of_le (Finset.le_sup (f := fun m => m none) hm), hm, rfl⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcPoly_mem : ∀ d, MvPolynomial.aeval z (cPoly d) ∈ E := by
    intro d
    have hle : ∀ p : MvPolynomial ι C, MvPolynomial.aeval z p ∈ E := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
          rw [MvPolynomial.aeval_C]
          exact Subfield.subset_closure (Or.inl c.2)
      | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact E.add_mem ih₁ ih₂
      | mul_X p i ih =>
          rw [map_mul, MvPolynomial.aeval_X]
          exact E.mul_mem ih (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    exact hle (cPoly d)
  let Q : E[X] := ∑ d ∈ Finset.range (dmax + 1),
    Polynomial.monomial d ⟨MvPolynomial.aeval z (cPoly d), hcPoly_mem d⟩
  have hQ0 : Polynomial.aeval a Q = 0 := by
    simp only [Q, map_sum, Polynomial.aeval_monomial]
    change ∑ d ∈ Finset.range (dmax + 1), MvPolynomial.aeval z (cPoly d) * a ^ d = 0
    rw [hP_eval, hP0]
  have hQne : Q ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hPne
    let d₀ := m₀ none
    have hd₀ : d₀ ∈ Finset.range (dmax + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun m => m none) hm₀))
    intro hQ
    have hcoeff0 : Q.coeff d₀ = 0 := by rw [hQ, Polynomial.coeff_zero]
    have hQcoeff : Q.coeff d₀ = ⟨MvPolynomial.aeval z (cPoly d₀), hcPoly_mem d₀⟩ := by
      change (Polynomial.lcoeff E d₀) Q = _
      simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro d _ hne; simp [hne]
      · intro h; exact absurd hd₀ h
    rw [hQcoeff] at hcoeff0
    have haeval0 : MvPolynomial.aeval z (cPoly d₀) = 0 := congr_arg Subtype.val hcoeff0
    have hcPoly0 : cPoly d₀ = 0 := (algebraicIndependent_iff.mp hind) (cPoly d₀) haeval0
    let m₀' := m₀.comapDomain some (Option.some_injective ι).injOn
    have hmc : (cPoly d₀).coeff m₀' = P.coeff m₀ := by
      simp only [cPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m₀]
      · simp [m₀']
      · intro m hm hne
        rw [if_neg]
        intro heq
        apply hne
        ext x
        cases x with
        | none => exact (Finset.mem_filter.mp hm).2
        | some i =>
            have := Finsupp.ext_iff.mp heq i
            simpa [m₀', Finsupp.comapDomain_apply] using this
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨hm₀, rfl⟩ : m₀ ∈ P.support.filter (fun m => m none = d₀)) h
    rw [hcPoly0, AddMonoidAlgebra.coeff_zero] at hmc
    exact MvPolynomial.mem_support_iff.mp hm₀ hmc.symm
  exact ⟨Q, hQne, hQ0⟩

/-- If `ω : s → (Fin t → F)` is `F`-linearly independent, then it remains `K`-linearly
independent in `Fin t → K` for any subfield `F : Subfield K`. -/
lemma linearIndependent_baseChange {K : Type*} [Field K] {F : Subfield K}
    {ι : Type*} [Fintype ι] {t : ℕ} (ω : ι → Fin t → F)
    (hli : LinearIndependent F ω) (a : ι → K)
    (hsum : ∀ k : Fin t, ∑ i : ι, a i * (ω i k).1 = 0) :
    ∀ i : ι, a i = 0 := by
  classical
  let f : (ι → F) →ₗ[F] (Fin t → F) :=
    { toFun := fun c k => ∑ i : ι, c i * ω i k
      map_add' := fun c₁ c₂ => by funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext k; simp [Finset.mul_sum, mul_assoc] }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 : ∑ i : ι, c i • ω i = 0 := by
      funext k
      have hk := congr_fun hc k
      simpa [f] using hk
    have hci := Fintype.linearIndependent_iff.mp hli c h0
    funext i; exact hci i
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
  let G (j : ι) (k : Fin t) : F := g (Pi.single k 1) j
  have hGω : ∀ j₁ j₂ : ι, ∑ k : Fin t, G j₁ k * ω j₂ k = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h1 : g (f (Pi.single j₂ (1 : F))) = Pi.single j₂ (1 : F) :=
      LinearMap.congr_fun hg (Pi.single j₂ (1 : F))
    have hf_single : f (Pi.single j₂ (1 : F)) = ω j₂ := by
      funext k
      simp [f, Pi.single_apply]
    rw [hf_single] at h1
    have hde : ω j₂ = ∑ k : Fin t, ω j₂ k • Pi.single k (1 : F) := by
      funext k'; simp [Pi.single_apply]
    have h2 : g (ω j₂) j₁ = ∑ k : Fin t, ω j₂ k * G j₁ k := by
      conv_lhs => rw [hde]
      rw [map_sum]
      simp [G, Finset.sum_apply]
    have h3 : g (ω j₂) j₁ = if j₁ = j₂ then 1 else 0 := by
      rw [h1, Pi.single_apply]
    rw [← h3, h2]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  intro j₁
  have hcalc : a j₁ = ∑ j₂ : ι, a j₂ * (if j₁ = j₂ then (1 : K) else 0) := by
    simp
  rw [hcalc]
  have hcast : ∀ j₂ : ι, (if j₁ = j₂ then (1 : K) else 0) =
      ∑ k : Fin t, (G j₁ k).1 * (ω j₂ k).1 := by
    intro j₂
    have h := congr_arg F.subtype (hGω j₁ j₂)
    rw [map_sum] at h
    split_ifs at h ⊢
    · exact h.symm
    · exact h.symm
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hfac : ∑ j₂ : ι, a j₂ * ((G j₁ k).1 * (ω j₂ k).1) =
      (G j₁ k).1 * ∑ j₂ : ι, a j₂ * (ω j₂ k).1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
  rw [hfac, hsum k, mul_zero]

/-- **Ax's Differential Schanuel Theorem (Ax 1971)**.
Let `K` be a field of characteristic 0 with a derivation `D : K → K` and constant subfield
`C = ker D`. If `x, y : Fin n → K` (`n > 0`) satisfy `y i ≠ 0`, `D (y i) = y i * D (x i)`, and
`D (x 0), ..., D (x (n-1))` are `ℚ`-linearly independent, then there is a `C`-algebraically
independent subset of `{x 0, ..., x (n-1), y 0, ..., y (n-1)}` of cardinality at least `n + 1`. -/
theorem ax_differential_schanuel {K : Type*} [Field K] [CharZero K]
    (D : FieldDeriv (⊥ : Subfield K))
    {n : ℕ} (hn : 0 < n) (x y : Fin n → K)
    (hy : ∀ i, y i ≠ 0)
    (hdiff : ∀ i, D (y i) = y i * D (x i))
    (hlin : LinearIndependent ℚ (fun i => D (x i))) :
    let C : Subfield K :=
      { carrier := { c : K | D c = 0 }
        zero_mem' := D.map_zero
        one_mem' := D.map_one
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [D.map_add, ha, hb, add_zero]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢; rw [D.map_neg, ha, neg_zero]
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [D.map_mul, ha, hb, mul_zero, mul_zero, add_zero]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          by_cases h0 : a = 0
          · rw [h0, inv_zero, D.map_zero]
          · rw [D.map_inv h0, ha, neg_zero, zero_div] }
    ∃ s : Finset (Fin n ⊕ Fin n),
      n + 1 ≤ s.card ∧
      AlgebraicIndependent C (fun p : s => Sum.elim x y p.1) := by
  classical
  intro C
  haveI : CharZero C := subfield_charZero C
  let xy : Fin n ⊕ Fin n → K := Sum.elim x y
  -- Step 1: Pick a maximal `C`-algebraically independent subset `s_max` of `Fin n ⊕ Fin n`.
  let validS : Finset (Finset (Fin n ⊕ Fin n)) :=
    Finset.univ.filter fun s => AlgebraicIndependent C (fun p : s => xy p.1)
  have hvalid_ne : validS.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [algebraicIndependent_iff]
    intro P hP
    have hconst : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
      ext m
      have hm0 : m = 0 := by ext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
      rw [hm0, MvPolynomial.coeff_zero_C, MvPolynomial.constantCoeff_eq]
    rw [hconst, MvPolynomial.aeval_C] at hP
    have hc0 : MvPolynomial.constantCoeff P = 0 := Subtype.ext hP
    rw [hconst, hc0, map_zero]
  obtain ⟨s_max, hs_mem, hs_max⟩ := validS.exists_max_image Finset.card hvalid_ne
  have hs_ind : AlgebraicIndependent C (fun p : s_max => xy p.1) :=
    (Finset.mem_filter.mp hs_mem).2
  by_contra hlt
  push_neg at hlt
  have hcard_le : s_max.card ≤ n := by
    by_contra h
    exact hlt s_max (not_le.mp h) hs_ind
  -- Define `F = C(x, y)` and `E_max = C(xy '' s_max)`.
  let gensF : Finset K := Finset.univ.image xy
  let E_max : Subfield K := Subfield.closure ((C : Set K) ∪ Set.range (fun p : s_max => xy p.1))
  let F : Subfield K := Subfield.closure ((C : Set K) ∪ (gensF : Set K))
  haveI : CharZero F := subfield_charZero F
  haveI : CharZero E_max := subfield_charZero E_max
  have hCE : C ≤ E_max := fun c hc => Subfield.subset_closure (Or.inl hc)
  have hEF : E_max ≤ F := by
    rw [Subfield.closure_le]
    rintro a (haC | ⟨p, rfl⟩)
    · exact Subfield.subset_closure (Or.inl haC)
    · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem xy (Finset.mem_univ _))))
  have hCF : C ≤ F := le_trans hCE hEF
  have hxF : ∀ i, x i ∈ F := fun i =>
    Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩)))
  have hyF : ∀ i, y i ∈ F := fun i =>
    Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩)))
  have hF_eq : Subfield.closure ((E_max : Set K) ∪ (gensF : Set K)) = F := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro a (haE | hag)
      · exact hEF haE
      · exact Subfield.subset_closure (Or.inr hag)
    · rw [Subfield.closure_le]
      rintro a (haC | hag)
      · exact Subfield.subset_closure (Or.inl (hCE haC))
      · exact Subfield.subset_closure (Or.inr hag)
  have hgens_alg : ∀ α ∈ gensF, IsAlgebraic E_max α := by
    intro α hα
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hα
    by_cases hq : q ∈ s_max
    · exact isAlgebraic_algebraMap (⟨xy q, Subfield.subset_closure (Or.inr ⟨⟨q, hq⟩, rfl⟩)⟩ : E_max)
    · apply isAlgebraic_of_not_algebraicIndependent_option C (fun p : s_max => xy p.1) hs_ind (xy q)
      intro hind_opt
      let s' := insert q s_max
      have hs'_ind : AlgebraicIndependent C (fun p : s' => xy p.1) := by
        let e_idx : s' ≃ Option s_max :=
          { toFun := fun ⟨p, hp⟩ => if h : p = q then none else some ⟨p, (Finset.mem_insert.mp hp).resolve_left h⟩
            invFun := Option.elim' ⟨q, Finset.mem_insert_self q s_max⟩
              (fun p => ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
            left_inv := fun ⟨p, hp⟩ => by
              dsimp only; split_ifs with h
              · subst h; rfl
              · rfl
            right_inv := fun o => by
              cases o with
              | none => simp
              | some p =>
                  have hne : p.1 ≠ q := fun h => hq (h ▸ p.2)
                  simp [hne] }
        have hcomp : (fun p : s' => xy p.1) = Option.elim' (xy q) (fun p : s_max => xy p.1) ∘ e_idx := by
          funext ⟨p, hp⟩
          change xy p = Option.elim' (xy q) (fun p : s_max => xy p.1)
            (if h : p = q then none else some ⟨p, (Finset.mem_insert.mp hp).resolve_left h⟩)
          split_ifs with h
          · subst h; rfl
          · rfl
        rw [hcomp]
        exact hind_opt.comp e_idx e_idx.injective
      have hs'_valid : s' ∈ validS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_ind⟩
      have hle := hs_max s' hs'_valid
      rw [Finset.card_insert_of_notMem hq] at hle
      omega
  -- Index `s_max` by `Fin t` where `t = s_max.card ≤ n`.
  let t : ℕ := s_max.card
  let e_s : Fin t ≃ s_max := (Fintype.equivFinOfCardEq (Fintype.card_coe s_max)).symm
  let z : Fin t → K := fun k => xy (e_s k).1
  have hz_ind : AlgebraicIndependent C z := hs_ind.comp e_s e_s.injective
  have hz_mem_E : ∀ k : Fin t, z k ∈ E_max := fun k =>
    Subfield.subset_closure (Or.inr ⟨e_s k, rfl⟩)
  have hz_mem_F : ∀ k : Fin t, z k ∈ F := fun k => hEF (hz_mem_E k)
  -- Step 2: Construct coordinate derivations `d_coord k : FieldDeriv (C.comap F.subtype)`.
  have hex_coord : ∀ k : Fin t, ∃ d : FieldDeriv (C.comap F.subtype),
      ∀ j : Fin t, (d ⟨z j, hz_mem_F j⟩).1 = if j = k then 1 else 0 := by
    intro k
    let K₁ : Subfield K := Subfield.closure ((C : Set K) ∪ (z '' {j | j ≠ k}))
    have hzk_tr : ¬ IsAlgebraic K₁ (z k) := not_isAlgebraic_of_algebraicIndependent C z hz_ind k
    obtain ⟨_, dt, _, _, hdt_zk⟩ := ratFuncEquivOfTranscendental K₁ (z k) hzk_tr
    let E₁ : Subfield K := Subfield.closure ((K₁ : Set K) ∪ {z k})
    have hE₁_eq : E₁ = E_max := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        rintro a (haK₁ | ha)
        · exact (Subfield.closure_le.mpr (by
            rintro b (hbC | ⟨j, _, rfl⟩)
            · exact hCE hbC
            · exact hz_mem_E j)) haK₁
        · rw [Set.mem_singleton_iff] at ha; rw [ha]; exact hz_mem_E k
      · rw [Subfield.closure_le]
        rintro a (haC | ⟨p, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl haC)))
        · let j := e_s.symm p
          have hzj : z j = xy p.1 := by simp [z, j]
          change xy p.1 ∈ E₁
          rw [← hzj]
          by_cases hjk : j = k
          · rw [hjk]; exact Subfield.subset_closure (Or.inr rfl)
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨j, hjk, rfl⟩)))
    let dt_C : FieldDeriv (C.comap E₁.subtype) :=
      { toFun := dt.toFun
        map_add' := dt.map_add'
        map_mul' := dt.map_mul'
        map_const' := fun c hc => dt.map_const (Subfield.subset_closure (Or.inl hc)) }
    let dE : FieldDeriv (C.comap E_max.subtype) := congrSubfield hE₁_eq dt_C
    obtain ⟨dF', hdF'⟩ := exists_extend_finset C gensF E_max hCE hgens_alg dE
    let dF : FieldDeriv (C.comap F.subtype) := congrSubfield hF_eq dF'
    refine ⟨dF, fun j => ?_⟩
    have h1 : (dF ⟨z j, hz_mem_F j⟩).1 = (dE ⟨z j, hz_mem_E j⟩).1 := by
      have h1a := congrSubfield_apply hF_eq dF'
        ⟨z j, Subfield.subset_closure (Or.inl (hz_mem_E j))⟩
      have h1b := hdF' ⟨z j, hz_mem_E j⟩
      exact h1a.trans h1b
    rw [h1]
    have hzj_E₁ : z j ∈ E₁ := by rw [hE₁_eq]; exact hz_mem_E j
    have h2 : (dE ⟨z j, hz_mem_E j⟩).1 = (dt ⟨z j, hzj_E₁⟩).1 :=
      congrSubfield_apply hE₁_eq dt_C ⟨z j, hzj_E₁⟩
    rw [h2]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]; exact hdt_zk
    · rw [if_neg hjk]
      have hmem : z j ∈ K₁ := Subfield.subset_closure (Or.inr ⟨j, hjk, rfl⟩)
      have h0 := dt.map_const (c := ⟨z j, hzj_E₁⟩) hmem
      exact congr_arg Subtype.val h0
  let d_coord (k : Fin t) : FieldDeriv (C.comap F.subtype) := (hex_coord k).choose
  have hd_coord_z : ∀ k j : Fin t, (d_coord k ⟨z j, hz_mem_F j⟩).1 = if j = k then 1 else 0 :=
    fun k => (hex_coord k).choose_spec
  -- Helper: any `a : F` is algebraic over `E_max` (since `F = E_max(gensF)` and every generator is algebraic over `E_max`).
  have hF_alg_E : ∀ a : F, IsAlgebraic (E_max.comap F.subtype) a := by
    let E_in_F : Subfield F := E_max.comap F.subtype
    let A_alg : IntermediateField E_in_F F :=
      IntermediateField.adjoin E_in_F (Set.image (fun α : gensF => (⟨α.1, Subfield.subset_closure (Or.inr α.2)⟩ : F)) Set.univ)
    have hA_top : ∀ a : F, a ∈ A_alg := by
      intro a
      let R : Subfield K :=
        { carrier := { x : K | ∃ hx : x ∈ F, (⟨x, hx⟩ : F) ∈ A_alg }
          zero_mem' := ⟨F.zero_mem, A_alg.zero_mem⟩
          one_mem' := ⟨F.one_mem, A_alg.one_mem⟩
          add_mem' := fun ⟨hx, hAx⟩ ⟨hy, hAy⟩ => ⟨F.add_mem hx hy, A_alg.add_mem hAx hAy⟩
          neg_mem' := fun ⟨hx, hAx⟩ => ⟨F.neg_mem hx, A_alg.neg_mem hAx⟩
          mul_mem' := fun ⟨hx, hAx⟩ ⟨hy, hAy⟩ => ⟨F.mul_mem hx hy, A_alg.mul_mem hAx hAy⟩
          inv_mem' := fun {x} ⟨hx, hAx⟩ => ⟨F.inv_mem hx, A_alg.inv_mem hAx⟩ }
      have hle : F ≤ R := by
        rw [← hF_eq, Subfield.closure_le]
        rintro x (hxE | hxg)
        · exact ⟨hEF hxE, A_alg.algebraMap_mem ⟨⟨x, hEF hxE⟩, hxE⟩⟩
        · exact ⟨Subfield.subset_closure (Or.inr hxg),
            IntermediateField.subset_adjoin E_in_F _ ⟨⟨x, hxg⟩, Set.mem_univ _, rfl⟩⟩
      exact (hle a.2).2
    have hfin : FiniteDimensional E_in_F A_alg := by
      apply IntermediateField.finiteDimensional_adjoin
      rintro y ⟨⟨α, hα⟩, _, rfl⟩
      obtain ⟨P, hPne, hP0⟩ := hgens_alg α hα
      let toEinF : E_max →+* E_in_F :=
        { toFun := fun e => ⟨⟨e.1, hEF e.2⟩, e.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have halg : IsAlgebraic E_in_F (⟨α, Subfield.subset_closure (Or.inr hα)⟩ : F) := by
        refine ⟨P.map toEinF, Polynomial.map_ne_zero hPne, ?_⟩
        apply Subtype.ext
        change F.subtype (Polynomial.aeval ⟨α, Subfield.subset_closure (Or.inr hα)⟩ (P.map toEinF)) = 0
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, map_sum]
        have hval : ∑ i ∈ Finset.range (P.natDegree + 1),
            F.subtype (((algebraMap E_in_F F).comp toEinF) (P.coeff i) *
              ⟨α, Subfield.subset_closure (Or.inr hα)⟩ ^ i) = Polynomial.aeval α P := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow]; rfl
        rw [hval, hP0]
      exact halg.isIntegral
    intro a
    have hint : IsIntegral E_in_F (⟨a, hA_top a⟩ : A_alg) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨P, hPmon, hP0⟩ := hint
    refine ⟨P, hPmon.ne_zero, ?_⟩
    have h1 := congr_arg A_alg.val hP0
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply, map_zero] at h1
    exact h1
  -- Every `δ : FieldDeriv (C.comap F.subtype)` is `∑ k, δ (z k) • d_coord k`.
  have hderiv_basis : ∀ (δ : FieldDeriv (C.comap F.subtype)) (a : F),
      δ a = ∑ k : Fin t, δ ⟨z k, hz_mem_F k⟩ * d_coord k a := by
    intro δ a
    let δ' : FieldDeriv (C.comap F.subtype) :=
      ∑ k : Fin t, δ ⟨z k, hz_mem_F k⟩ • d_coord k
    have hδ'_apply : ∀ b : F, δ' b = ∑ k : Fin t, δ ⟨z k, hz_mem_F k⟩ * d_coord k b := by
      intro b
      change (∑ k : Fin t, δ ⟨z k, hz_mem_F k⟩ • d_coord k) b = _
      induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
      | empty => simp; rfl
      | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          exact congr_arg₂ (· + ·) rfl ih
    rw [← hδ'_apply a]
    have hE_eq : ∀ b : F, b ∈ E_max.comap F.subtype → δ b = δ' b := by
      let R : Subfield K :=
        { carrier := { x : K | ∃ hx : x ∈ F, δ ⟨x, hx⟩ = δ' ⟨x, hx⟩ }
          zero_mem' := ⟨F.zero_mem, by change δ 0 = δ' 0; rw [δ.map_zero, δ'.map_zero]⟩
          one_mem' := ⟨F.one_mem, by change δ 1 = δ' 1; rw [δ.map_one, δ'.map_one]⟩
          add_mem' := fun ⟨hx, h1⟩ ⟨hy, h2⟩ =>
            ⟨F.add_mem hx hy, by
              change δ (⟨_, hx⟩ + ⟨_, hy⟩) = δ' (⟨_, hx⟩ + ⟨_, hy⟩)
              rw [δ.map_add, δ'.map_add, h1, h2]⟩
          neg_mem' := fun ⟨hx, h1⟩ =>
            ⟨F.neg_mem hx, by
              change δ (-⟨_, hx⟩) = δ' (-⟨_, hx⟩)
              rw [δ.map_neg, δ'.map_neg, h1]⟩
          mul_mem' := fun ⟨hx, h1⟩ ⟨hy, h2⟩ =>
            ⟨F.mul_mem hx hy, by
              change δ (⟨_, hx⟩ * ⟨_, hy⟩) = δ' (⟨_, hx⟩ * ⟨_, hy⟩)
              rw [δ.map_mul, δ'.map_mul, h1, h2]⟩
          inv_mem' := fun {x} ⟨hx, h1⟩ =>
            ⟨F.inv_mem hx, by
              by_cases hx0 : (⟨x, hx⟩ : F) = 0
              · have hx0' : x = 0 := congr_arg Subtype.val hx0
                subst hx0'
                have hinv0 : (⟨(0 : K)⁻¹, F.inv_mem hx⟩ : F) = 0 := Subtype.ext inv_zero
                rw [hinv0, δ.map_zero, δ'.map_zero]
              · change δ (⟨x, hx⟩⁻¹) = δ' (⟨x, hx⟩⁻¹)
                rw [δ.map_inv hx0, δ'.map_inv hx0, h1]⟩ }
      have hle : E_max ≤ R := by
        rw [Subfield.closure_le]
        rintro x (hxC | ⟨p, rfl⟩)
        · exact ⟨hCF hxC, by rw [δ.map_const hxC, δ'.map_const hxC]⟩
        · let j := e_s.symm p
          have hzj : z j = xy p.1 := by simp [z, j]
          change xy p.1 ∈ R
          rw [← hzj]
          refine ⟨hz_mem_F j, ?_⟩
          rw [hδ'_apply]
          apply Subtype.ext
          change (δ ⟨z j, hz_mem_F j⟩).1 = F.subtype (∑ k : Fin t, δ ⟨z k, hz_mem_F k⟩ * d_coord k ⟨z j, hz_mem_F j⟩)
          rw [map_sum]
          rw [Finset.sum_eq_single j]
          · change (δ ⟨z j, hz_mem_F j⟩).1 = (δ ⟨z j, hz_mem_F j⟩).1 * (d_coord j ⟨z j, hz_mem_F j⟩).1
            rw [hd_coord_z j j, if_pos rfl, mul_one]
          · intro k _ hkj
            change (δ ⟨z k, hz_mem_F k⟩).1 * (d_coord k ⟨z j, hz_mem_F j⟩).1 = 0
            rw [hd_coord_z k j, if_neg (Ne.symm hkj), mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
      intro b hb
      exact (hle hb).2
    exact FieldDeriv.eq_of_isAlgebraic hE_eq (hF_alg_E a)
  -- Step 3: Chain rule: `D a.1 = ∑ k, (d_coord k a).1 * D (z k)` for all `a : F`.
  have hchain : ∀ a : F, D a.1 = ∑ k : Fin t, (d_coord k a).1 * D (z k) := by
    let D_rhs (a : F) : K := ∑ k : Fin t, (d_coord k a).1 * D (z k)
    -- `D` and `D_rhs` are both derivations `F → K` vanishing on `C` and agreeing on `z k`,
    -- hence agreeing on `E_max`, hence agreeing on `F` by minimal polynomial over `E_max`!
    have hDrhs_add : ∀ a b : F, D_rhs (a + b) = D_rhs a + D_rhs b := fun a b => by
      simp only [D_rhs, FieldDeriv.map_add, Subfield.coe_add, add_mul, Finset.sum_add_distrib]
    have hDrhs_mul : ∀ a b : F, D_rhs (a * b) = a.1 * D_rhs b + b.1 * D_rhs a := fun a b => by
      simp only [D_rhs, FieldDeriv.map_mul, Subfield.coe_add, Subfield.coe_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hDrhs_zero : D_rhs 0 = 0 := by simp [D_rhs, FieldDeriv.map_zero]
    have hDrhs_one : D_rhs 1 = 0 := by simp [D_rhs, FieldDeriv.map_one]
    have hDrhs_neg : ∀ a : F, D_rhs (-a) = -D_rhs a := fun a => by
      have h := hDrhs_add a (-a); rw [add_neg_cancel, hDrhs_zero] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have hDrhs_inv : ∀ a : F, a ≠ 0 → D_rhs a⁻¹ = -D_rhs a / a.1 ^ 2 := fun a ha => by
      have h := hDrhs_mul a a⁻¹
      rw [mul_inv_cancel₀ ha, hDrhs_one] at h
      have ha1 : a.1 ≠ 0 := fun h0 => ha (Subtype.ext h0)
      change 0 = a.1 * D_rhs a⁻¹ + a.1⁻¹ * D_rhs a at h
      field_simp [ha1] at h ⊢
      linear_combination -h
    have hE_eq : ∀ a : F, a.1 ∈ E_max → D a.1 = D_rhs a := by
      let R : Subfield K :=
        { carrier := { x : K | ∃ hx : x ∈ F, D x = D_rhs ⟨x, hx⟩ }
          zero_mem' := ⟨F.zero_mem, by rw [D.map_zero]; exact hDrhs_zero.symm⟩
          one_mem' := ⟨F.one_mem, by rw [D.map_one]; exact hDrhs_one.symm⟩
          add_mem' := fun ⟨hx, h1⟩ ⟨hy, h2⟩ =>
            ⟨F.add_mem hx hy, by
              rw [D.map_add, h1, h2]; exact (hDrhs_add ⟨_, hx⟩ ⟨_, hy⟩).symm⟩
          neg_mem' := fun ⟨hx, h1⟩ =>
            ⟨F.neg_mem hx, by rw [D.map_neg, h1]; exact (hDrhs_neg ⟨_, hx⟩).symm⟩
          mul_mem' := fun ⟨hx, h1⟩ ⟨hy, h2⟩ =>
            ⟨F.mul_mem hx hy, by
              rw [D.map_mul, h1, h2]; exact (hDrhs_mul ⟨_, hx⟩ ⟨_, hy⟩).symm⟩
          inv_mem' := fun {x} ⟨hx, h1⟩ =>
            ⟨F.inv_mem hx, by
              by_cases hx0 : x = 0
              · subst hx0
                have hinv0 : (⟨(0 : K)⁻¹, F.inv_mem hx⟩ : F) = 0 := Subtype.ext inv_zero
                rw [hinv0, inv_zero, D.map_zero, hDrhs_zero]
              · have hxF0 : (⟨x, hx⟩ : F) ≠ 0 := fun h => hx0 (congr_arg Subtype.val h)
                rw [D.map_inv hx0, h1]; exact (hDrhs_inv ⟨x, hx⟩ hxF0).symm⟩ }
      have hle : E_max ≤ R := by
        rw [Subfield.closure_le]
        rintro x (hxC | ⟨p, rfl⟩)
        · refine ⟨hCF hxC, ?_⟩
          rw [show D x = 0 from hxC]
          symm
          exact Finset.sum_eq_zero fun k _ => by
            rw [show d_coord k ⟨x, hCF hxC⟩ = 0 from (d_coord k).map_const hxC]
            simp
        · let j := e_s.symm p
          have hzj : z j = xy p.1 := by simp [z, j]
          change xy p.1 ∈ R
          rw [← hzj]
          refine ⟨hz_mem_F j, ?_⟩
          dsimp only [D_rhs]
          rw [Finset.sum_eq_single j]
          · rw [hd_coord_z j j, if_pos rfl, one_mul]
          · intro k _ hkj; rw [hd_coord_z k j, if_neg (Ne.symm hkj), zero_mul]
          · intro h; exact absurd (Finset.mem_univ j) h
      intro a haE
      exact (hle haE).2
    intro a
    obtain ⟨P, hPne, hP0⟩ := hF_alg_E a
    let E_in_F := E_max.comap F.subtype
    let Q := minpoly E_in_F a
    have halg : IsAlgebraic E_in_F a := ⟨P, hPne, hP0⟩
    have hQ0 : Polynomial.aeval a Q = 0 := minpoly.aeval E_in_F a
    have hQ'_ne : Polynomial.aeval a Q.derivative ≠ 0 := by
      intro h0
      have hdiv : Q ∣ Q.derivative := minpoly.dvd E_in_F a h0
      have hdeg_lt : Q.derivative.natDegree < Q.natDegree :=
        Polynomial.natDegree_derivative_lt (ne_of_gt (minpoly.natDegree_pos halg.isIntegral))
      have hder0 : Q.derivative = 0 := by
        by_contra hne
        exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdiv hne) hdeg_lt
      exact (ne_of_gt (minpoly.natDegree_pos halg.isIntegral))
        (Polynomial.derivative_eq_zero.mp hder0)
    -- Apply `D` and `D_rhs` to `Q(a) = 0`.
    have hD_eval : ∀ R : E_in_F[X],
        D (Polynomial.aeval a R).1 =
          (∑ k ∈ R.support, D (R.coeff k).1.1 * a.1 ^ k) + (Polynomial.aeval a R.derivative).1 * D a.1 := by
      intro R
      induction R using Polynomial.induction_on' with
      | add R₁ R₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.derivative_add, map_add, Subfield.coe_add, Subfield.coe_add,
            D.map_add, ih₁, ih₂]
          have hsupp : ∑ k ∈ (R₁ + R₂).support, D ((R₁ + R₂).coeff k).1.1 * a.1 ^ k =
              (∑ k ∈ R₁.support, D (R₁.coeff k).1.1 * a.1 ^ k) +
              (∑ k ∈ R₂.support, D (R₂.coeff k).1.1 * a.1 ^ k) := by
            let U := R₁.support ∪ R₂.support
            have h1 : ∑ k ∈ (R₁ + R₂).support, D ((R₁ + R₂).coeff k).1.1 * a.1 ^ k =
                ∑ k ∈ U, D ((R₁ + R₂).coeff k).1.1 * a.1 ^ k :=
              Finset.sum_subset Polynomial.support_add fun k _ hk => by
                rw [Polynomial.notMem_support_iff.mp hk]; simp [D.map_zero]
            have h2 : ∑ k ∈ R₁.support, D (R₁.coeff k).1.1 * a.1 ^ k =
                ∑ k ∈ U, D (R₁.coeff k).1.1 * a.1 ^ k :=
              Finset.sum_subset Finset.subset_union_left fun k _ hk => by
                rw [Polynomial.notMem_support_iff.mp hk]; simp [D.map_zero]
            have h3 : ∑ k ∈ R₂.support, D (R₂.coeff k).1.1 * a.1 ^ k =
                ∑ k ∈ U, D (R₂.coeff k).1.1 * a.1 ^ k :=
              Finset.sum_subset Finset.subset_union_right fun k _ hk => by
                rw [Polynomial.notMem_support_iff.mp hk]; simp [D.map_zero]
            rw [h1, h2, h3, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Polynomial.coeff_add]; change D ((R₁.coeff k).1.1 + (R₂.coeff k).1.1) * _ = _
            rw [D.map_add, add_mul]
          rw [hsupp]; ring
      | monomial k c =>
          by_cases hc : c = 0
          · subst hc; simp [D.map_zero]
          · rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
              Polynomial.support_monomial k hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]
            change D (c.1.1 * a.1 ^ k) = D c.1.1 * a.1 ^ k + (c.1.1 * (k : K) * a.1 ^ (k - 1)) * D a.1
            rw [D.map_mul, D.map_pow]
            ring
    have hDrhs_eval : ∀ R : E_in_F[X],
        D_rhs (Polynomial.aeval a R) =
          (∑ k ∈ R.support, D_rhs (R.coeff k).1 * a.1 ^ k) + (Polynomial.aeval a R.derivative).1 * D_rhs a := by
      intro R
      dsimp only [D_rhs]
      have h1 : ∀ j : Fin t, (d_coord j (Polynomial.aeval a R)).1 =
          (∑ k ∈ R.support, (d_coord j (R.coeff k).1).1 * a.1 ^ k) +
          (Polynomial.aeval a R.derivative).1 * (d_coord j a).1 := by
        intro j
        let RF : F[X] := R.map (algebraMap E_in_F F)
        have hRF := (d_coord j).eval_mapPoly_add RF a
        have hRF_eval : RF.eval a = Polynomial.aeval a R := by
          rw [← Polynomial.eval₂_eq_eval_map]; rfl
        have hRF_der : RF.derivative.eval a = Polynomial.aeval a R.derivative := by
          rw [Polynomial.derivative_map R (algebraMap E_in_F F), ← Polynomial.eval₂_eq_eval_map]; rfl
        rw [hRF_eval, hRF_der] at hRF
        have hval := congr_arg Subtype.val hRF
        rw [Subfield.coe_add, Subfield.coe_mul] at hval
        rw [hval]
        congr 1
        simp only [FieldDeriv.mapPoly, FieldDeriv.eval_finset_sum', Polynomial.eval_monomial]
        change F.subtype (∑ x ∈ RF.support, d_coord j (RF.coeff x) * a ^ x) = _
        rw [map_sum]
        have hsupp : RF.support = R.support :=
          Polynomial.support_map_of_injective R (algebraMap E_in_F F).injective
        rw [hsupp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, Polynomial.coeff_map]; rfl
      simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have h1 := hD_eval Q
    have h2 := hDrhs_eval Q
    rw [hQ0] at h1 h2
    change D 0 = _ at h1
    rw [D.map_zero] at h1
    rw [hDrhs_zero] at h2
    have hsum_eq : ∑ k ∈ Q.support, D (Q.coeff k).1.1 * a.1 ^ k =
        ∑ k ∈ Q.support, D_rhs (Q.coeff k).1 * a.1 ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [hE_eq (Q.coeff k).1 (Q.coeff k).2]
    rw [hsum_eq] at h1
    have hQ'_neK : (Polynomial.aeval a Q.derivative).1 ≠ 0 :=
      fun h0 => hQ'_ne (Subtype.ext h0)
    have hdiff_eq : (Polynomial.aeval a Q.derivative).1 * (D a.1 - D_rhs a) = 0 := by
      linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_eq).resolve_left hQ'_neK)
  -- Step 4: Commutativity `(d_coord l).bracket (d_coord k) = 0`.
  have hcomm : ∀ l k : Fin t, ∀ a : F, d_coord l (d_coord k a) = d_coord k (d_coord l a) := by
    intro l k a
    have hbr := hderiv_basis ((d_coord l).bracket (d_coord k)) a
    have h0 : ∀ j : Fin t, ((d_coord l).bracket (d_coord k)) ⟨z j, hz_mem_F j⟩ = 0 := by
      intro j
      change d_coord l (d_coord k ⟨z j, hz_mem_F j⟩) - d_coord k (d_coord l ⟨z j, hz_mem_F j⟩) = 0
      have h1 : d_coord k ⟨z j, hz_mem_F j⟩ = if j = k then 1 else 0 := by
        apply Subtype.ext; rw [hd_coord_z k j]; split_ifs <;> rfl
      have h2 : d_coord l ⟨z j, hz_mem_F j⟩ = if j = l then 1 else 0 := by
        apply Subtype.ext; rw [hd_coord_z l j]; split_ifs <;> rfl
      rw [h1, h2]
      split_ifs <;> simp [FieldDeriv.map_one, FieldDeriv.map_zero]
    simp_rw [h0, zero_mul, Finset.sum_const_zero] at hbr
    exact sub_eq_zero.mp hbr
  -- Step 5: Define `ω i k := d_coord k (x i) - d_coord k (y i) / y i` in `F`, show `ω` is `F`-linearly dependent.
  let xF (i : Fin n) : F := ⟨x i, hxF i⟩
  let yF (i : Fin n) : F := ⟨y i, hyF i⟩
  have hyF_ne : ∀ i, yF i ≠ 0 := fun i h => hy i (congr_arg Subtype.val h)
  let ω (i : Fin n) (k : Fin t) : F := d_coord k (xF i) - d_coord k (yF i) / yF i
  have hω_dot : ∀ i : Fin n, ∑ k : Fin t, (ω i k).1 * D (z k) = 0 := by
    intro i
    have h1 : ∑ k : Fin t, (ω i k).1 * D (z k) =
        (∑ k : Fin t, (d_coord k (xF i)).1 * D (z k)) -
        (∑ k : Fin t, (d_coord k (yF i)).1 * D (z k)) / y i := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((d_coord k (xF i)).1 - (d_coord k (yF i)).1 / y i) * D (z k) = _
      ring
    rw [h1, ← hchain (xF i), ← hchain (yF i)]
    change D (x i) - D (y i) / y i = 0
    rw [hdiff i, mul_div_cancel_left₀ _ (hy i), sub_self]
  have hDz_ne : ∃ k₀ : Fin t, D (z k₀) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hDx0 : D (x ⟨0, hn⟩) = 0 := by
      have hc := hchain (xF ⟨0, hn⟩)
      simp_rw [hall, mul_zero, Finset.sum_const_zero] at hc
      exact hc
    exact (hlin.ne_zero ⟨0, hn⟩) hDx0
  have hω_dep : ¬ LinearIndependent F ω := by
    intro hli
    have hcard_ge : n ≤ t := by
      have h := hli.fintype_card_le_finrank
      simp [Module.finrank_pi] at h
      exact h
    have hnt : n = t := le_antisymm hcard_ge hcard_le
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hspan : Submodule.span F (Set.range ω) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp [hnt])
    obtain ⟨k₀, hk₀⟩ := hDz_ne
    have hmem : Pi.single k₀ (1 : F) ∈ Submodule.span F (Set.range ω) := by
      rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hzero : D (z k₀) = 0 := by
      have h1 : D (z k₀) = ∑ k : Fin t, ((Pi.single k₀ (1 : F) : Fin t → F) k).1 * D (z k) := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [h1, ← hc]
      have h2 : ∑ k : Fin t, ((∑ i : Fin n, c i • ω i) k).1 * D (z k) =
          ∑ i : Fin n, (c i).1 * ∑ k : Fin t, (ω i k).1 * D (z k) := by
        have hcoe : ∀ k : Fin t, ((∑ i : Fin n, c i • ω i) k).1 =
            ∑ i : Fin n, (c i).1 * (ω i k).1 := fun k => by
          rw [Finset.sum_apply]
          change F.subtype (∑ i : Fin n, c i * ω i k) = _
          rw [map_sum]; rfl
        simp_rw [hcoe, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h2]
      exact Finset.sum_eq_zero fun i _ => by rw [hω_dot i, mul_zero]
    exact hk₀ hzero
  -- Step 6: Pick minimal `F`-linearly dependent `S ⊆ Fin n`, show coefficients lie in `C`.
  let depSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => ¬ LinearIndependent F (fun i : S => ω i.1)
  have hdep_ne : depSets.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hli
    apply hω_dep
    have : ω = (fun i : (Finset.univ : Finset (Fin n)) => ω i.1) ∘
        (fun i => ⟨i, Finset.mem_univ i⟩) := rfl
    rw [this]
    exact hli.comp (fun i => ⟨i, Finset.mem_univ i⟩) (fun _ _ h => congr_arg Subtype.val h)
  obtain ⟨S, hS_mem, hS_min⟩ := depSets.exists_min_image Finset.card hdep_ne
  have hS_dep : ¬ LinearIndependent F (fun i : S => ω i.1) := (Finset.mem_filter.mp hS_mem).2
  rw [Fintype.not_linearIndependent_iff] at hS_dep
  obtain ⟨gS, hgS_sum, ⟨i₀S, hi₀_ne⟩⟩ := hS_dep
  let i₀ : Fin n := i₀S.1
  let S' : Finset (Fin n) := S.erase i₀
  have hS'_li : LinearIndependent F (fun j : S' => ω j.1) := by
    by_contra hdep'
    have hmem' : S' ∈ depSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep'⟩
    have hle := hS_min S' hmem'
    have hlt' : S'.card < S.card := Finset.card_erase_lt_of_mem i₀S.2
    omega
  let fS (j : S') : F := gS ⟨j.1, Finset.mem_of_mem_erase j.2⟩ / gS i₀S
  have hrel : ∀ k : Fin t, ω i₀ k + ∑ j : S', fS j * ω j.1 k = 0 := by
    intro k
    have hk := congr_fun hgS_sum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have hsplit : ∑ i : S, gS i * ω i.1 k =
        gS i₀S * ω i₀ k + ∑ j : S', gS ⟨j.1, Finset.mem_of_mem_erase j.2⟩ * ω j.1 k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀S)]
      congr 1
      refine Finset.sum_bij (fun (i : S) (hi : i ∈ Finset.univ.erase i₀S) =>
        (⟨i.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩⟩ : S'))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congr_arg (Subtype.val : S' → Fin n) h))
        (fun j _ => ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
          rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit] at hk
    have hdiv := congr_arg (· / gS i₀S) hk
    rw [zero_div, add_div, mul_div_cancel_left₀ _ hi₀_ne, div_eq_mul_inv, Finset.sum_mul] at hdiv
    rw [← hdiv]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp only [fS, div_eq_mul_inv]; ring
  -- Symmetry: `d_coord l (ω i k) = d_coord k (ω i l)`.
  have hω_symm : ∀ (i : Fin n) (l k : Fin t), d_coord l (ω i k) = d_coord k (ω i l) := by
    intro i l k
    simp only [ω, FieldDeriv.map_sub, (d_coord l).map_div _ (hyF_ne i),
      (d_coord k).map_div _ (hyF_ne i), hcomm l k]
    ring
  have hfS_const : ∀ j : S', (fS j).1 ∈ C := by
    have hdot0 : ∀ k : Fin t, ∑ j : S', D (fS j).1 * (ω j.1 k).1 = 0 := by
      intro k
      have hkl : ∀ l : Fin t,
          ∑ j : S', (d_coord l (fS j) * ω j.1 k - d_coord k (fS j) * ω j.1 l) = 0 := by
        intro l
        have h1 := congr_arg (d_coord l) (hrel k)
        have h2 := congr_arg (d_coord k) (hrel l)
        rw [FieldDeriv.map_zero, FieldDeriv.map_add, FieldDeriv.map_sum] at h1 h2
        have hsub : (d_coord l (ω i₀ k) + ∑ j : S', d_coord l (fS j * ω j.1 k)) -
            (d_coord k (ω i₀ l) + ∑ j : S', d_coord k (fS j * ω j.1 l)) = 0 := by
          rw [h1, h2, sub_self]
        rw [hω_symm i₀ l k] at hsub
        have hsub' : ∑ j : S', (d_coord l (fS j * ω j.1 k) - d_coord k (fS j * ω j.1 l)) = 0 := by
          rw [Finset.sum_sub_distrib]; linear_combination hsub
        rw [← hsub']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [FieldDeriv.map_mul, FieldDeriv.map_mul, hω_symm j.1 l k]; ring
      have hsum_l : ∑ l : Fin t,
          (∑ j : S', ((d_coord l (fS j)).1 * (ω j.1 k).1 - (d_coord k (fS j)).1 * (ω j.1 l).1)) *
            D (z l) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have h0 := congr_arg F.subtype (hkl l)
        rw [map_sum, map_zero] at h0
        have h0' : ∑ j : S', ((d_coord l (fS j)).1 * (ω j.1 k).1 -
            (d_coord k (fS j)).1 * (ω j.1 l).1) = 0 := h0
        rw [h0', zero_mul]
      simp_rw [Finset.sum_mul, sub_mul] at hsum_l
      rw [Finset.sum_comm] at hsum_l
      rw [← hsum_l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sub_distrib]
      have hfirst : ∑ l : Fin t, (d_coord l (fS j)).1 * (ω j.1 k).1 * D (z l) =
          D (fS j).1 * (ω j.1 k).1 := by
        rw [hchain (fS j), Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hsecond : ∑ l : Fin t, (d_coord k (fS j)).1 * (ω j.1 l).1 * D (z l) = 0 := by
        have : ∑ l : Fin t, (d_coord k (fS j)).1 * (ω j.1 l).1 * D (z l) =
            (d_coord k (fS j)).1 * ∑ l : Fin t, (ω j.1 l).1 * D (z l) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hω_dot j.1, mul_zero]
      rw [hfirst, hsecond, sub_zero]
    exact linearIndependent_baseChange (fun j : S' => ω j.1) hS'_li (fun j => D (fS j).1) hdot0
  -- Step 7: Package `c : Fin n → C` with `c i₀ = 1` and `∑ c_i (δ x_i - δ y_i / y_i) = 0` for EVERY `δ`.
  let c : Fin n → C := fun i =>
    if hi : i = i₀ then 1
    else if hi' : i ∈ S' then ⟨(fS ⟨i, hi'⟩).1, hfS_const ⟨i, hi'⟩⟩
    else 0
  have hc_i₀ : c i₀ = 1 := by simp [c]
  have hrel_any : ∀ δ : FieldDeriv (C.comap F.subtype),
      ∑ i : Fin n, (⟨(c i).1, hCF (c i).2⟩ : F) * (δ (xF i) - δ (yF i) / yF i) = 0 := by
    intro δ
    have hterm : ∀ i : Fin n,
        δ (xF i) - δ (yF i) / yF i = ∑ k : Fin t, δ ⟨z k, hz_mem_F k⟩ * ω i k := by
      intro i
      rw [hderiv_basis δ (xF i), hderiv_basis δ (yF i), div_eq_mul_inv, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp only [ω, div_eq_mul_inv]; ring
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hfac : ∑ i : Fin n, (⟨(c i).1, hCF (c i).2⟩ : F) * (δ ⟨z k, hz_mem_F k⟩ * ω i k) =
        δ ⟨z k, hz_mem_F k⟩ * ∑ i : Fin n, (⟨(c i).1, hCF (c i).2⟩ : F) * ω i k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac]
    have hsum0 : ∑ i : Fin n, (⟨(c i).1, hCF (c i).2⟩ : F) * ω i k = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₀_term : (⟨(c i₀).1, hCF (c i₀).2⟩ : F) * ω i₀ k = ω i₀ k := by
        rw [hc_i₀]; exact one_mul _
      rw [hi₀_term]
      have herase : ∑ i ∈ Finset.univ.erase i₀, (⟨(c i).1, hCF (c i).2⟩ : F) * ω i k =
          ∑ j : S', fS j * ω j.1 k := by
        have hsub : S' ⊆ Finset.univ.erase i₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
        rw [← Finset.sum_subset hsub (fun i hi hnot => by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hc0 : (⟨(c i).1, hCF (c i).2⟩ : F) = 0 := by
            apply Subtype.ext; simp [c, hne, hnot]
          rw [hc0, zero_mul])]
        rw [← Finset.sum_attach S']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
        have hcj : (⟨(c j.1).1, hCF (c j.1).2⟩ : F) = fS j := by
          apply Subtype.ext; simp [c, hne, j.2]
        rw [hcj]
      exact (by rw [herase]; exact hrel k)
    rw [hsum0, mul_zero]
  -- Pick `ℚ`-linear `lam : C →ₗ[ℚ] ℚ` with `lam 1 = 1` and clear denominators to integers `m : Fin n → ℤ`.
  let f1 : ℚ →ₗ[ℚ] C := LinearMap.toSpanSingleton ℚ C (1 : C)
  have hf1_inj : LinearMap.ker f1 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    simp only [LinearMap.mem_ker, f1, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] at hq
    have : (q : C) = 0 := by simpa [Algebra.smul_def] using hq
    exact Rat.cast_eq_zero.mp this
  obtain ⟨lam, hlam⟩ := f1.exists_leftInverse_of_injective hf1_inj
  have hlam1 : lam 1 = 1 := by
    have h := LinearMap.congr_fun hlam 1
    simpa [f1, LinearMap.toSpanSingleton_apply] using h
  let N_den : ℕ := ∏ i : Fin n, (lam (c i)).den
  have hN_pos : 0 < N_den := Finset.prod_pos fun i _ => (lam (c i)).pos
  let m (i : Fin n) : ℤ := (N_den : ℤ) / ((lam (c i)).den : ℤ) * (lam (c i)).num
  have hm_eq : ∀ i : Fin n, (m i : ℚ) = (N_den : ℚ) * lam (c i) := by
    intro i
    have hdvd : (lam (c i)).den ∣ N_den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((lam (c i)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lam (c i)).pos.ne'
    have hdiv_cast : (((N_den : ℤ) / ((lam (c i)).den : ℤ) : ℤ) : ℚ) =
        (N_den : ℚ) / ((lam (c i)).den : ℚ) := by
      obtain ⟨k, hk⟩ := hdvd
      have hkZ : (N_den : ℤ) = ((lam (c i)).den : ℤ) * (k : ℤ) := by exact_mod_cast hk
      have hkQ : (N_den : ℚ) = ((lam (c i)).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      have hdenZ : ((lam (c i)).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (lam (c i)).pos.ne'
      rw [hkZ, Int.mul_ediv_cancel_left _ hdenZ, hkQ, mul_div_cancel_left₀ _ hden_ne]
      push_cast; rfl
    simp only [m, Int.cast_mul, hdiv_cast]
    conv_rhs => rw [← Rat.num_div_den (lam (c i))]
    ring
  have hm_i₀ : m i₀ ≠ 0 := by
    intro h0
    have hq := hm_eq i₀
    rw [h0, Int.cast_zero, hc_i₀, hlam1, mul_one] at hq
    exact (Nat.cast_ne_zero.mpr hN_pos.ne') hq.symm
  -- Step 8: Define `w = ∏ i, y_i^{m_i}` in `F`, rule out `IsAlgebraic C w.1`.
  let wF : F := ∏ i : Fin n, (yF i) ^ (m i)
  have hw_ne : wF ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hyF_ne i)
  have hw_tr : ¬ IsAlgebraic C wF.1 := by
    intro halg
    let DC : FieldDeriv C :=
      { toFun := D.toFun
        map_add' := D.map_add'
        map_mul' := D.map_mul'
        map_const' := fun _ hc => hc }
    have hDw0 : D wF.1 = 0 := FieldDeriv.map_eq_zero_of_isAlgebraic DC halg
    have hlog : D wF.1 / wF.1 = ∑ i : Fin n, (m i : K) * D (x i) := by
      have hw_val : wF.1 = ∏ i : Fin n, (y i) ^ (m i) := by
        change F.subtype (∏ i : Fin n, (yF i) ^ (m i)) = _
        rw [map_prod]; refine Finset.prod_congr rfl fun i _ => map_zpow₀ F.subtype (yF i) (m i)
      rw [hw_val, D.map_prod_logDeriv Finset.univ (fun i => (y i) ^ (m i))
        (fun i _ => zpow_ne_zero _ (hy i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.map_zpow_logDeriv (hy i) (m i), hdiff i, mul_div_cancel_left₀ _ (hy i)]
    rw [hDw0, zero_div] at hlog
    have hq_sum : ∑ i : Fin n, (m i : ℚ) • D (x i) = 0 := by
      rw [hlog]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]; simp
    have hm0 := Fintype.linearIndependent_iff.mp hlin (fun i => (m i : ℚ)) hq_sum i₀
    exact hm_i₀ (Int.cast_eq_zero.mp hm0)
  -- Step 9: Extend `{w}` to a transcendence basis `{w} ∪ s'` of `F / C`, apply `trace_and_norm_deriv` + `ratFunc_logDeriv_residue`!
  let validS' : Finset (Finset (Fin n ⊕ Fin n)) :=
    Finset.univ.filter fun s =>
      AlgebraicIndependent C (Option.elim' wF.1 (fun p : s => xy p.1))
  have hvalidS'_ne : validS'.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hPne
    apply hw_tr
    -- Convert `P : MvPolynomial (Option ∅) C` to `Q : C[X]`.
    let Q : C[X] := ∑ m ∈ P.support, Polynomial.monomial (m none) (P.coeff m)
    refine ⟨Q, ?_, ?_⟩
    · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hPne
      intro hQ0
      have hc := congr_arg (Polynomial.lcoeff C (m₀ none)) hQ0
      simp only [Q, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single m₀] at hc
      · simp at hc; exact MvPolynomial.mem_support_iff.mp hm₀ hc
      · intro m _ hne
        have hmne : m none ≠ m₀ none := by
          intro heq
          apply hne
          refine Finsupp.ext fun x => ?_
          cases x with
          | none => exact heq
          | some p => exact absurd p.2 (Finset.notMem_empty p.1)
        exact Finsupp.single_eq_of_ne hmne.symm
      · intro h; exact absurd hm₀ h
    · simp only [Q, map_sum, Polynomial.aeval_monomial]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
      rw [← hP]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      change wF.1 ^ m none = ∏ x ∈ m.support, Option.elim' wF.1 (fun p : (∅ : Finset (Fin n ⊕ Fin n)) => xy p.1) x ^ m x
      by_cases h0 : m none = 0
      · have hsupp : m.support = ∅ := by
          ext x; cases x with
          | none => simp [h0]
          | some p => exact absurd p.2 (Finset.notMem_empty p.1)
        rw [hsupp, Finset.prod_empty, h0, pow_zero]
      · have hsupp : m.support = {none} := by
          ext x; cases x with
          | none => simp [h0]
          | some p => exact absurd p.2 (Finset.notMem_empty p.1)
        rw [hsupp, Finset.prod_singleton]; rfl
  obtain ⟨s', hs'_mem, hs'_max⟩ := validS'.exists_max_image Finset.card hvalidS'_ne
  have hs'_ind : AlgebraicIndependent C (Option.elim' wF.1 (fun p : s' => xy p.1)) :=
    (Finset.mem_filter.mp hs'_mem).2
  let K₁ : Subfield K := Subfield.closure ((C : Set K) ∪ Set.range (fun p : s' => xy p.1))
  let E : Subfield K := Subfield.closure ((K₁ : Set K) ∪ {wF.1})
  haveI : CharZero K₁ := subfield_charZero K₁
  haveI : CharZero E := subfield_charZero E
  have hCK₁ : C ≤ K₁ := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hK₁E : K₁ ≤ E := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hCE' : C ≤ E := le_trans hCK₁ hK₁E
  have hEF' : E ≤ F := by
    rw [Subfield.closure_le]
    rintro a (haK₁ | ha)
    · exact (Subfield.closure_le.mpr (by
        rintro b (hbC | ⟨p, rfl⟩)
        · exact hCF hbC
        · exact Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem xy (Finset.mem_univ _)))))) haK₁
    · rw [Set.mem_singleton_iff] at ha; rw [ha]; exact wF.2
  have hw_tr_K₁ : ¬ IsAlgebraic K₁ wF.1 := by
    have h := not_isAlgebraic_of_algebraicIndependent C (Option.elim' wF.1 (fun p : s' => xy p.1)) hs'_ind none
    have hset : Option.elim' wF.1 (fun p : s' => xy p.1) '' {j | j ≠ none} =
        Set.range (fun p : s' => xy p.1) := by
      ext a
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        cases j with
        | none => exact absurd rfl hj
        | some p => exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨some p, Option.some_ne_none p, rfl⟩
    rw [hset] at h
    exact h
  obtain ⟨eRF, dE_w, heX, hdE_w_comm, _⟩ := ratFuncEquivOfTranscendental K₁ wF.1 hw_tr_K₁
  let dE_wC : FieldDeriv (C.comap E.subtype) :=
    { toFun := dE_w.toFun, map_add' := dE_w.map_add', map_mul' := dE_w.map_mul',
      map_const' := fun a ha => dE_w.map_const (hCK₁ ha) }
  have hgens_alg_E : ∀ α ∈ gensF, IsAlgebraic E α := by
    intro α hα
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hα
    by_cases hq : q ∈ s'
    · exact isAlgebraic_algebraMap (⟨xy q, hK₁E (Subfield.subset_closure (Or.inr ⟨⟨q, hq⟩, rfl⟩))⟩ : E)
    · have hE_eq_range : E = Subfield.closure ((C : Set K) ∪
          Set.range (Option.elim' wF.1 (fun p : s' => xy p.1))) := by
        apply le_antisymm
        · rw [Subfield.closure_le]
          rintro a (haK₁ | ha)
          · exact (Subfield.closure_le.mpr (by
              rintro b (hbC | ⟨p, rfl⟩)
              · exact Subfield.subset_closure (Or.inl hbC)
              · exact Subfield.subset_closure (Or.inr ⟨some p, rfl⟩))) haK₁
          · rw [Set.mem_singleton_iff] at ha; rw [ha]
            exact Subfield.subset_closure (Or.inr ⟨none, rfl⟩)
        · rw [Subfield.closure_le]
          rintro a (haC | ⟨o, rfl⟩)
          · exact hCE' haC
          · cases o with
            | none => exact Subfield.subset_closure (Or.inr rfl)
            | some p => exact hK₁E (Subfield.subset_closure (Or.inr ⟨p, rfl⟩))
      rw [hE_eq_range]
      apply isAlgebraic_of_not_algebraicIndependent_option C
        (Option.elim' wF.1 (fun p : s' => xy p.1)) hs'_ind (xy q)
      intro hind_opt
      let s'' := insert q s'
      have hs''_ind : AlgebraicIndependent C (Option.elim' wF.1 (fun p : s'' => xy p.1)) := by
        let e_idx : Option s'' ≃ Option (Option s') :=
          { toFun := fun o => match o with
              | none => some none
              | some ⟨p, hp⟩ => if h : p = q then none
                  else some (some ⟨p, (Finset.mem_insert.mp hp).resolve_left h⟩)
            invFun := fun o => match o with
              | none => some ⟨q, Finset.mem_insert_self q s'⟩
              | some none => none
              | some (some p) => some ⟨p.1, Finset.mem_insert_of_mem p.2⟩
            left_inv := fun o => by
              cases o with
              | none => rfl
              | some p =>
                  rcases p with ⟨p, hp⟩
                  dsimp only; split_ifs with h
                  · subst h; rfl
                  · rfl
            right_inv := fun o => by
              cases o with
              | none => simp
              | some o' =>
                  cases o' with
                  | none => rfl
                  | some p =>
                      have hne : p.1 ≠ q := fun h => hq (h ▸ p.2)
                      simp [hne] }
        have hcomp : Option.elim' wF.1 (fun p : s'' => xy p.1) =
            Option.elim' (xy q) (Option.elim' wF.1 (fun p : s' => xy p.1)) ∘ e_idx := by
          funext o
          cases o with
          | none => rfl
          | some p =>
              rcases p with ⟨p, hp⟩
              change xy p = Option.elim' (xy q) (Option.elim' wF.1 (fun p : s' => xy p.1))
                (if h : p = q then none else some (some ⟨p, (Finset.mem_insert.mp hp).resolve_left h⟩))
              split_ifs with h
              · subst h; rfl
              · rfl
        rw [hcomp]
        exact hind_opt.comp e_idx e_idx.injective
      have hle := hs'_max s'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs''_ind⟩)
      rw [Finset.card_insert_of_notMem hq] at hle
      omega
  have hF_eq' : Subfield.closure ((E : Set K) ∪ (gensF : Set K)) = F := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro a (haE | hag)
      · exact hEF' haE
      · exact Subfield.subset_closure (Or.inr hag)
    · rw [Subfield.closure_le]
      rintro a (haC | hag)
      · exact Subfield.subset_closure (Or.inl (hCE' haC))
      · exact Subfield.subset_closure (Or.inr hag)
  obtain ⟨dF_w', hdF_w'⟩ := exists_extend_finset C gensF E hCE' hgens_alg_E dE_wC
  let dF_w : FieldDeriv (C.comap F.subtype) := congrSubfield hF_eq' dF_w'
  have hdF_w_E : ∀ e : E, (dF_w ⟨e.1, hEF' e.2⟩).1 = (dE_w e).1 := fun e =>
    (congrSubfield_apply hF_eq' dF_w' ⟨e.1, Subfield.subset_closure (Or.inl e.2)⟩).trans (hdF_w' e)
  -- `F` is finite-dimensional over `E`.
  letI : Algebra E F := (Subfield.inclusion hEF').toAlgebra
  have hE_algMap : ∀ e : E, (algebraMap E F e).1 = e.1 := fun _ => rfl
  haveI : FiniteDimensional E F := by
    let A_alg : IntermediateField E F :=
      IntermediateField.adjoin E (Set.image (fun α : gensF => (⟨α.1, Subfield.subset_closure (Or.inr α.2)⟩ : F)) Set.univ)
    have hA_top : A_alg = ⊤ := by
      rw [eq_top_iff]
      intro a _
      let R : Subfield K :=
        { carrier := { x : K | ∃ hx : x ∈ F, (⟨x, hx⟩ : F) ∈ A_alg }
          zero_mem' := ⟨F.zero_mem, A_alg.zero_mem⟩
          one_mem' := ⟨F.one_mem, A_alg.one_mem⟩
          add_mem' := fun ⟨hx, hAx⟩ ⟨hy, hAy⟩ => ⟨F.add_mem hx hy, A_alg.add_mem hAx hAy⟩
          neg_mem' := fun ⟨hx, hAx⟩ => ⟨F.neg_mem hx, A_alg.neg_mem hAx⟩
          mul_mem' := fun ⟨hx, hAx⟩ ⟨hy, hAy⟩ => ⟨F.mul_mem hx hy, A_alg.mul_mem hAx hAy⟩
          inv_mem' := fun {x} ⟨hx, hAx⟩ => ⟨F.inv_mem hx, A_alg.inv_mem hAx⟩ }
      have hle : F ≤ R := by
        rw [← hF_eq', Subfield.closure_le]
        rintro x (hxE | hxg)
        · exact ⟨hEF' hxE, A_alg.algebraMap_mem ⟨x, hxE⟩⟩
        · exact ⟨Subfield.subset_closure (Or.inr hxg),
            IntermediateField.subset_adjoin E _ ⟨⟨x, hxg⟩, Set.mem_univ _, rfl⟩⟩
      exact (hle a.2).2
    have hfinA : FiniteDimensional E A_alg := by
      apply IntermediateField.finiteDimensional_adjoin
      rintro y ⟨⟨α, hα⟩, _, rfl⟩
      obtain ⟨P, hPne, hP0⟩ := hgens_alg_E α hα
      have halg : IsAlgebraic E (⟨α, Subfield.subset_closure (Or.inr hα)⟩ : F) := by
        refine ⟨P, hPne, ?_⟩
        apply Subtype.ext
        change F.subtype (Polynomial.aeval ⟨α, Subfield.subset_closure (Or.inr hα)⟩ P) = 0
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
        have hval : ∑ i ∈ Finset.range (P.natDegree + 1),
            F.subtype (algebraMap E F (P.coeff i) *
              ⟨α, Subfield.subset_closure (Or.inr hα)⟩ ^ i) = Polynomial.aeval α P := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow]; rfl
        rw [hval, hP0]
      exact halg.isIntegral
    exact Module.Finite.equiv ((IntermediateField.equivOfEq hA_top).trans IntermediateField.topEquiv).toLinearEquiv
  -- Apply `trace_and_norm_deriv` to `dF_w` on `F / E`!
  have hE_closed : ∀ e : E, ∃ e' : E, dF_w (algebraMap E F e) = algebraMap E F e' :=
    fun e => ⟨dE_w e, Subtype.ext (hdF_w_E e)⟩
  obtain ⟨htr_d, hnm_d⟩ := trace_and_norm_deriv dF_w hE_closed
  -- Take `Algebra.trace E F` of `hrel_any dF_w`.
  have htr_rel : ∑ i : Fin n, (⟨(c i).1, hCE' (c i).2⟩ : E) *
      (Algebra.trace E F (dF_w (xF i)) - Algebra.trace E F (dF_w (yF i) / yF i)) = 0 := by
    have h0 := congr_arg (Algebra.trace E F) (hrel_any dF_w)
    rw [map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc_alg : (⟨(c i).1, hCF (c i).2⟩ : F) = algebraMap E F ⟨(c i).1, hCE' (c i).2⟩ := rfl
    rw [hc_alg, ← Algebra.smul_def, map_smul, smul_eq_mul, map_sub]
  -- Transport `htr_rel` into `RatFunc K₁` via `eRF.symm` and apply `ratFunc_logDeriv_residue`!
  letI : Algebra K₁ E := (Subfield.inclusion hK₁E).toAlgebra
  let cK₁ (i : Fin n) : K₁ := ⟨(c i).1, hCK₁ (c i).2⟩
  let uRF (i : Fin n) : RatFunc K₁ := eRF.symm (Algebra.trace E F (xF i))
  let vRF (i : Fin n) : RatFunc K₁ := eRF.symm (Algebra.norm E (yF i))
  have hvRF_ne : ∀ i : Fin n, vRF i ≠ 0 := fun i h => by
    have hnm0 : Algebra.norm E (yF i) = 0 := by
      have := congr_arg eRF h
      rw [eRF.apply_symm_apply, map_zero] at this
      exact this
    exact hyF_ne i (Algebra.norm_eq_zero_iff.mp hnm0)
  have hd_tr : ∀ i : Fin n,
      eRF.symm (Algebra.trace E F (dF_w (xF i))) = ratFuncDerivX (uRF i) := by
    intro i
    apply eRF.injective
    rw [eRF.apply_symm_apply]
    have h1 := htr_d (xF i)
    have h2 := hdF_w_E (Algebra.trace E F (xF i))
    have h3 : Algebra.trace E F (dF_w (xF i)) = dE_w (Algebra.trace E F (xF i)) :=
      Subtype.ext ((congr_arg Subtype.val h1).symm.trans h2)
    rw [h3, ← hdE_w_comm (uRF i), eRF.apply_symm_apply]
  have hd_nm : ∀ i : Fin n,
      eRF.symm (Algebra.trace E F (dF_w (yF i) / yF i)) = ratFuncDerivX (vRF i) / vRF i := by
    intro i
    apply eRF.injective
    have hdiv : eRF (ratFuncDerivX (vRF i) / vRF i) = eRF (ratFuncDerivX (vRF i)) / eRF (vRF i) :=
      map_div₀ eRF.toRingHom _ _
    rw [eRF.apply_symm_apply, hdiv, ← hdE_w_comm (vRF i), eRF.apply_symm_apply]
    have h1 := hnm_d (yF i) (hyF_ne i)
    have h2 := hdF_w_E (Algebra.norm E (yF i))
    apply Subtype.ext
    change (Algebra.trace E F (dF_w (yF i) / yF i)).1 = (dE_w (Algebra.norm E (yF i))).1 / (Algebra.norm E (yF i)).1
    have h1' := congr_arg F.subtype h1
    rw [map_div₀] at h1'
    exact h1'.symm.trans (congr_arg (· / (Algebra.norm E (yF i)).1) h2)
  let U_tot : RatFunc K₁ := ∑ i : Fin n, algebraMap K₁ (RatFunc K₁) (cK₁ i) * uRF i
  have hres_eq : ratFuncDerivX U_tot =
      ∑ i : Fin n, algebraMap K₁ (RatFunc K₁) (cK₁ i) * (ratFuncDerivX (vRF i) / vRF i) := by
    have h0 := congr_arg eRF.symm htr_rel
    rw [map_zero, map_sum] at h0
    have hU : ratFuncDerivX U_tot =
        ∑ i : Fin n, algebraMap K₁ (RatFunc K₁) (cK₁ i) * ratFuncDerivX (uRF i) := by
      simp only [U_tot, ratFuncDerivX.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ratFuncDerivX.map_mul, ratFuncDerivX.map_const ⟨cK₁ i, rfl⟩, mul_zero, add_zero]
    rw [hU]
    have h0' : ∑ i : Fin n, algebraMap K₁ (RatFunc K₁) (cK₁ i) *
        (ratFuncDerivX (uRF i) - ratFuncDerivX (vRF i) / vRF i) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_sub, hd_tr i, hd_nm i]
      congr 1
      have hcE : (⟨(c i).1, hCE' (c i).2⟩ : E) = algebraMap K₁ E (cK₁ i) := rfl
      rw [hcE, AlgEquiv.commutes]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h0'
    exact sub_eq_zero.mp h0'
  have hval_sum0 : ∑ i : Fin n, cK₁ i * (ratFuncValX (vRF i) : K₁) = 0 :=
    ratFunc_logDeriv_residue U_tot cK₁ vRF hvRF_ne hres_eq
  -- Descend `hval_sum0` to `C`, apply `lam`, and multiply by `N_den`.
  have hC_sum0 : ∑ i : Fin n, c i * (ratFuncValX (vRF i) : C) = 0 := by
    apply Subtype.ext
    have hval := congr_arg K₁.subtype hval_sum0
    rw [map_sum, map_zero] at hval
    change C.subtype (∑ i : Fin n, c i * (ratFuncValX (vRF i) : C)) = 0
    rw [map_sum]
    convert hval using 2 with i
    simp [cK₁]
  have hlam_sum0 : ∑ i : Fin n, (ratFuncValX (vRF i) : ℚ) * lam (c i) = 0 := by
    have h0 := congr_arg lam hC_sum0
    rw [map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsmul : c i * (ratFuncValX (vRF i) : C) = (ratFuncValX (vRF i) : ℚ) • c i := by
      rw [Algebra.smul_def, mul_comm]; simp
    rw [hsmul, map_smul, smul_eq_mul]
  have hZ_sum0 : ∑ i : Fin n, m i * ratFuncValX (vRF i) = 0 := by
    have hq0 : ∑ i : Fin n, (m i : ℚ) * (ratFuncValX (vRF i) : ℚ) = 0 := by
      have := congr_arg ((N_den : ℚ) * ·) hlam_sum0
      rw [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => by rw [hm_eq i]; ring
    exact_mod_cast hq0
  -- Compute `∑ m_i * ratFuncValX (vRF i) = ratFuncValX (X ^ [F : E]) = [F : E] > 0`!
  have hprod_v : ∏ i : Fin n, (vRF i) ^ (m i) = (RatFunc.X : RatFunc K₁) ^ (Module.finrank E F) := by
    apply eRF.injective
    rw [map_prod, map_pow]
    have heX' : eRF RatFunc.X = ⟨wF.1, Subfield.subset_closure (Or.inr rfl)⟩ := Subtype.ext heX
    rw [heX']
    have hlhs : ∏ i : Fin n, eRF (vRF i ^ m i) = Algebra.norm E wF := by
      have h1 : ∏ i : Fin n, eRF (vRF i ^ m i) = ∏ i : Fin n, (Algebra.norm E (yF i)) ^ (m i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow₀, eRF.apply_symm_apply]
      rw [h1]
      have hnm_prod : Algebra.norm E wF = ∏ i : Fin n, Algebra.norm E (yF i ^ m i) := by
        dsimp only [wF]; exact map_prod (Algebra.norm E) _ _
      rw [hnm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hnorm_zpow : ∀ (u : F) (hu : u ≠ 0) (k : ℤ),
          Algebra.norm E (u ^ k) = (Algebra.norm E u) ^ k := fun u hu k => by
        cases k with
        | ofNat d => simp [map_pow]
        | negSucc d =>
            have hp : u ^ (d + 1) ≠ 0 := pow_ne_zero _ hu
            have hnp : Algebra.norm E (u ^ (d + 1)) ≠ 0 :=
              fun h0 => hp (Algebra.norm_eq_zero_iff.mp h0)
            have hmul : Algebra.norm E (u ^ (d + 1)) * Algebra.norm E ((u ^ (d + 1))⁻¹) = 1 := by
              rw [← map_mul, mul_inv_cancel₀ hp, map_one]
            rw [zpow_negSucc, zpow_negSucc, ← map_pow]
            exact eq_inv_of_mul_eq_one_right hmul
      exact (hnorm_zpow (yF i) (hyF_ne i) (m i)).symm
    rw [hlhs]
    have hw_alg : wF = algebraMap E F ⟨wF.1, Subfield.subset_closure (Or.inr rfl)⟩ := rfl
    conv_lhs => rw [hw_alg]
    rw [Algebra.norm_algebraMap]
  have hval_prod : ratFuncValX (∏ i : Fin n, (vRF i) ^ (m i)) = (Module.finrank E F : ℤ) := by
    rw [hprod_v, ← zpow_natCast, ratFuncValX_zpow (by
      intro h0
      have := congr_arg eRF h0
      rw [map_zero] at this
      exact hw_ne (Subtype.ext (heX.symm.trans (congr_arg Subtype.val this)))),
      ratFuncValX_X, mul_one]
  rw [ratFuncValX_prod Finset.univ (fun i => (vRF i) ^ (m i))
    (fun i _ => zpow_ne_zero _ (hvRF_ne i))] at hval_prod
  have hval_eq : ∑ i : Fin n, ratFuncValX (vRF i ^ m i) = ∑ i : Fin n, m i * ratFuncValX (vRF i) :=
    Finset.sum_congr rfl fun i _ => ratFuncValX_zpow (hvRF_ne i) (m i)
  rw [hval_eq, hZ_sum0] at hval_prod
  have hfin_pos : 0 < Module.finrank E F := Module.finrank_pos
  omega

end AxMain

end FODecide.RealExp
