/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsEngineModel
public import NotWrong.Tactics.Procedures.FinFieldsEvalProof
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Algebraic Specialization Semantics for `BaseTower` and `sepDecompTower`

Provides:
1. `polyMapSubring`: maps any polynomial `p ∈ F[X]` with coefficients in `R : Subring F` along
   `φ : R →+* K`, plus monic division closure in `R[X]`.
2. `ratFuncSpecSubring`/`ratFuncSpecHom` and `adjoinRootSpecSubring`/`adjoinRootSpecHom`:
   canonical specialization subrings and ring homomorphisms at `.free` and `.alg` steps.
3. `TowerSpec`: inductive specialization `(R : Subring F, φ : R →+* K)` attached to a well-formed
   tower `hB : TowerWF M₀ B F M` and a point `a : Fin n → K` in a finite field `K`.
4. `evalInTower_spec` and `varsForSrc_spec`: evaluating tower elements along `varsForSrc` commutes
   with specialization up to `Frob_K^M`.
5. `sepDecompTower_spec`: soundness and completeness of characteristic-`p` separable decomposition
   `sepDecompTower`.
-/

@[expose] public section

namespace FODecide.FinFields

open Polynomial

/-! ## Section 1: Polynomials with Coefficients in a Subring -/

/-- Lift a polynomial `p : Polynomial F` whose coefficients lie in `R : Subring F` to `Polynomial R`. -/
noncomputable def polyLiftSubring {F : Type*} [CommRing F] {R : Subring F}
    (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) : Polynomial R :=
  ⟨Finsupp.mk p.support (fun j => ⟨p.coeff j, hp j⟩) (by
    intro j
    simp only [Polynomial.mem_support_iff, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero])⟩

lemma polyLiftSubring_coeff {F : Type*} [CommRing F] {R : Subring F}
    (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) (j : ℕ) :
    (polyLiftSubring p hp).coeff j = ⟨p.coeff j, hp j⟩ := rfl

lemma polyLiftSubring_map_subtype {F : Type*} [CommRing F] {R : Subring F}
    (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) :
    (polyLiftSubring p hp).map R.subtype = p := by
  ext j; simp [polyLiftSubring_coeff]

/-- Map a polynomial `p : Polynomial F` with coefficients in `R : Subring F` along `φ : R →+* K`. -/
noncomputable def polyMapSubring {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) : Polynomial K :=
  (polyLiftSubring p hp).map φ

lemma polyMapSubring_coeff {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) (p : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) (j : ℕ) :
    (polyMapSubring φ p hp).coeff j = φ ⟨p.coeff j, hp j⟩ := by
  simp [polyMapSubring, polyLiftSubring_coeff]

lemma polyMapSubring_proof_irrel {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) (p : Polynomial F) (hp₁ hp₂ : ∀ j, p.coeff j ∈ R) :
    polyMapSubring φ p hp₁ = polyMapSubring φ p hp₂ := by
  ext j; simp [polyMapSubring_coeff]

lemma polyMapSubring_zero {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) : polyMapSubring φ 0 (fun _ => R.zero_mem) = 0 := by
  unfold polyMapSubring
  have h0 : polyLiftSubring 0 (fun _ => R.zero_mem) = 0 := by
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    exact (polyLiftSubring_map_subtype 0 (fun _ => R.zero_mem)).trans (Polynomial.map_zero R.subtype).symm
  rw [h0, Polynomial.map_zero]

lemma polyMapSubring_one {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) :
    polyMapSubring φ 1 (fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]) = 1 := by
  ext j
  simp only [polyMapSubring_coeff, Polynomial.coeff_one]
  split_ifs
  · exact map_one φ
  · exact map_zero φ

lemma polyMapSubring_C {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) (c : F) (hc : c ∈ R) :
    polyMapSubring φ (Polynomial.C c)
      (fun j => by rw [Polynomial.coeff_C]; split_ifs; exact hc; exact R.zero_mem) =
    Polynomial.C (φ ⟨c, hc⟩) := by
  ext j
  simp only [polyMapSubring_coeff, Polynomial.coeff_C]
  split_ifs
  · rfl
  · exact map_zero φ

lemma polyMapSubring_X {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) :
    polyMapSubring φ Polynomial.X
      (fun j => by rw [Polynomial.coeff_X]; split_ifs; exact R.one_mem; exact R.zero_mem) =
    Polynomial.X := by
  ext j
  simp only [polyMapSubring_coeff, Polynomial.coeff_X]
  split_ifs
  · exact map_one φ
  · exact map_zero φ

lemma polyMapSubring_add {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) {p q : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R) :
    polyMapSubring φ (p + q) (fun j => by rw [Polynomial.coeff_add]; exact R.add_mem (hp j) (hq j)) =
    polyMapSubring φ p hp + polyMapSubring φ q hq := by
  ext j
  simp only [polyMapSubring_coeff, Polynomial.coeff_add]
  exact map_add φ ⟨p.coeff j, hp j⟩ ⟨q.coeff j, hq j⟩

lemma polyMapSubring_sub {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) {p q : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R) :
    polyMapSubring φ (p - q) (fun j => by rw [Polynomial.coeff_sub]; exact R.sub_mem (hp j) (hq j)) =
    polyMapSubring φ p hp - polyMapSubring φ q hq := by
  ext j
  simp only [polyMapSubring_coeff, Polynomial.coeff_sub]
  exact map_sub φ ⟨p.coeff j, hp j⟩ ⟨q.coeff j, hq j⟩

lemma polyMapSubring_neg {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) {p : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) :
    polyMapSubring φ (-p) (fun j => by rw [Polynomial.coeff_neg]; exact R.neg_mem (hp j)) =
    -polyMapSubring φ p hp := by
  ext j
  simp only [polyMapSubring_coeff, Polynomial.coeff_neg]
  exact map_neg φ ⟨p.coeff j, hp j⟩

lemma polyMapSubring_mul {F K : Type*} [CommRing F] [CommRing K] {R : Subring F}
    (φ : R →+* K) {p q : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R) :
    polyMapSubring φ (p * q) (fun j => by
      rw [Polynomial.coeff_mul]
      exact R.sum_mem fun x _ => R.mul_mem (hp x.1) (hq x.2)) =
    polyMapSubring φ p hp * polyMapSubring φ q hq := by
  have hlift : polyLiftSubring (p * q) (fun j => by
      rw [Polynomial.coeff_mul]
      exact R.sum_mem fun x _ => R.mul_mem (hp x.1) (hq x.2)) =
      polyLiftSubring p hp * polyLiftSubring q hq := by
    apply Polynomial.map_injective R.subtype Subtype.val_injective
    rw [Polynomial.map_mul, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
      polyLiftSubring_map_subtype]
  unfold polyMapSubring; rw [hlift, Polynomial.map_mul]

lemma polyMapSubring_monic {F K : Type*} [CommRing F] [CommRing K] [Nontrivial K] {R : Subring F}
    (φ : R →+* K) {p : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) (hmon : p.Monic) :
    (polyMapSubring φ p hp).Monic ∧ (polyMapSubring φ p hp).natDegree = p.natDegree := by
  have hpR_mon : (polyLiftSubring p hp).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : (polyLiftSubring p hp).natDegree = p.natDegree := by
      have h1 := congr_arg Polynomial.natDegree (polyLiftSubring_map_subtype p hp)
      rwa [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h1
    rw [hdeg]; ext; simpa [polyLiftSubring_coeff] using hmon.leadingCoeff
  have hdeg : (polyLiftSubring p hp).natDegree = p.natDegree := by
    have h1 := congr_arg Polynomial.natDegree (polyLiftSubring_map_subtype p hp)
    rwa [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h1
  exact ⟨hpR_mon.map φ, (hpR_mon.natDegree_map φ).trans hdeg⟩

/-- If `g ∈ R[X]` is monic and `g ∣ p` in `F[X]` with `p ∈ R[X]`, then the quotient `p / g`
also has all coefficients in `R`! -/
lemma div_by_monic_mem_subring {F : Type*} [Field F] {R : Subring F}
    {g p q : Polynomial F} (hg_mon : g.Monic) (hg_R : ∀ j, g.coeff j ∈ R)
    (hp_R : ∀ j, p.coeff j ∈ R) (hpq : p = g * q) :
    ∀ j, q.coeff j ∈ R := by
  let gR : Polynomial R := polyLiftSubring g hg_R
  let pR : Polynomial R := polyLiftSubring p hp_R
  have hgR_mon : gR.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : gR.natDegree = g.natDegree := by
      have h1 := congr_arg Polynomial.natDegree (polyLiftSubring_map_subtype g hg_R)
      rwa [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h1
    rw [hdeg]; ext; simpa [gR, polyLiftSubring_coeff] using hg_mon.leadingCoeff
  let qR := pR /ₘ gR
  let rR := pR %ₘ gR
  have hdiv := Polynomial.modByMonic_add_div pR gR
  have hmap := congr_arg (Polynomial.map R.subtype) hdiv
  rw [Polynomial.map_add, Polynomial.map_mul, polyLiftSubring_map_subtype,
    polyLiftSubring_map_subtype, hpq] at hmap
  have hr_zero : rR.map R.subtype = 0 := by
    by_contra hr_ne
    have hmul : g * (q - qR.map R.subtype) = rR.map R.subtype := by linear_combination -hmap
    have hdeg_r : (rR.map R.subtype).degree < g.degree := by
      rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
      have hdeg_g : gR.degree = g.degree := by
        have h1 := congr_arg Polynomial.degree (polyLiftSubring_map_subtype g hg_R)
        rwa [Polynomial.degree_map_eq_of_injective Subtype.val_injective] at h1
      rw [← hdeg_g]
      exact Polynomial.degree_modByMonic_lt pR hgR_mon
    have hq_ne : q - qR.map R.subtype ≠ 0 := fun h0 => hr_ne (by rw [← hmul, h0, mul_zero])
    have hdeg_mul : g.degree ≤ (rR.map R.subtype).degree := by
      rw [← hmul, Polynomial.degree_mul]
      exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hq_ne)
    exact not_lt_of_ge hdeg_mul hdeg_r
  have hq_eq : q = qR.map R.subtype := by
    rw [hr_zero, zero_add] at hmap
    exact mul_left_cancel₀ hg_mon.ne_zero hmap.symm
  intro j
  rw [hq_eq, Polynomial.coeff_map]
  exact (qR.coeff j).2

/-! ## Section 2: Frobenius Power Helper `frobPowK` -/

/-- `x ↦ x ^ (p ^ e)` when `p > 0`, and identity when `p = 0`. -/
def frobPowK {K : Type*} [CommRing K] (p e : ℕ) (x : K) : K :=
  if p = 0 then x else x ^ (p ^ e)

lemma frobPowK_zero_char {K : Type*} [CommRing K] (e : ℕ) (x : K) :
    frobPowK 0 e x = x := by simp [frobPowK]

lemma frobPowK_zero_exp {K : Type*} [CommRing K] (p : ℕ) (x : K) :
    frobPowK p 0 x = x := by
  unfold frobPowK; split_ifs <;> simp

lemma frobPowK_add {K : Type*} [CommRing K] (p e₁ e₂ : ℕ) (x : K) :
    frobPowK p e₂ (frobPowK p e₁ x) = frobPowK p (e₁ + e₂) x := by
  unfold frobPowK
  split_ifs with hp
  · rfl
  · rw [← pow_mul, ← pow_add]

lemma frobPowK_mul_ring {K : Type*} [CommRing K] (p e : ℕ) (x y : K) :
    frobPowK p e (x * y) = frobPowK p e x * frobPowK p e y := by
  unfold frobPowK; split_ifs <;> simp [mul_pow]

lemma frobPowK_add_ring {K : Type*} [CommRing K] {p : ℕ} (hp : p = 0 ∨ (p.Prime ∧ CharP K p))
    (e : ℕ) (x y : K) :
    frobPowK p e (x + y) = frobPowK p e x + frobPowK p e y := by
  rcases hp with rfl | ⟨hp_pr, hchar⟩
  · simp [frobPowK]
  · haveI : Fact p.Prime := ⟨hp_pr⟩
    haveI : CharP K p := hchar
    simp only [frobPowK, hp_pr.ne_zero, ↓reduceIte, add_pow_char_pow]

lemma frobPowK_injective {K : Type*} [Field K] {p : ℕ} (hp : p = 0 ∨ (p.Prime ∧ CharP K p)) (e : ℕ) :
    Function.Injective (frobPowK (K := K) p e) := by
  rcases hp with rfl | ⟨hp_pr, hchar⟩
  · intro x y h; simpa [frobPowK] using h
  · haveI : Fact p.Prime := ⟨hp_pr⟩
    haveI : CharP K p := hchar
    intro x y h
    simp only [frobPowK, hp_pr.ne_zero, ↓reduceIte] at h
    have h0 : (x - y) ^ (p ^ e) = 0 := by rw [sub_pow_char_pow, h, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

lemma frobPowK_surjective {K : Type*} [Field K] [Fintype K] {p : ℕ}
    (hp : p = 0 ∨ (p.Prime ∧ CharP K p)) (e : ℕ) :
    Function.Surjective (frobPowK (K := K) p e) :=
  Finite.injective_iff_surjective.mp (frobPowK_injective hp e)

/-- As a `RingHom K →+* K` when `p = 0` or `p` is prime and `CharP K p`. -/
def frobPowHom {K : Type*} [Field K] {p : ℕ} (hp : p = 0 ∨ (p.Prime ∧ CharP K p)) (e : ℕ) :
    K →+* K where
  toFun := frobPowK p e
  map_one' := by unfold frobPowK; split_ifs <;> simp
  map_mul' := frobPowK_mul_ring p e
  map_zero' := by
    unfold frobPowK; split_ifs with h0
    · rfl
    · rcases hp with rfl | ⟨hp_pr, _⟩
      · exact absurd rfl h0
      · exact zero_pow (pow_ne_zero e hp_pr.ne_zero)
  map_add' := frobPowK_add_ring hp e

lemma frobPowHom_apply {K : Type*} [Field K] {p : ℕ} (hp : p = 0 ∨ (p.Prime ∧ CharP K p))
    (e : ℕ) (x : K) : frobPowHom hp e x = frobPowK p e x := rfl

lemma TowerEngineModel.charP_K {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP K eng.charP) := by
  rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp, _, hchar⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hp, ringChar.of_eq (hchar K bound hK)⟩

/-! ## Section 3: Canonical Specialization Subrings & Homomorphisms -/

section RatFuncSpec

variable {F K : Type*} [Field F] [Field K]

/-- Subring of `RatFunc F` consisting of rational functions `p / q` with `p, q ∈ R[X]`
and `q^φ(x₀) ≠ 0`. -/
noncomputable def ratFuncSpecSubring {R : Subring F} (φ : R →+* K) (x₀ : K) :
    Subring (RatFunc F) where
  carrier := { z | ∃ (p q : Polynomial F) (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R),
    (polyMapSubring φ q hq).eval x₀ ≠ 0 ∧ z = polyToRF F p / polyToRF F q }
  mul_mem' := by
    rintro a b ⟨p₁, q₁, hp₁, hq₁, hne₁, rfl⟩ ⟨p₂, q₂, hp₂, hq₂, hne₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂,
      fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hp₁ x.1) (hp₂ x.2),
      fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hq₁ x.1) (hq₂ x.2),
      ?_, by simp [div_mul_div_comm]⟩
    rw [polyMapSubring_mul φ hq₁ hq₂, Polynomial.eval_mul]
    exact mul_ne_zero hne₁ hne₂
  one_mem' := by
    refine ⟨1, 1,
      fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem],
      fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem],
      ?_, by simp⟩
    rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero
  add_mem' := by
    rintro a b ⟨p₁, q₁, hp₁, hq₁, hne₁, rfl⟩ ⟨p₂, q₂, hp₂, hq₂, hne₂, rfl⟩
    have hq₁_nz : q₁ ≠ 0 := by
      intro h0; subst h0; rw [polyMapSubring_zero, Polynomial.eval_zero] at hne₁; exact hne₁ rfl
    have hq₂_nz : q₂ ≠ 0 := by
      intro h0; subst h0; rw [polyMapSubring_zero, Polynomial.eval_zero] at hne₂; exact hne₂ rfl
    have hq₁_rf : polyToRF F q₁ ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hq₁_nz
    have hq₂_rf : polyToRF F q₂ ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hq₂_nz
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂,
      fun j => by
        rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
        exact R.add_mem (R.sum_mem fun x _ => R.mul_mem (hp₁ x.1) (hq₂ x.2))
          (R.sum_mem fun x _ => R.mul_mem (hp₂ x.1) (hq₁ x.2)),
      fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hq₁ x.1) (hq₂ x.2),
      ?_, by simp only [map_add, map_mul]; field_simp [hq₁_rf, hq₂_rf]⟩
    rw [polyMapSubring_mul φ hq₁ hq₂, Polynomial.eval_mul]
    exact mul_ne_zero hne₁ hne₂
  zero_mem' := by
    refine ⟨0, 1, fun _ => R.zero_mem,
      fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem],
      ?_, by simp⟩
    rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero
  neg_mem' := by
    rintro a ⟨p, q, hp, hq, hne, rfl⟩
    exact ⟨-p, q, fun j => by rw [Polynomial.coeff_neg]; exact R.neg_mem (hp j), hq, hne, by simp [neg_div]⟩

private lemma ratFuncSpec_wellDef {R : Subring F} (φ : R →+* K) (x₀ : K)
    {p₁ q₁ p₂ q₂ : Polynomial F}
    (hp₁ : ∀ j, p₁.coeff j ∈ R) (hq₁ : ∀ j, q₁.coeff j ∈ R) (hne₁ : (polyMapSubring φ q₁ hq₁).eval x₀ ≠ 0)
    (hp₂ : ∀ j, p₂.coeff j ∈ R) (hq₂ : ∀ j, q₂.coeff j ∈ R) (hne₂ : (polyMapSubring φ q₂ hq₂).eval x₀ ≠ 0)
    (heq : polyToRF F p₁ / polyToRF F q₁ = polyToRF F p₂ / polyToRF F q₂) :
    (polyMapSubring φ p₁ hp₁).eval x₀ / (polyMapSubring φ q₁ hq₁).eval x₀ =
    (polyMapSubring φ p₂ hp₂).eval x₀ / (polyMapSubring φ q₂ hq₂).eval x₀ := by
  have hq₁_nz : q₁ ≠ 0 := fun h0 => by subst h0; simp [polyMapSubring_zero] at hne₁
  have hq₂_nz : q₂ ≠ 0 := fun h0 => by subst h0; simp [polyMapSubring_zero] at hne₂
  have hcross_rf : polyToRF F (p₁ * q₂) = polyToRF F (p₂ * q₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (mt (polyToRF_eq_zero_iff _).mp hq₁_nz)
      (mt (polyToRF_eq_zero_iff _).mp hq₂_nz)).mp heq
  have hcross : p₁ * q₂ = p₂ * q₁ := polyToRF_injective hcross_rf
  have h1 : (polyMapSubring φ p₁ hp₁).eval x₀ * (polyMapSubring φ q₂ hq₂).eval x₀ =
      (polyMapSubring φ p₂ hp₂).eval x₀ * (polyMapSubring φ q₁ hq₁).eval x₀ := by
    rw [← Polynomial.eval_mul, ← Polynomial.eval_mul,
      ← polyMapSubring_mul φ hp₁ hq₂, ← polyMapSubring_mul φ hp₂ hq₁]
    congr 1
    ext j
    simp only [polyMapSubring_coeff, hcross]
  exact (div_eq_div_iff hne₁ hne₂).mpr h1

/-- Evaluation ring homomorphism `ratFuncSpecSubring φ x₀ →+* K`. -/
noncomputable def ratFuncSpecHom {R : Subring F} (φ : R →+* K) (x₀ : K) :
    ratFuncSpecSubring φ x₀ →+* K where
  toFun z :=
    let p := z.2.choose
    let q := z.2.choose_spec.choose
    let hp := z.2.choose_spec.choose_spec.choose
    let hq := z.2.choose_spec.choose_spec.choose_spec.choose
    (polyMapSubring φ p hp).eval x₀ / (polyMapSubring φ q hq).eval x₀
  map_one' := by
    have hspec := (ratFuncSpecSubring φ x₀).one_mem.choose_spec.choose_spec.choose_spec.choose_spec
    have h := ratFuncSpec_wellDef φ x₀
      (ratFuncSpecSubring φ x₀).one_mem.choose_spec.choose_spec.choose
      (ratFuncSpecSubring φ x₀).one_mem.choose_spec.choose_spec.choose_spec.choose
      hspec.1
      (fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem])
      (fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem])
      (by rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero)
      (hspec.2.symm.trans (by simp))
    simpa [polyMapSubring_one] using h
  map_zero' := by
    have hspec := (ratFuncSpecSubring φ x₀).zero_mem.choose_spec.choose_spec.choose_spec.choose_spec
    have h := ratFuncSpec_wellDef φ x₀
      (p₂ := 0) (q₂ := 1)
      (ratFuncSpecSubring φ x₀).zero_mem.choose_spec.choose_spec.choose
      (ratFuncSpecSubring φ x₀).zero_mem.choose_spec.choose_spec.choose_spec.choose
      hspec.1
      (fun _ => R.zero_mem)
      (fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem])
      (by rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero)
      (hspec.2.symm.trans (by simp))
    rw [h, polyMapSubring_zero, polyMapSubring_one, Polynomial.eval_zero, Polynomial.eval_one, zero_div]
  map_mul' := by
    intro a b
    have ha := a.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hb := b.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hab := (a * b).2.choose_spec.choose_spec.choose_spec.choose_spec
    have hpa := a.2.choose_spec.choose_spec.choose
    have hqa := a.2.choose_spec.choose_spec.choose_spec.choose
    have hpb := b.2.choose_spec.choose_spec.choose
    have hqb := b.2.choose_spec.choose_spec.choose_spec.choose
    have h := ratFuncSpec_wellDef φ x₀
      (p₂ := a.2.choose * b.2.choose)
      (q₂ := a.2.choose_spec.choose * b.2.choose_spec.choose)
      (a * b).2.choose_spec.choose_spec.choose
      (a * b).2.choose_spec.choose_spec.choose_spec.choose
      hab.1
      (fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hpa x.1) (hpb x.2))
      (fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hqa x.1) (hqb x.2))
      (by rw [polyMapSubring_mul φ hqa hqb, Polynomial.eval_mul]; exact mul_ne_zero ha.1 hb.1)
      (by
        calc polyToRF F (a * b).2.choose / polyToRF F (a * b).2.choose_spec.choose
            = ((a * b : ratFuncSpecSubring φ x₀) : RatFunc F) := hab.2.symm
          _ = a.1 * b.1 := rfl
          _ = (polyToRF F a.2.choose / polyToRF F a.2.choose_spec.choose) *
              (polyToRF F b.2.choose / polyToRF F b.2.choose_spec.choose) := by
                exact congrArg₂ (· * ·) ha.2 hb.2
          _ = polyToRF F (a.2.choose * b.2.choose) /
              polyToRF F (a.2.choose_spec.choose * b.2.choose_spec.choose) := by
                rw [div_mul_div_comm, map_mul, map_mul])
    rw [h, polyMapSubring_mul φ hpa hpb, polyMapSubring_mul φ hqa hqb,
      Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]
  map_add' := by
    intro a b
    have ha := a.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hb := b.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hab := (a + b).2.choose_spec.choose_spec.choose_spec.choose_spec
    have hpa := a.2.choose_spec.choose_spec.choose
    have hqa := a.2.choose_spec.choose_spec.choose_spec.choose
    have hpb := b.2.choose_spec.choose_spec.choose
    have hqb := b.2.choose_spec.choose_spec.choose_spec.choose
    have hqa_nz : a.2.choose_spec.choose ≠ 0 := fun h0 => by
      have h0' : polyMapSubring φ a.2.choose_spec.choose hqa = 0 := by
        ext j
        rw [polyMapSubring_coeff, Polynomial.coeff_zero]
        have hcj : a.2.choose_spec.choose.coeff j = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [show (⟨a.2.choose_spec.choose.coeff j, hqa j⟩ : R) = 0 from Subtype.ext hcj, map_zero]
      have := ha.1; rw [h0', Polynomial.eval_zero] at this; exact this rfl
    have hqb_nz : b.2.choose_spec.choose ≠ 0 := fun h0 => by
      have h0' : polyMapSubring φ b.2.choose_spec.choose hqb = 0 := by
        ext j
        rw [polyMapSubring_coeff, Polynomial.coeff_zero]
        have hcj : b.2.choose_spec.choose.coeff j = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [show (⟨b.2.choose_spec.choose.coeff j, hqb j⟩ : R) = 0 from Subtype.ext hcj, map_zero]
      have := hb.1; rw [h0', Polynomial.eval_zero] at this; exact this rfl
    have hqa_rf : polyToRF F a.2.choose_spec.choose ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hqa_nz
    have hqb_rf : polyToRF F b.2.choose_spec.choose ≠ 0 := mt (polyToRF_eq_zero_iff _).mp hqb_nz
    have h := ratFuncSpec_wellDef φ x₀
      (p₂ := a.2.choose * b.2.choose_spec.choose + b.2.choose * a.2.choose_spec.choose)
      (q₂ := a.2.choose_spec.choose * b.2.choose_spec.choose)
      (a + b).2.choose_spec.choose_spec.choose
      (a + b).2.choose_spec.choose_spec.choose_spec.choose
      hab.1
      (fun j => by
        rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
        exact R.add_mem (R.sum_mem fun x _ => R.mul_mem (hpa x.1) (hqb x.2))
          (R.sum_mem fun x _ => R.mul_mem (hpb x.1) (hqa x.2)))
      (fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hqa x.1) (hqb x.2))
      (by rw [polyMapSubring_mul φ hqa hqb, Polynomial.eval_mul]; exact mul_ne_zero ha.1 hb.1)
      (by
        calc polyToRF F (a + b).2.choose / polyToRF F (a + b).2.choose_spec.choose
            = ((a + b : ratFuncSpecSubring φ x₀) : RatFunc F) := hab.2.symm
          _ = a.1 + b.1 := rfl
          _ = (polyToRF F a.2.choose / polyToRF F a.2.choose_spec.choose) +
              (polyToRF F b.2.choose / polyToRF F b.2.choose_spec.choose) := by
                exact congrArg₂ (· + ·) ha.2 hb.2
          _ = polyToRF F (a.2.choose * b.2.choose_spec.choose + b.2.choose * a.2.choose_spec.choose) /
              polyToRF F (a.2.choose_spec.choose * b.2.choose_spec.choose) := by
                rw [map_add, map_mul, map_mul, map_mul]
                field_simp [hqa_rf, hqb_rf])
    rw [h, polyMapSubring_add φ
        (fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hpa x.1) (hqb x.2))
        (fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hpb x.1) (hqa x.2)),
      polyMapSubring_mul φ hpa hqb, polyMapSubring_mul φ hpb hqa, polyMapSubring_mul φ hqa hqb,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul]
    have hne1 := ha.1; have hne2 := hb.1
    field_simp [hne1, hne2]

lemma ratFuncSpecHom_div {R : Subring F} (φ : R →+* K) (x₀ : K)
    {p q : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) (hq : ∀ j, q.coeff j ∈ R)
    (hne : (polyMapSubring φ q hq).eval x₀ ≠ 0) :
    ∃ hmem : polyToRF F p / polyToRF F q ∈ ratFuncSpecSubring φ x₀,
      ratFuncSpecHom φ x₀ ⟨polyToRF F p / polyToRF F q, hmem⟩ =
        (polyMapSubring φ p hp).eval x₀ / (polyMapSubring φ q hq).eval x₀ := by
  have hmem : polyToRF F p / polyToRF F q ∈ ratFuncSpecSubring φ x₀ := ⟨p, q, hp, hq, hne, rfl⟩
  refine ⟨hmem, ?_⟩
  have hspec := hmem.choose_spec.choose_spec.choose_spec.choose_spec
  exact ratFuncSpec_wellDef φ x₀
    hmem.choose_spec.choose_spec.choose
    hmem.choose_spec.choose_spec.choose_spec.choose
    hspec.1 hp hq hne hspec.2.symm

lemma ratFuncSpecHom_poly {R : Subring F} (φ : R →+* K) (x₀ : K)
    {p : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) :
    ∃ hmem : polyToRF F p ∈ ratFuncSpecSubring φ x₀,
      ratFuncSpecHom φ x₀ ⟨polyToRF F p, hmem⟩ = (polyMapSubring φ p hp).eval x₀ := by
  have h1 := ratFuncSpecHom_div φ x₀ hp
    (fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem])
    (by rw [polyMapSubring_one, Polynomial.eval_one]; exact one_ne_zero)
  obtain ⟨hmem, heq⟩ := h1
  simp only [map_one, div_one, polyMapSubring_one, Polynomial.eval_one] at hmem heq
  exact ⟨hmem, heq⟩

lemma ratFuncSpecHom_X {R : Subring F} (φ : R →+* K) (x₀ : K) :
    ∃ hmem : polyToRF F Polynomial.X ∈ ratFuncSpecSubring φ x₀,
      ratFuncSpecHom φ x₀ ⟨polyToRF F Polynomial.X, hmem⟩ = x₀ := by
  obtain ⟨hmem, heq⟩ := ratFuncSpecHom_poly φ x₀
    (p := Polynomial.X)
    (fun j => by rw [Polynomial.coeff_X]; split_ifs; exact R.one_mem; exact R.zero_mem)
  rw [polyMapSubring_X, Polynomial.eval_X] at heq
  exact ⟨hmem, heq⟩

lemma ratFuncSpecHom_C {R : Subring F} (φ : R →+* K) (x₀ : K) {c : F} (hc : c ∈ R) :
    ∃ hmem : polyToRF F (Polynomial.C c) ∈ ratFuncSpecSubring φ x₀,
      ratFuncSpecHom φ x₀ ⟨polyToRF F (Polynomial.C c), hmem⟩ = φ ⟨c, hc⟩ := by
  obtain ⟨hmem, heq⟩ := ratFuncSpecHom_poly φ x₀
    (p := Polynomial.C c)
    (fun j => by rw [Polynomial.coeff_C]; split_ifs; exact hc; exact R.zero_mem)
  rw [polyMapSubring_C φ c hc, Polynomial.eval_C] at heq
  exact ⟨hmem, heq⟩

end RatFuncSpec

section AdjoinRootSpec

variable {F K : Type*} [Field F] [Field K]

/-- Subring of `AdjoinRoot g` generated by `R` and `AdjoinRoot.root g`. -/
noncomputable def adjoinRootSpecSubring (R : Subring F) (g : Polynomial F) :
    Subring (AdjoinRoot g) where
  carrier := { z | ∃ (p : Polynomial F), (∀ j, p.coeff j ∈ R) ∧ z = AdjoinRoot.mk g p }
  mul_mem' := by
    rintro a b ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
    exact ⟨p₁ * p₂,
      fun j => by rw [Polynomial.coeff_mul]; exact R.sum_mem fun x _ => R.mul_mem (hp₁ x.1) (hp₂ x.2),
      (map_mul _ _ _).symm⟩
  one_mem' := ⟨1, fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem],
    (map_one _).symm⟩
  add_mem' := by
    rintro a b ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
    exact ⟨p₁ + p₂, fun j => by rw [Polynomial.coeff_add]; exact R.add_mem (hp₁ j) (hp₂ j),
      (map_add _ _ _).symm⟩
  zero_mem' := ⟨0, fun _ => R.zero_mem, (map_zero _).symm⟩
  neg_mem' := by
    rintro a ⟨p, hp, rfl⟩
    exact ⟨-p, fun j => by rw [Polynomial.coeff_neg]; exact R.neg_mem (hp j), (map_neg _ _).symm⟩

private lemma adjoinRootSpec_wellDef {R : Subring F} (φ : R →+* K) {g : Polynomial F}
    (hg_mon : g.Monic) (hg_R : ∀ j, g.coeff j ∈ R)
    {w₀ : K} (hroot : (polyMapSubring φ g hg_R).eval w₀ = 0)
    {p₁ p₂ : Polynomial F} (hp₁ : ∀ j, p₁.coeff j ∈ R) (hp₂ : ∀ j, p₂.coeff j ∈ R)
    (heq : AdjoinRoot.mk g p₁ = AdjoinRoot.mk g p₂) :
    (polyMapSubring φ p₁ hp₁).eval w₀ = (polyMapSubring φ p₂ hp₂).eval w₀ := by
  have hsub0 : AdjoinRoot.mk g (p₁ - p₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heq
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hsub0
  have hsub_R : ∀ j, (p₁ - p₂).coeff j ∈ R := fun j => by
    rw [Polynomial.coeff_sub]; exact R.sub_mem (hp₁ j) (hp₂ j)
  have hq_R : ∀ j, q.coeff j ∈ R := div_by_monic_mem_subring hg_mon hg_R hsub_R hq
  have heval_sub : (polyMapSubring φ (p₁ - p₂) hsub_R).eval w₀ = 0 := by
    have hmul_eq : polyMapSubring φ (p₁ - p₂) hsub_R =
        polyMapSubring φ g hg_R * polyMapSubring φ q hq_R := by
      rw [← polyMapSubring_mul φ hg_R hq_R]
      ext j; simp [polyMapSubring_coeff, hq]
    rw [hmul_eq, Polynomial.eval_mul, hroot, zero_mul]
  rw [polyMapSubring_sub φ hp₁ hp₂, Polynomial.eval_sub, sub_eq_zero] at heval_sub
  exact heval_sub

/-- Evaluation ring homomorphism `adjoinRootSpecSubring R g →+* K` sending `root g ↦ w₀`. -/
noncomputable def adjoinRootSpecHom {R : Subring F} (φ : R →+* K) {g : Polynomial F}
    (hg_mon : g.Monic) (hg_R : ∀ j, g.coeff j ∈ R)
    {w₀ : K} (hroot : (polyMapSubring φ g hg_R).eval w₀ = 0) :
    adjoinRootSpecSubring R g →+* K where
  toFun z := (polyMapSubring φ z.2.choose z.2.choose_spec.1).eval w₀
  map_one' := by
    have h1 := adjoinRootSpec_wellDef φ hg_mon hg_R hroot
      (adjoinRootSpecSubring R g).one_mem.choose_spec.1
      (fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem])
      ((adjoinRootSpecSubring R g).one_mem.choose_spec.2.symm.trans (map_one _).symm)
    simpa [polyMapSubring_one] using h1
  map_zero' := by
    have h1 := adjoinRootSpec_wellDef φ hg_mon hg_R hroot
      (adjoinRootSpecSubring R g).zero_mem.choose_spec.1
      (fun _ => R.zero_mem)
      ((adjoinRootSpecSubring R g).zero_mem.choose_spec.2.symm.trans (map_zero _).symm)
    simpa [polyMapSubring_zero] using h1
  map_mul' := by
    intro a b
    have h1 := adjoinRootSpec_wellDef φ hg_mon hg_R hroot
      (a * b).2.choose_spec.1
      (fun j => by
        rw [Polynomial.coeff_mul]
        exact R.sum_mem fun x _ => R.mul_mem (a.2.choose_spec.1 x.1) (b.2.choose_spec.1 x.2))
      (by
        calc AdjoinRoot.mk g (a * b).2.choose
            = ((a * b : adjoinRootSpecSubring R g) : AdjoinRoot g) := (a * b).2.choose_spec.2.symm
          _ = a.1 * b.1 := rfl
          _ = AdjoinRoot.mk g a.2.choose * AdjoinRoot.mk g b.2.choose :=
                congrArg₂ (· * ·) a.2.choose_spec.2 b.2.choose_spec.2
          _ = AdjoinRoot.mk g (a.2.choose * b.2.choose) := (map_mul _ _ _).symm)
    rw [h1, polyMapSubring_mul φ a.2.choose_spec.1 b.2.choose_spec.1, Polynomial.eval_mul]
  map_add' := by
    intro a b
    have h1 := adjoinRootSpec_wellDef φ hg_mon hg_R hroot
      (a + b).2.choose_spec.1
      (fun j => by rw [Polynomial.coeff_add]; exact R.add_mem (a.2.choose_spec.1 j) (b.2.choose_spec.1 j))
      (by
        calc AdjoinRoot.mk g (a + b).2.choose
            = ((a + b : adjoinRootSpecSubring R g) : AdjoinRoot g) := (a + b).2.choose_spec.2.symm
          _ = a.1 + b.1 := rfl
          _ = AdjoinRoot.mk g a.2.choose + AdjoinRoot.mk g b.2.choose :=
                congrArg₂ (· + ·) a.2.choose_spec.2 b.2.choose_spec.2
          _ = AdjoinRoot.mk g (a.2.choose + b.2.choose) := (map_add _ _ _).symm)
    rw [h1, polyMapSubring_add φ a.2.choose_spec.1 b.2.choose_spec.1, Polynomial.eval_add]

lemma adjoinRootSpecHom_mk {R : Subring F} (φ : R →+* K) {g : Polynomial F}
    (hg_mon : g.Monic) (hg_R : ∀ j, g.coeff j ∈ R)
    {w₀ : K} (hroot : (polyMapSubring φ g hg_R).eval w₀ = 0)
    {p : Polynomial F} (hp : ∀ j, p.coeff j ∈ R) :
    ∃ hmem : AdjoinRoot.mk g p ∈ adjoinRootSpecSubring R g,
      adjoinRootSpecHom φ hg_mon hg_R hroot ⟨AdjoinRoot.mk g p, hmem⟩ =
        (polyMapSubring φ p hp).eval w₀ := by
  have hmem : AdjoinRoot.mk g p ∈ adjoinRootSpecSubring R g := ⟨p, hp, rfl⟩
  exact ⟨hmem, adjoinRootSpec_wellDef φ hg_mon hg_R hroot hmem.choose_spec.1 hp hmem.choose_spec.2.symm⟩

lemma adjoinRootSpecHom_of {R : Subring F} (φ : R →+* K) {g : Polynomial F}
    (hg_mon : g.Monic) (hg_R : ∀ j, g.coeff j ∈ R)
    {w₀ : K} (hroot : (polyMapSubring φ g hg_R).eval w₀ = 0)
    {c : F} (hc : c ∈ R) :
    ∃ hmem : AdjoinRoot.of g c ∈ adjoinRootSpecSubring R g,
      adjoinRootSpecHom φ hg_mon hg_R hroot ⟨AdjoinRoot.of g c, hmem⟩ = φ ⟨c, hc⟩ := by
  obtain ⟨hmem, heq⟩ := adjoinRootSpecHom_mk φ hg_mon hg_R hroot
    (p := Polynomial.C c)
    (fun j => by rw [Polynomial.coeff_C]; split_ifs; exact hc; exact R.zero_mem)
  have hmk : AdjoinRoot.mk g (Polynomial.C c) = AdjoinRoot.of g c := AdjoinRoot.mk_C c
  have hmem' : AdjoinRoot.of g c ∈ adjoinRootSpecSubring R g := hmk ▸ hmem
  refine ⟨hmem', ?_⟩
  have hsub : (⟨AdjoinRoot.of g c, hmem'⟩ : adjoinRootSpecSubring R g) =
      ⟨AdjoinRoot.mk g (Polynomial.C c), hmem⟩ := Subtype.ext hmk.symm
  rw [hsub, heq, polyMapSubring_C, Polynomial.eval_C]

lemma adjoinRootSpecHom_root {R : Subring F} (φ : R →+* K) {g : Polynomial F}
    (hg_mon : g.Monic) (hg_R : ∀ j, g.coeff j ∈ R)
    {w₀ : K} (hroot : (polyMapSubring φ g hg_R).eval w₀ = 0) :
    ∃ hmem : AdjoinRoot.root g ∈ adjoinRootSpecSubring R g,
      adjoinRootSpecHom φ hg_mon hg_R hroot ⟨AdjoinRoot.root g, hmem⟩ = w₀ := by
  obtain ⟨hmem, heq⟩ := adjoinRootSpecHom_mk φ hg_mon hg_R hroot
    (p := Polynomial.X)
    (fun j => by rw [Polynomial.coeff_X]; split_ifs; exact R.one_mem; exact R.zero_mem)
  have hmk : AdjoinRoot.mk g Polynomial.X = AdjoinRoot.root g := AdjoinRoot.mk_X
  have hmem' : AdjoinRoot.root g ∈ adjoinRootSpecSubring R g := hmk ▸ hmem
  refine ⟨hmem', ?_⟩
  have hsub : (⟨AdjoinRoot.root g, hmem'⟩ : adjoinRootSpecSubring R g) =
      ⟨AdjoinRoot.mk g Polynomial.X, hmem⟩ := Subtype.ext hmk.symm
  rw [hsub, heq, polyMapSubring_X, Polynomial.eval_X]

end AdjoinRootSpec

section SpecLoc

variable {F K : Type*} [Field F] [Field K]

/-- Localization of a subring `R ⊆ F` at the prime ideal `ker φ` of `φ : R →+* K`:
`{ a / b ∈ F | a, b ∈ R, φ(b) ≠ 0 }`. Always closed under inverses of non-vanishing elements! -/
noncomputable def specLocSubring {R : Subring F} (φ : R →+* K) : Subring F where
  carrier := { z | ∃ (a b : F) (ha : a ∈ R) (hb : b ∈ R), φ ⟨b, hb⟩ ≠ 0 ∧ z = a / b }
  mul_mem' := by
    rintro x y ⟨a₁, b₁, ha₁, hb₁, hne₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hne₂, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, R.mul_mem ha₁ ha₂, R.mul_mem hb₁ hb₂, ?_, by ring⟩
    have hmul : (⟨b₁ * b₂, R.mul_mem hb₁ hb₂⟩ : R) = ⟨b₁, hb₁⟩ * ⟨b₂, hb₂⟩ := rfl
    rw [hmul, map_mul]
    exact mul_ne_zero hne₁ hne₂
  one_mem' := ⟨1, 1, R.one_mem, R.one_mem, by rw [show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, ha₁, hb₁, hne₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hne₂, rfl⟩
    have hb₁_nz : b₁ ≠ 0 := fun h0 => hne₁ (by rw [show (⟨b₁, hb₁⟩ : R) = 0 from Subtype.ext h0, map_zero])
    have hb₂_nz : b₂ ≠ 0 := fun h0 => hne₂ (by rw [show (⟨b₂, hb₂⟩ : R) = 0 from Subtype.ext h0, map_zero])
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
      R.add_mem (R.mul_mem ha₁ hb₂) (R.mul_mem ha₂ hb₁), R.mul_mem hb₁ hb₂, ?_,
      by field_simp [hb₁_nz, hb₂_nz]⟩
    have hmul : (⟨b₁ * b₂, R.mul_mem hb₁ hb₂⟩ : R) = ⟨b₁, hb₁⟩ * ⟨b₂, hb₂⟩ := rfl
    rw [hmul, map_mul]
    exact mul_ne_zero hne₁ hne₂
  zero_mem' := ⟨0, 1, R.zero_mem, R.one_mem, by rw [show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, ha, hb, hne, rfl⟩
    exact ⟨-a, b, R.neg_mem ha, hb, hne, by ring⟩

private lemma specLoc_wellDef {R : Subring F} (φ : R →+* K)
    {a₁ b₁ a₂ b₂ : F} (ha₁ : a₁ ∈ R) (hb₁ : b₁ ∈ R) (hne₁ : φ ⟨b₁, hb₁⟩ ≠ 0)
    (ha₂ : a₂ ∈ R) (hb₂ : b₂ ∈ R) (hne₂ : φ ⟨b₂, hb₂⟩ ≠ 0)
    (heq : a₁ / b₁ = a₂ / b₂) :
    φ ⟨a₁, ha₁⟩ / φ ⟨b₁, hb₁⟩ = φ ⟨a₂, ha₂⟩ / φ ⟨b₂, hb₂⟩ := by
  have hb₁_nz : b₁ ≠ 0 := fun h0 => hne₁ (by rw [show (⟨b₁, hb₁⟩ : R) = 0 from Subtype.ext h0, map_zero])
  have hb₂_nz : b₂ ≠ 0 := fun h0 => hne₂ (by rw [show (⟨b₂, hb₂⟩ : R) = 0 from Subtype.ext h0, map_zero])
  have hcross : a₁ * b₂ = a₂ * b₁ := (div_eq_div_iff hb₁_nz hb₂_nz).mp heq
  have hsub : (⟨a₁, ha₁⟩ : R) * ⟨b₂, hb₂⟩ = ⟨a₂, ha₂⟩ * ⟨b₁, hb₁⟩ := Subtype.ext hcross
  have hφ := congr_arg φ hsub
  rw [map_mul, map_mul] at hφ
  exact (div_eq_div_iff hne₁ hne₂).mpr hφ

/-- Canonical localization homomorphism `specLocSubring φ →+* K`. -/
noncomputable def specLocHom {R : Subring F} (φ : R →+* K) : specLocSubring φ →+* K where
  toFun z :=
    let a := z.2.choose
    let b := z.2.choose_spec.choose
    let ha := z.2.choose_spec.choose_spec.choose
    let hb := z.2.choose_spec.choose_spec.choose_spec.choose
    φ ⟨a, ha⟩ / φ ⟨b, hb⟩
  map_one' := by
    have hspec := (specLocSubring φ).one_mem.choose_spec.choose_spec.choose_spec.choose_spec
    have h := specLoc_wellDef φ (a₂ := 1) (b₂ := 1)
      (specLocSubring φ).one_mem.choose_spec.choose_spec.choose
      (specLocSubring φ).one_mem.choose_spec.choose_spec.choose_spec.choose
      hspec.1 R.one_mem R.one_mem
      (by rw [show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one]; exact one_ne_zero)
      (hspec.2.symm.trans (by simp))
    rw [h, show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one, div_one]
  map_zero' := by
    have hspec := (specLocSubring φ).zero_mem.choose_spec.choose_spec.choose_spec.choose_spec
    have h := specLoc_wellDef φ (a₂ := 0) (b₂ := 1)
      (specLocSubring φ).zero_mem.choose_spec.choose_spec.choose
      (specLocSubring φ).zero_mem.choose_spec.choose_spec.choose_spec.choose
      hspec.1 R.zero_mem R.one_mem
      (by rw [show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one]; exact one_ne_zero)
      (hspec.2.symm.trans (by simp))
    rw [h, show (⟨0, R.zero_mem⟩ : R) = 0 from rfl, show (⟨1, R.one_mem⟩ : R) = 1 from rfl,
      map_zero, map_one, zero_div]
  map_mul' := by
    intro x y
    have hx := x.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hy := y.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hxy := (x * y).2.choose_spec.choose_spec.choose_spec.choose_spec
    have hax := x.2.choose_spec.choose_spec.choose
    have hbx := x.2.choose_spec.choose_spec.choose_spec.choose
    have hay := y.2.choose_spec.choose_spec.choose
    have hby := y.2.choose_spec.choose_spec.choose_spec.choose
    have h := specLoc_wellDef φ
      (a₂ := x.2.choose * y.2.choose) (b₂ := x.2.choose_spec.choose * y.2.choose_spec.choose)
      (x * y).2.choose_spec.choose_spec.choose
      (x * y).2.choose_spec.choose_spec.choose_spec.choose
      hxy.1 (R.mul_mem hax hay) (R.mul_mem hbx hby)
      (by
        have hm : (⟨x.2.choose_spec.choose * y.2.choose_spec.choose, R.mul_mem hbx hby⟩ : R) =
            ⟨x.2.choose_spec.choose, hbx⟩ * ⟨y.2.choose_spec.choose, hby⟩ := rfl
        rw [hm, map_mul]; exact mul_ne_zero hx.1 hy.1)
      (by
        calc (x * y).2.choose / (x * y).2.choose_spec.choose
            = ((x * y : specLocSubring φ) : F) := hxy.2.symm
          _ = x.1 * y.1 := rfl
          _ = (x.2.choose / x.2.choose_spec.choose) * (y.2.choose / y.2.choose_spec.choose) :=
                congrArg₂ (· * ·) hx.2 hy.2
          _ = (x.2.choose * y.2.choose) / (x.2.choose_spec.choose * y.2.choose_spec.choose) := by ring)
    rw [h]
    have hm1 : (⟨x.2.choose * y.2.choose, R.mul_mem hax hay⟩ : R) =
        ⟨x.2.choose, hax⟩ * ⟨y.2.choose, hay⟩ := rfl
    have hm2 : (⟨x.2.choose_spec.choose * y.2.choose_spec.choose, R.mul_mem hbx hby⟩ : R) =
        ⟨x.2.choose_spec.choose, hbx⟩ * ⟨y.2.choose_spec.choose, hby⟩ := rfl
    rw [hm1, hm2, map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    intro x y
    have hx := x.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hy := y.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hxy := (x + y).2.choose_spec.choose_spec.choose_spec.choose_spec
    have hax := x.2.choose_spec.choose_spec.choose
    have hbx := x.2.choose_spec.choose_spec.choose_spec.choose
    have hay := y.2.choose_spec.choose_spec.choose
    have hby := y.2.choose_spec.choose_spec.choose_spec.choose
    have hbx_nz : x.2.choose_spec.choose ≠ 0 := fun h0 =>
      hx.1 (by rw [show (⟨x.2.choose_spec.choose, hbx⟩ : R) = 0 from Subtype.ext h0, map_zero])
    have hby_nz : y.2.choose_spec.choose ≠ 0 := fun h0 =>
      hy.1 (by rw [show (⟨y.2.choose_spec.choose, hby⟩ : R) = 0 from Subtype.ext h0, map_zero])
    have h := specLoc_wellDef φ
      (a₂ := x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose)
      (b₂ := x.2.choose_spec.choose * y.2.choose_spec.choose)
      (x + y).2.choose_spec.choose_spec.choose
      (x + y).2.choose_spec.choose_spec.choose_spec.choose
      hxy.1 (R.add_mem (R.mul_mem hax hby) (R.mul_mem hay hbx)) (R.mul_mem hbx hby)
      (by
        have hm : (⟨x.2.choose_spec.choose * y.2.choose_spec.choose, R.mul_mem hbx hby⟩ : R) =
            ⟨x.2.choose_spec.choose, hbx⟩ * ⟨y.2.choose_spec.choose, hby⟩ := rfl
        rw [hm, map_mul]; exact mul_ne_zero hx.1 hy.1)
      (by
        calc (x + y).2.choose / (x + y).2.choose_spec.choose
            = ((x + y : specLocSubring φ) : F) := hxy.2.symm
          _ = x.1 + y.1 := rfl
          _ = (x.2.choose / x.2.choose_spec.choose) + (y.2.choose / y.2.choose_spec.choose) :=
                congrArg₂ (· + ·) hx.2 hy.2
          _ = (x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose) /
              (x.2.choose_spec.choose * y.2.choose_spec.choose) := by
                field_simp [hbx_nz, hby_nz])
    rw [h]
    have ha1 : (⟨x.2.choose * y.2.choose_spec.choose + y.2.choose * x.2.choose_spec.choose,
        R.add_mem (R.mul_mem hax hby) (R.mul_mem hay hbx)⟩ : R) =
        ⟨x.2.choose, hax⟩ * ⟨y.2.choose_spec.choose, hby⟩ +
        ⟨y.2.choose, hay⟩ * ⟨x.2.choose_spec.choose, hbx⟩ := rfl
    have hm2 : (⟨x.2.choose_spec.choose * y.2.choose_spec.choose, R.mul_mem hbx hby⟩ : R) =
        ⟨x.2.choose_spec.choose, hbx⟩ * ⟨y.2.choose_spec.choose, hby⟩ := rfl
    rw [ha1, hm2, map_add, map_mul, map_mul, map_mul]
    have hne1 := hx.1; have hne2 := hy.1
    field_simp [hne1, hne2]

lemma specLocHom_div {R : Subring F} (φ : R →+* K) {a b : F}
    (ha : a ∈ R) (hb : b ∈ R) (hne : φ ⟨b, hb⟩ ≠ 0) :
    ∃ hmem : a / b ∈ specLocSubring φ,
      specLocHom φ ⟨a / b, hmem⟩ = φ ⟨a, ha⟩ / φ ⟨b, hb⟩ := by
  have hmem : a / b ∈ specLocSubring φ := ⟨a, b, ha, hb, hne, rfl⟩
  refine ⟨hmem, ?_⟩
  have hspec := hmem.choose_spec.choose_spec.choose_spec.choose_spec
  exact specLoc_wellDef φ
    hmem.choose_spec.choose_spec.choose
    hmem.choose_spec.choose_spec.choose_spec.choose
    hspec.1 ha hb hne hspec.2.symm

lemma specLocHom_mem {R : Subring F} (φ : R →+* K) {a : F} (ha : a ∈ R) :
    ∃ hmem : a ∈ specLocSubring φ,
      specLocHom φ ⟨a, hmem⟩ = φ ⟨a, ha⟩ := by
  obtain ⟨hmem, heq⟩ := specLocHom_div φ ha R.one_mem
    (by rw [show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one]; exact one_ne_zero)
  have hmem' : a ∈ specLocSubring φ := (div_one a) ▸ hmem
  refine ⟨hmem', ?_⟩
  have hsub : (⟨a, hmem'⟩ : specLocSubring φ) = ⟨a / 1, hmem⟩ := Subtype.ext (div_one a).symm
  rw [hsub, heq, show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one, div_one]

lemma specLocHom_inv {R : Subring F} (φ : R →+* K) {z : F} (hz : z ∈ specLocSubring φ)
    (hne : specLocHom φ ⟨z, hz⟩ ≠ 0) :
    ∃ hinv : z⁻¹ ∈ specLocSubring φ,
      specLocHom φ ⟨z⁻¹, hinv⟩ = (specLocHom φ ⟨z, hz⟩)⁻¹ := by
  obtain ⟨a, b, ha, hb, hb_ne, rfl⟩ := hz
  obtain ⟨hmem_ab, heq_ab⟩ := specLocHom_div φ ha hb hb_ne
  rw [heq_ab] at hne
  have ha_ne : φ ⟨a, ha⟩ ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
  obtain ⟨hinv_ba, heq_ba⟩ := specLocHom_div φ hb ha ha_ne
  have hinv_eq : (a / b)⁻¹ = b / a := inv_div a b
  have hinv : (a / b)⁻¹ ∈ specLocSubring φ := hinv_eq.symm ▸ hinv_ba
  refine ⟨hinv, ?_⟩
  have hsub : (⟨(a / b)⁻¹, hinv⟩ : specLocSubring φ) = ⟨b / a, hinv_ba⟩ := Subtype.ext hinv_eq
  rw [hsub, heq_ba, heq_ab, inv_div]

lemma ratFuncSpecHom_inv {R : Subring F} (φ : R →+* K) (x₀ : K)
    {z : RatFunc F} (hz : z ∈ ratFuncSpecSubring φ x₀)
    (hne : ratFuncSpecHom φ x₀ ⟨z, hz⟩ ≠ 0) :
    ∃ hinv : z⁻¹ ∈ ratFuncSpecSubring φ x₀,
      ratFuncSpecHom φ x₀ ⟨z⁻¹, hinv⟩ = (ratFuncSpecHom φ x₀ ⟨z, hz⟩)⁻¹ := by
  obtain ⟨p, q, hp, hq, hq_ne, rfl⟩ := hz
  obtain ⟨hmem_pq, heq_pq⟩ := ratFuncSpecHom_div φ x₀ hp hq hq_ne
  rw [heq_pq] at hne
  have hp_ne : (polyMapSubring φ p hp).eval x₀ ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
  obtain ⟨hinv_qp, heq_qp⟩ := ratFuncSpecHom_div φ x₀ hq hp hp_ne
  have hinv_eq : (polyToRF F p / polyToRF F q)⁻¹ = polyToRF F q / polyToRF F p := inv_div _ _
  have hinv : (polyToRF F p / polyToRF F q)⁻¹ ∈ ratFuncSpecSubring φ x₀ := hinv_eq.symm ▸ hinv_qp
  refine ⟨hinv, ?_⟩
  have hsub : (⟨(polyToRF F p / polyToRF F q)⁻¹, hinv⟩ : ratFuncSpecSubring φ x₀) =
      ⟨polyToRF F q / polyToRF F p, hinv_qp⟩ := Subtype.ext hinv_eq
  rw [hsub, heq_qp, heq_pq, inv_div]

end SpecLoc

/-! ## Section 4: `TowerSpec` and Fundamental Properties -/

/-- Canonical inductive specialization of a well-formed tower `hB : TowerWF M₀ B F M` at a point
`a : Fin n → K` in a finite field `K` satisfying `engM.validFinField K bound`.
Every step is localized at `ker φ`, so `R` is ALWAYS closed under inverses of non-vanishing elements! -/
inductive TowerSpec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    {n : ℕ} → {s : TowerShape n} → {B : BaseTower α₀ s} → {F : Type} → [Field F] →
    {M : CompFieldModel (B.field eng.K₀) F} → TowerWF M₀ B F M →
    (Fin n → K) → (R : Subring F) → (R →+* K) → Prop
  | base (a : Fin 0 → K) :
      TowerSpec engM hK TowerWF.base a
        (specLocSubring (engM.specHom K bound hK))
        (specLocHom (engM.specHom K bound hK))
  | free {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
      {a : Fin (n + 1) → K} {R' : Subring F} {φ' : R' →+* K}
      (hsp : TowerSpec engM hK hB (a ∘ Fin.succ) R' φ') :
      TowerSpec engM hK (TowerWF.free hB) a (ratFuncSpecSubring φ' (a 0)) (ratFuncSpecHom φ' (a 0))
  | alg {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
      {g : Poly (s.Elem α₀)} {hg_v : M.PolyValid g} {hg_mon : (M.polyToF g).Monic}
      {hg_irred : Irreducible (M.polyToF g)} {hg_sep : (M.polyToF g).Separable} {fpow : ℕ}
      {a : Fin (n + 1) → K} {R' : Subring F} {φ' : R' →+* K}
      (hsp : TowerSpec engM hK hB (a ∘ Fin.succ) R' φ')
      (hg_R : ∀ j, (M.polyToF g).coeff j ∈ R')
      (hroot : (polyMapSubring φ' (M.polyToF g) hg_R).eval (frobPowK eng.charP fpow (a 0)) = 0) :
      haveI : Fact (Irreducible (M.polyToF g)) := ⟨hg_irred⟩
      TowerSpec engM hK (TowerWF.alg hB hg_v hg_mon hg_irred hg_sep fpow) a
        (specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot))
        (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot))

/-- Every `TowerSpec` subring is local: non-vanishing elements have inverses in `R`. -/
lemma TowerSpec.inv_mem {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) {z : F} (hz : z ∈ R) (hne : φ ⟨z, hz⟩ ≠ 0) :
    ∃ hinv : z⁻¹ ∈ R, φ ⟨z⁻¹, hinv⟩ = (φ ⟨z, hz⟩)⁻¹ := by
  cases hsp with
  | base _ => exact specLocHom_inv _ hz hne
  | free _ => exact ratFuncSpecHom_inv _ _ hz hne
  | @alg _ _ _ _ _ _ _ _ _ _ hg_irred _ _ _ _ _ _ _ =>
      letI : Fact (Irreducible _) := ⟨hg_irred⟩
      exact specLocHom_inv _ hz hne

lemma TowerSpec.const_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ)
    {c : α₀} (hc_v : M₀.valid c) (hc_R : M₀.toF c ∈ engM.baseSubring bound) :
    M.valid (B.const eng.K₀ c) ∧
    ∃ hmem : M.toF (B.const eng.K₀ c) ∈ R,
      φ ⟨M.toF (B.const eng.K₀ c), hmem⟩ = engM.specHom K bound hK ⟨M₀.toF c, hc_R⟩ := by
  induction hsp with
  | base _ =>
      obtain ⟨hmem, heq⟩ := specLocHom_mem (engM.specHom K bound hK) hc_R
      exact ⟨hc_v, hmem, heq⟩
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      obtain ⟨hv', hmem', heq'⟩ := ih
      have hrf := rfC_spec M' hv'
      obtain ⟨hmem, heq⟩ := ratFuncSpecHom_C φ' (a' 0) hmem'
      refine ⟨hrf.1, ?_, ?_⟩
      · change (ratFuncModel M').toF (rfC (B'.field eng.K₀) (B'.const eng.K₀ c)) ∈ _
        rw [hrf.2]; exact hmem
      · have hsub : (⟨(ratFuncModel M').toF (BaseTower.const eng.K₀ B'.free c),
            by change (ratFuncModel M').toF (rfC _ _) ∈ _; rw [hrf.2]; exact hmem⟩ :
            ratFuncSpecSubring φ' (a' 0)) =
            ⟨polyToRF F' (Polynomial.C (M'.toF (B'.const eng.K₀ c))), hmem⟩ := Subtype.ext hrf.2
        rw [hsub, heq, heq']
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      letI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      obtain ⟨hv', hmem', heq'⟩ := ih
      have hg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      have hv : (M'.extFieldModel g hg_v).valid (polyC (B'.field eng.K₀) (B'.const eng.K₀ c)) :=
        ⟨M'.polyValid_C hv', Or.inr (by rw [M'.polyToF_C hv', Polynomial.natDegree_C]; exact hg_pos)⟩
      have htoF : (M'.extFieldModel g hg_v).toF (polyC (B'.field eng.K₀) (B'.const eng.K₀ c)) =
          AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.const eng.K₀ c)) := by
        change AdjoinRoot.mk _ (M'.polyToF (polyC _ _)) = _
        rw [M'.polyToF_C hv', AdjoinRoot.mk_C]
      obtain ⟨hmem0, heq0⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hmem'
      obtain ⟨hmem, heq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) hmem0
      refine ⟨hv, ?_, ?_⟩
      · change (M'.extFieldModel g hg_v).toF (polyC _ _) ∈ _; rw [htoF]; exact hmem
      · have hsub : (⟨(M'.extFieldModel g hg_v).toF (BaseTower.const eng.K₀ (B'.alg g fpow) c),
            by change (M'.extFieldModel g hg_v).toF (polyC _ _) ∈ _; rw [htoF]; exact hmem⟩ :
            specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
            ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.const eng.K₀ c)), hmem⟩ := Subtype.ext htoF
        rw [hsub, heq, heq0, heq']

set_option maxHeartbeats 400000 in
lemma TowerSpec.var_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    ∀ (i : Fin n),
      M.valid (B.var eng.K₀ i.val) ∧
      ∃ hmem : M.toF (B.var eng.K₀ i.val) ∈ R,
        φ ⟨M.toF (B.var eng.K₀ i.val), hmem⟩ =
          frobPowK eng.charP (B.frobPows.getD i.val 0) (a i) := by
  induction hsp with
  | base _ =>
      intro i; exact Fin.elim0 i
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro i
      refine Fin.cases ?_ ?_ i
      · have hrf := rfX_spec M'
        obtain ⟨hmem, heq⟩ := ratFuncSpecHom_X φ' (a' 0)
        refine ⟨hrf.1, ?_, ?_⟩
        · change (ratFuncModel M').toF (rfX (B'.field eng.K₀)) ∈ _; rw [hrf.2]; exact hmem
        · have hsub : (⟨(ratFuncModel M').toF (BaseTower.var eng.K₀ B'.free 0),
              by change (ratFuncModel M').toF (rfX _) ∈ _; rw [hrf.2]; exact hmem⟩ :
              ratFuncSpecSubring φ' (a' 0)) =
              ⟨polyToRF F' Polynomial.X, hmem⟩ := Subtype.ext hrf.2
          simp only [BaseTower.frobPows, Fin.val_zero, List.getD_cons_zero, frobPowK_zero_exp]
          rw [hsub, heq]
      · intro j
        obtain ⟨hv', hmem', heq'⟩ := ih j
        have hrf := rfC_spec M' hv'
        obtain ⟨hmem, heq⟩ := ratFuncSpecHom_C φ' (a' 0) hmem'
        refine ⟨hrf.1, ?_, ?_⟩
        · change (ratFuncModel M').toF (rfC (B'.field eng.K₀) (B'.var eng.K₀ j.val)) ∈ _
          rw [hrf.2]; exact hmem
        · have hsub : (⟨(ratFuncModel M').toF (BaseTower.var eng.K₀ B'.free (j.val + 1)),
              by change (ratFuncModel M').toF (rfC _ _) ∈ _; rw [hrf.2]; exact hmem⟩ :
              ratFuncSpecSubring φ' (a' 0)) =
              ⟨polyToRF F' (Polynomial.C (M'.toF (B'.var eng.K₀ j.val))), hmem⟩ := Subtype.ext hrf.2
          simp only [BaseTower.frobPows, Fin.val_succ, List.getD_cons_succ]
          rw [hsub, heq, heq']
          rfl
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      letI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      have hg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      intro i
      refine Fin.cases ?_ ?_ i
      · have hmod := M'.polyMod_spec M'.polyValid_X hg_v hg_irred.ne_zero
        have hv : (M'.extFieldModel g hg_v).valid (polyMod (B'.field eng.K₀) (polyX (B'.field eng.K₀)) g) :=
          ⟨hmod.1, hmod.2.2⟩
        have htoF : (M'.extFieldModel g hg_v).toF (polyMod (B'.field eng.K₀) (polyX (B'.field eng.K₀)) g) =
            AdjoinRoot.root (M'.polyToF g) := by
          change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyMod _ (polyX _) g)) = _
          obtain ⟨q, hdiv⟩ := hmod.2.1
          have h1 := congr_arg (AdjoinRoot.mk (M'.polyToF g)) hdiv
          rw [M'.polyToF_X, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, AdjoinRoot.mk_X] at h1
          exact h1.symm
        obtain ⟨hmem0, heq0⟩ := adjoinRootSpecHom_root φ' hg_mon hg_R hroot
        obtain ⟨hmem, heq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) hmem0
        refine ⟨hv, ?_, ?_⟩
        · change (M'.extFieldModel g hg_v).toF (polyMod _ (polyX _) g) ∈ _; rw [htoF]; exact hmem
        · have hsub : (⟨(M'.extFieldModel g hg_v).toF (BaseTower.var eng.K₀ (B'.alg g fpow) 0),
              by change (M'.extFieldModel g hg_v).toF (polyMod _ (polyX _) g) ∈ _; rw [htoF]; exact hmem⟩ :
              specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
              ⟨AdjoinRoot.root (M'.polyToF g), hmem⟩ := Subtype.ext htoF
          simp only [BaseTower.frobPows, Fin.val_zero, List.getD_cons_zero]
          rw [hsub, heq, heq0]
      · intro j
        obtain ⟨hv', hmem', heq'⟩ := ih j
        have hv : (M'.extFieldModel g hg_v).valid (polyC (B'.field eng.K₀) (B'.var eng.K₀ j.val)) :=
          ⟨M'.polyValid_C hv', Or.inr (by rw [M'.polyToF_C hv', Polynomial.natDegree_C]; exact hg_pos)⟩
        have htoF : (M'.extFieldModel g hg_v).toF (polyC (B'.field eng.K₀) (B'.var eng.K₀ j.val)) =
            AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.var eng.K₀ j.val)) := by
          change AdjoinRoot.mk _ (M'.polyToF (polyC _ _)) = _
          rw [M'.polyToF_C hv', AdjoinRoot.mk_C]
        obtain ⟨hmem0, heq0⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hmem'
        obtain ⟨hmem, heq⟩ := @specLocHom_mem (AdjoinRoot (M'.polyToF g)) K _ _ _
          (adjoinRootSpecHom φ' hg_mon hg_R hroot) _ hmem0
        refine ⟨hv, ?_, ?_⟩
        · change (M'.extFieldModel g hg_v).toF (polyC _ _) ∈ _; rw [htoF]; exact hmem
        · have hsub : (⟨(M'.extFieldModel g hg_v).toF (BaseTower.var eng.K₀ (B'.alg g fpow) (j.val + 1)),
              by change (M'.extFieldModel g hg_v).toF (polyC _ _) ∈ _; rw [htoF]; exact hmem⟩ :
              specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
              ⟨AdjoinRoot.of (M'.polyToF g) (M'.toF (B'.var eng.K₀ j.val)), hmem⟩ := Subtype.ext htoF
          simp only [BaseTower.frobPows, Fin.val_succ, List.getD_cons_succ]
          exact (congr_arg (specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot)) hsub).trans
            (heq.trans (heq0.trans heq'))

/-! ## Section 5: Free Tower Semantics (`freeTowerWF`, `freeTowerSpec`, `freeTower_evalTerm`) -/

/-- Bundled field, `CompFieldModel`, and `TowerWF` for `freeTower α₀ n`. -/
structure FreeTowerData {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) (n : ℕ) where
  F : Type
  instField : Field F
  M : CompFieldModel ((freeTower α₀ n).field K₀) F
  wf : TowerWF M₀ (freeTower α₀ n) F M

attribute [instance] FreeTowerData.instField

/-- Canonical `FreeTowerData` for `freeTower α₀ n`. -/
noncomputable def freeTowerData {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) : (n : ℕ) → FreeTowerData M₀ n
  | 0 => ⟨F₀, inferInstance, M₀, TowerWF.base⟩
  | n + 1 =>
      let prev := freeTowerData M₀ n
      ⟨RatFunc prev.F, inferInstance, ratFuncModel prev.M, TowerWF.free prev.wf⟩

/-- Every point `a : Fin n → K` has a canonical specialization on `freeTower α₀ n`. -/
lemma freeTowerSpec_exists {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    ∀ (n : ℕ) (a : Fin n → K),
      ∃ (R : Subring (freeTowerData M₀ n).F) (φ : R →+* K),
        TowerSpec engM hK (freeTowerData M₀ n).wf a R φ
  | 0, a => ⟨specLocSubring (engM.specHom K bound hK), specLocHom (engM.specHom K bound hK),
      TowerSpec.base a⟩
  | n + 1, a => by
      obtain ⟨R', φ', hsp'⟩ := freeTowerSpec_exists engM hK n (a ∘ Fin.succ)
      exact ⟨ratFuncSpecSubring φ' (a 0), ratFuncSpecHom φ' (a 0), TowerSpec.free hsp'⟩

lemma freeTower_frobPows_getD {α₀ : Type} :
    ∀ (n i : ℕ), (freeTower α₀ n).frobPows.getD i 0 = 0
  | 0, _ => by simp [freeTower, BaseTower.frobPows]
  | n + 1, 0 => by simp [freeTower, BaseTower.frobPows]
  | n + 1, i + 1 => by
      change (0 :: (freeTower α₀ n).frobPows).getD (i + 1) 0 = 0
      rw [List.getD_cons_succ]
      exact freeTower_frobPows_getD n i

lemma TowerWF.const_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F}
    (hB : TowerWF M₀ B F M) {c : α₀} (hc : M₀.valid c) :
    M.valid (B.const K₀ c) := by
  induction hB with
  | base => exact hc
  | free _ ih => exact (rfC_spec _ ih).1
  | @alg _ _ B' _ _ M' _ g hg_v hg_mon hg_irred _ _ ih =>
      letI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      have hg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      dsimp only [BaseTower.const, BaseTower.liftAlg]
      exact ⟨M'.polyValid_C ih, Or.inr (by rw [M'.polyToF_C ih, Polynomial.natDegree_C]; exact hg_pos)⟩

lemma TowerSpec.var_ge_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    ∀ (i : ℕ), n ≤ i →
      M.valid (B.var eng.K₀ i) ∧ M.toF (B.var eng.K₀ i) = 0 := by
  induction hsp with
  | base _ =>
      intro i _; exact ⟨M₀.valid_zero, M₀.toF_zero⟩
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro i hi
      cases i with
      | zero => omega
      | succ j =>
          obtain ⟨hv', h0'⟩ := ih j (by omega)
          have hrf := rfC_spec M' hv'
          refine ⟨hrf.1, ?_⟩
          change (ratFuncModel M').toF (rfC (B'.field eng.K₀) (B'.var eng.K₀ j)) = 0
          rw [hrf.2, h0', map_zero, map_zero]
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      letI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      have hg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      intro i hi
      cases i with
      | zero => omega
      | succ j =>
          obtain ⟨hv', h0'⟩ := ih j (by omega)
          dsimp only [BaseTower.var, BaseTower.liftAlg]
          refine ⟨⟨M'.polyValid_C hv', Or.inr (by rw [M'.polyToF_C hv', Polynomial.natDegree_C]; exact hg_pos)⟩, ?_⟩
          change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC _ _)) = 0
          rw [M'.polyToF_C hv', h0', map_zero, map_zero]

/-- Evaluating any `RingTerm` on `freeTower α₀ n` is valid, lands in `R`, and specializes to `t.evalK`. -/
lemma freeTower_evalTerm {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {a : Fin n → K} {R : Subring (freeTowerData M₀ n).F} {φ : R →+* K}
    (hsp : TowerSpec engM hK (freeTowerData M₀ n).wf a R φ) (t : RingTerm) :
    (freeTowerData M₀ n).M.valid ((freeTower α₀ n).evalTerm eng.K₀ t) ∧
    ∃ hmem : (freeTowerData M₀ n).M.toF ((freeTower α₀ n).evalTerm eng.K₀ t) ∈ R,
      φ ⟨(freeTowerData M₀ n).M.toF ((freeTower α₀ n).evalTerm eng.K₀ t), hmem⟩ =
        t.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) := by
  let M := (freeTowerData M₀ n).M
  induction t with
  | var i =>
      by_cases hi : i < n
      · obtain ⟨hv, hmem, heq⟩ := hsp.var_spec ⟨i, hi⟩
        rw [freeTower_frobPows_getD, frobPowK_zero_exp] at heq
        refine ⟨hv, hmem, ?_⟩
        simpa [RingTerm.evalK, BaseTower.evalTerm, hi] using heq
      · obtain ⟨hv, h0⟩ := hsp.var_ge_spec i (by omega)
        have hmem : M.toF ((freeTower α₀ n).var eng.K₀ i) ∈ R := h0 ▸ R.zero_mem
        refine ⟨hv, hmem, ?_⟩
        have hsub : (⟨M.toF ((freeTower α₀ n).var eng.K₀ i), hmem⟩ : R) = 0 := Subtype.ext h0
        simp only [RingTerm.evalK, BaseTower.evalTerm, hi, ↓reduceDIte]
        rw [hsub, map_zero]
  | zero =>
      refine ⟨M.valid_zero, M.toF_zero ▸ R.zero_mem, ?_⟩
      have hsub : (⟨M.toF ((freeTower α₀ n).field eng.K₀).zero, M.toF_zero ▸ R.zero_mem⟩ : R) = 0 :=
        Subtype.ext M.toF_zero
      change φ ⟨M.toF ((freeTower α₀ n).field eng.K₀).zero, _⟩ = 0
      rw [hsub, map_zero]
  | one =>
      refine ⟨M.valid_one, M.toF_one ▸ R.one_mem, ?_⟩
      have hsub : (⟨M.toF ((freeTower α₀ n).field eng.K₀).one, M.toF_one ▸ R.one_mem⟩ : R) = 1 :=
        Subtype.ext M.toF_one
      change φ ⟨M.toF ((freeTower α₀ n).field eng.K₀).one, _⟩ = 1
      rw [hsub, map_one]
  | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨hv₁, hm₁, he₁⟩ := ih₁
      obtain ⟨hv₂, hm₂, he₂⟩ := ih₂
      have hv := M.valid_add hv₁ hv₂
      have htoF := M.toF_add hv₁ hv₂
      have hmem : M.toF ((freeTower α₀ n).evalTerm eng.K₀ (.add t₁ t₂)) ∈ R := by
        change M.toF (((freeTower α₀ n).field eng.K₀).add _ _) ∈ R
        rw [htoF]; exact R.add_mem hm₁ hm₂
      refine ⟨hv, hmem, ?_⟩
      have hsub : (⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ (.add t₁ t₂)), hmem⟩ : R) =
          ⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ t₁), hm₁⟩ +
          ⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ t₂), hm₂⟩ := Subtype.ext htoF
      rw [hsub, map_add, he₁, he₂]; rfl
  | mul t₁ t₂ ih₁ ih₂ =>
      obtain ⟨hv₁, hm₁, he₁⟩ := ih₁
      obtain ⟨hv₂, hm₂, he₂⟩ := ih₂
      have hv := M.valid_mul hv₁ hv₂
      have htoF := M.toF_mul hv₁ hv₂
      have hmem : M.toF ((freeTower α₀ n).evalTerm eng.K₀ (.mul t₁ t₂)) ∈ R := by
        change M.toF (((freeTower α₀ n).field eng.K₀).mul _ _) ∈ R
        rw [htoF]; exact R.mul_mem hm₁ hm₂
      refine ⟨hv, hmem, ?_⟩
      have hsub : (⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ (.mul t₁ t₂)), hmem⟩ : R) =
          ⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ t₁), hm₁⟩ *
          ⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ t₂), hm₂⟩ := Subtype.ext htoF
      rw [hsub, map_mul, he₁, he₂]; rfl
  | neg t ih =>
      obtain ⟨hv₁, hm₁, he₁⟩ := ih
      have hv := M.valid_neg hv₁
      have htoF := M.toF_neg hv₁
      have hmem : M.toF ((freeTower α₀ n).evalTerm eng.K₀ (.neg t)) ∈ R := by
        change M.toF (((freeTower α₀ n).field eng.K₀).neg _) ∈ R
        rw [htoF]; exact R.neg_mem hm₁
      refine ⟨hv, hmem, ?_⟩
      have hsub : (⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ (.neg t)), hmem⟩ : R) =
          -⟨M.toF ((freeTower α₀ n).evalTerm eng.K₀ t), hm₁⟩ := Subtype.ext htoF
      rw [hsub, map_neg, he₁]; rfl

/-! ## Section 6: `evalInTower`, `evalPolyInTower`, `evalListInTower`, and `varsForSrc` -/

lemma TowerEngineModel.frobPowK_specHom {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    (e : ℕ) (x : engM.baseSubring bound) :
    frobPowK eng.charP e (engM.specHom K bound hK x) = engM.specHom K bound hK x := by
  by_cases hp : eng.charP = 0
  · simp [frobPowK, hp]
  · induction e with
    | zero => simp [frobPowK]
    | succ e ih =>
        rw [← frobPowK_add eng.charP e 1, ih]
        simp only [frobPowK, hp, pow_one, ↓reduceIte]
        exact engM.specHom_frob K bound hK x hp

lemma polyEval_spec_subring {α : Type} {K_c : CompField α} {F K : Type*} [Field F] [Field K]
    {M : CompFieldModel K_c F} {R : Subring F} (φ : R →+* K)
    {p : Poly α} (hp_v : M.PolyValid p) (hp_R : ∀ j, (M.polyToF p).coeff j ∈ R)
    {x : α} (hx_v : M.valid x) (hx_R : M.toF x ∈ R) :
    M.valid (polyEval K_c p x) ∧
    ∃ hmem : M.toF (polyEval K_c p x) ∈ R,
      φ ⟨M.toF (polyEval K_c p x), hmem⟩ =
        (polyMapSubring φ (M.polyToF p) hp_R).eval (φ ⟨M.toF x, hx_R⟩) := by
  have hev := M.polyToF_eval hp_v hx_v
  have hlift : (M.polyToF p).eval (M.toF x) =
      R.subtype ((polyLiftSubring (M.polyToF p) hp_R).eval ⟨M.toF x, hx_R⟩) := by
    have h1 := Polynomial.hom_eval₂ (polyLiftSubring (M.polyToF p) hp_R)
      (RingHom.id R) R.subtype ⟨M.toF x, hx_R⟩
    simpa [Polynomial.eval₂_eq_eval_map, polyLiftSubring_map_subtype] using h1.symm
  have hmem : M.toF (polyEval K_c p x) ∈ R := by
    rw [hev.1, hlift]; exact ((polyLiftSubring (M.polyToF p) hp_R).eval ⟨M.toF x, hx_R⟩).2
  refine ⟨hev.2, hmem, ?_⟩
  have hsub : (⟨M.toF (polyEval K_c p x), hmem⟩ : R) =
      (polyLiftSubring (M.polyToF p) hp_R).eval ⟨M.toF x, hx_R⟩ :=
    Subtype.ext (hev.1.trans hlift)
  rw [hsub, polyMapSubring]
  have h2 := Polynomial.hom_eval₂ (polyLiftSubring (M.polyToF p) hp_R)
    (RingHom.id R) φ ⟨M.toF x, hx_R⟩
  simpa [Polynomial.eval₂_eq_eval_map] using h2

lemma polyMapSubring_comp_frobPowHom {F K : Type*} [Field F] [Field K] {R : Subring F}
    (φ : R →+* K) (p e : ℕ) (hchar : p = 0 ∨ (p.Prime ∧ CharP K p))
    {f : Polynomial F} (hf_R : ∀ j, f.coeff j ∈ R) (x : K) :
    (polyMapSubring ((frobPowHom hchar e).comp φ) f hf_R).eval (frobPowK p e x) =
      frobPowK p e ((polyMapSubring φ f hf_R).eval x) := by
  have hmap : polyMapSubring ((frobPowHom hchar e).comp φ) f hf_R =
      (polyMapSubring φ f hf_R).map (frobPowHom hchar e) := by
    unfold polyMapSubring
    rw [Polynomial.map_map]
  rw [hmap, Polynomial.eval_map]
  change Polynomial.eval₂ (frobPowHom hchar e) (frobPowHom hchar e x) (polyMapSubring φ f hf_R) =
    frobPowHom hchar e ((polyMapSubring φ f hf_R).eval x)
  have h := Polynomial.hom_eval₂ (polyMapSubring φ f hf_R) (RingHom.id K) (frobPowHom hchar e) x
  simpa using h.symm

/-- Inductive strong-definedness predicate: `e` has all base constants in `baseSubring bound`
and all intermediate rational-function denominators nonzero under any `TowerSpec` at `a`. -/
def ElemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    {n : ℕ} → {s : TowerShape n} → (B : BaseTower α₀ s) →
    (Fin n → K) → s.Elem α₀ → Prop
  | _, _, .base, _, c => M₀.valid c ∧ M₀.toF c ∈ engM.baseSubring bound
  | _, _, .free B', a, e =>
      (∀ c ∈ e.num, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) ∧
      (∀ c ∈ e.den, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) ∧
      ∀ (F' : Type) [Field F'] (M' : CompFieldModel (B'.field eng.K₀) F')
        (hB' : TowerWF M₀ B' F' M') (R' : Subring F') (φ' : R' →+* K),
        TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' →
          ∃ (hden_R : ∀ j, (M'.polyToF e.den).coeff j ∈ R'),
            (polyMapSubring φ' (M'.polyToF e.den) hden_R).eval (a 0) ≠ 0
  | _, .alg s', .alg B' _ _, a, p =>
      let pl : List (s'.Elem α₀) := p
      ∀ c ∈ pl, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c

lemma ElemDefinedAt.mem_subring {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    {hB : TowerWF M₀ B F M} (hsp : TowerSpec engM hK hB a R φ) :
    ∀ {e : s.Elem α₀}, ElemDefinedAt engM hK B a e → M.toF e ∈ R := by
  induction hsp with
  | base _ =>
      intro e he; exact (specLocHom_mem _ he.2).1
  | @free n' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro e ⟨hnum, hden, hden_all⟩
      obtain ⟨hden_R, hden_ne⟩ := hden_all F' M' hB' R' φ' hsp'
      have hnum_R : ∀ j, (M'.polyToF e.num).coeff j ∈ R' := by
        intro j
        rw [CompFieldModel.polyToF_coeff]
        by_cases hj : j < e.num.length
        · rw [List.getElem?_eq_getElem hj]
          exact ih (hnum _ (List.getElem_mem hj))
        · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
      exact ⟨M'.polyToF e.num, M'.polyToF e.den, hnum_R, hden_R, hden_ne, rfl⟩
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      letI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro e hp
      dsimp only [ElemDefinedAt] at hp
      let p : Poly (s'.Elem α₀) := e
      have hp_R : ∀ j, (M'.polyToF p).coeff j ∈ R' := by
        intro j
        rw [CompFieldModel.polyToF_coeff]
        by_cases hj : j < p.length
        · rw [List.getElem?_eq_getElem hj]
          exact ih (hp _ (List.getElem_mem hj))
        · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
      exact (@specLocHom_mem (AdjoinRoot (M'.polyToF g)) K _ _ _
        (adjoinRootSpecHom φ' hg_mon hg_R hroot) _ ⟨M'.polyToF p, hp_R, rfl⟩).1

/-- `mapOptWithDens` specification helper. -/
private lemma mapOptWithDens_spec {α β γ : Type} {f : α → Option (β × List γ)}
    {P : α → β → List γ → Prop}
    (hf : ∀ x y ds, f x = some (y, ds) → P x y ds) :
    ∀ (xs : List α) (ys : List β) (ds : List γ),
      mapOptWithDens f xs = some (ys, ds) →
      ∃ hlen : ys.length = xs.length,
      (∀ (i : ℕ) (hi : i < xs.length),
        ∃ ds_i, f xs[i] = some (ys[i]'(hlen ▸ hi), ds_i) ∧
          P xs[i] (ys[i]'(hlen ▸ hi)) ds_i ∧ ∀ d ∈ ds_i, d ∈ ds) := by
  intro xs
  induction xs with
  | nil =>
      intro ys ds h
      simp only [mapOptWithDens, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons x xs ih =>
      intro ys ds h
      simp only [mapOptWithDens] at h
      cases hfx : f x with
      | none => rw [hfx] at h; cases h
      | some p =>
          cases hxs : mapOptWithDens f xs with
          | none => rw [hfx, hxs] at h; cases h
          | some q =>
              rw [hfx, hxs] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hlen, hrec⟩ := ih q.1 q.2 hxs
              refine ⟨by simp [hlen], fun i hi => ?_⟩
              cases i with
              | zero =>
                  exact ⟨p.2, hfx, hf x p.1 p.2 hfx, fun d hd => List.mem_append_left _ hd⟩
              | succ j =>
                  obtain ⟨ds_j, hfj, hPj, hsub⟩ := hrec j (by simp at hi; omega)
                  exact ⟨ds_j, hfj, hPj, fun d hd => List.mem_append_right _ (hsub d hd)⟩

/-- Soundness of `evalInTower`: if `evalInTower` succeeds and all returned denominators specialize
to nonzero elements of `K`, then the result is valid and specializes to `frobPowK p M_exp` applied
to the source specialization! -/
lemma evalInTower_sound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src) :
    ∀ (vars : List (s_dst.Elem α₀)) (hlen : vars.length = k),
      (∀ (i : Fin k),
        M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) →
      ∀ (e : s_src.Elem α₀), M_src.valid e →
        ∀ (res : s_dst.Elem α₀) (dens : List (s_dst.Elem α₀)),
          evalInTower eng.K₀ B_dst vars e = some (res, dens) →
          M_dst.valid res ∧ (∀ d ∈ dens, M_dst.valid d) ∧
          ((∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
            ElemDefinedAt engM hK B_src a_src e →
            ∃ (hres : M_dst.toF res ∈ R_dst) (he_src : M_src.toF e ∈ R_src),
              φ_dst ⟨M_dst.toF res, hres⟩ =
                frobPowK eng.charP M_exp (φ_src ⟨M_src.toF e, he_src⟩)) := by
  have hcharK : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP K eng.charP) :=
    engM.charP_K hK
  induction hsp_src with
  | base a_src =>
      intro vars hlen _ e he_v res dens heval
      simp only [evalInTower, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      refine ⟨hB_dst.const_valid he_v, fun _ hd => by simp at hd, fun _ he_def => ?_⟩
      obtain ⟨_, hc_R⟩ := he_def
      obtain ⟨_, hmem, heq⟩ := hsp_dst.const_spec he_v hc_R
      obtain ⟨he_src, he_src_eq⟩ := specLocHom_mem (engM.specHom K bound hK) hc_R
      refine ⟨hmem, he_src, ?_⟩
      rw [heq, he_src_eq, engM.frobPowK_specHom hK M_exp ⟨M₀.toF e, hc_R⟩]
  | @free k' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro vars hlen hvars e he_v res dens heval
      cases vars with
      | nil => simp at hlen
      | cons v₀ vars' =>
          have hlen' : vars'.length = k' := by simp at hlen; omega
          have hv₀ := hvars ⟨0, Nat.zero_lt_succ k'⟩
          simp only [List.getElem_cons_zero, BaseTower.frobPows,
            List.getD_cons_zero, frobPowK_zero_exp] at hv₀
          have hvars' : ∀ (i : Fin k'),
              M_dst.valid (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp
                    (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i
            have hi := hvars i.succ
            simpa [BaseTower.frobPows] using hi
          simp only [evalInTower] at heval
          cases hnum_ev : mapOptWithDens (evalInTower eng.K₀ B_dst vars') e.num with
          | none => rw [hnum_ev] at heval; cases heval
          | some pnum =>
              cases hden_ev : mapOptWithDens (evalInTower eng.K₀ B_dst vars') e.den with
              | none => rw [hnum_ev, hden_ev] at heval; cases heval
              | some pden =>
                  rw [hnum_ev, hden_ev] at heval
                  dsimp only at heval
                  by_cases hdv0 : (B_dst.field eng.K₀).isZero (polyEval (B_dst.field eng.K₀) pden.1 v₀) = true
                  · simp [hdv0] at heval
                  · simp only [hdv0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
                    obtain ⟨rfl, rfl⟩ := heval
                    have hnum_spec := mapOptWithDens_spec
                      (P := fun c y ds => M'.valid c → M_dst.valid y ∧ (∀ d ∈ ds, M_dst.valid d) ∧
                        ((∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                          ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c →
                          ∃ (hy : M_dst.toF y ∈ R_dst) (hc : M'.toF c ∈ R'),
                            φ_dst ⟨M_dst.toF y, hy⟩ = frobPowK eng.charP M_exp (φ' ⟨M'.toF c, hc⟩)))
                      (fun c y ds hev hc_v => ih vars' hlen' hvars' c hc_v y ds hev)
                      e.num pnum.1 pnum.2 hnum_ev
                    have hden_spec := mapOptWithDens_spec
                      (P := fun c y ds => M'.valid c → M_dst.valid y ∧ (∀ d ∈ ds, M_dst.valid d) ∧
                        ((∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                          ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c →
                          ∃ (hy : M_dst.toF y ∈ R_dst) (hc : M'.toF c ∈ R'),
                            φ_dst ⟨M_dst.toF y, hy⟩ = frobPowK eng.charP M_exp (φ' ⟨M'.toF c, hc⟩)))
                      (fun c y ds hev hc_v => ih vars' hlen' hvars' c hc_v y ds hev)
                      e.den pden.1 pden.2 hden_ev
                    obtain ⟨hlen_num, hnum_at⟩ := hnum_spec
                    obtain ⟨hlen_den, hden_at⟩ := hden_spec
                    have hpnum_v : M_dst.PolyValid pnum.1 := by
                      intro c hc
                      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
                      have hi' : i < e.num.length := hlen_num ▸ hi
                      obtain ⟨_, _, hP, _⟩ := hnum_at i hi'
                      exact (hP (he_v.1 _ (List.getElem_mem hi'))).1
                    have hpden_v : M_dst.PolyValid pden.1 := by
                      intro c hc
                      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
                      have hi' : i < e.den.length := hlen_den ▸ hi
                      obtain ⟨_, _, hP, _⟩ := hden_at i hi'
                      exact (hP (he_v.2.1 _ (List.getElem_mem hi'))).1
                    have hnv_spec := M_dst.polyToF_eval hpnum_v hv₀.1
                    have hdv_spec := M_dst.polyToF_eval hpden_v hv₀.1
                    have hdv_ne : M_dst.toF (polyEval (B_dst.field eng.K₀) pden.1 v₀) ≠ 0 := by
                      intro h0
                      have hiz := (M_dst.isZero_iff hdv_spec.2).mpr h0
                      exact hdv0 hiz
                    have hres_v : M_dst.valid ((B_dst.field eng.K₀).mul
                        (polyEval (B_dst.field eng.K₀) pnum.1 v₀)
                        ((B_dst.field eng.K₀).inv (polyEval (B_dst.field eng.K₀) pden.1 v₀))) :=
                      M_dst.valid_mul hnv_spec.2 (M_dst.valid_inv hdv_spec.2)
                    have hdens_v : ∀ d ∈ polyEval (B_dst.field eng.K₀) pden.1 v₀ :: (pnum.2 ++ pden.2),
                        M_dst.valid d := by
                      intro d hd
                      rcases List.mem_cons.mp hd with rfl | hd
                      · exact hdv_spec.2
                      · have haux : ∀ xs ys ds, mapOptWithDens (evalInTower eng.K₀ B_dst vars') xs = some (ys, ds) →
                            (∀ c ∈ xs, M'.valid c) → ∀ d ∈ ds, M_dst.valid d := by
                          intro xs
                          induction xs with
                          | nil =>
                              intro ys ds h _ d hd
                              simp only [mapOptWithDens, Option.some.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨_, rfl⟩; simp at hd
                          | cons x xs' ihx =>
                              intro ys ds h hxv d hd
                              simp only [mapOptWithDens] at h
                              cases hfx : evalInTower eng.K₀ B_dst vars' x with
                              | none => rw [hfx] at h; cases h
                              | some px =>
                                  cases hxs' : mapOptWithDens (evalInTower eng.K₀ B_dst vars') xs' with
                                  | none => rw [hfx, hxs'] at h; cases h
                                  | some qx =>
                                      rw [hfx, hxs'] at h
                                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨_, rfl⟩
                                      rcases List.mem_append.mp hd with hd | hd
                                      · exact (ih vars' hlen' hvars' x (hxv x (by simp)) px.1 px.2 hfx).2.1 d hd
                                      · exact ihx qx.1 qx.2 hxs' (fun c hc => hxv c (by simp [hc])) d hd
                        rcases List.mem_append.mp hd with hd | hd
                        · exact haux e.num pnum.1 pnum.2 hnum_ev he_v.1 d hd
                        · exact haux e.den pden.1 pden.2 hden_ev he_v.2.1 d hd
                    refine ⟨hres_v, hdens_v, fun hdens_nz he_def => ?_⟩
                    obtain ⟨hnum_def, hden_def, hden_all⟩ := he_def
                    obtain ⟨hden_R, hden_ne_src⟩ := hden_all F' M' hB' R' φ' hsp'
                    have hnum_R_dst : ∀ j, (M_dst.polyToF pnum.1).coeff j ∈ R_dst := by
                      intro j; rw [CompFieldModel.polyToF_coeff]
                      by_cases hj : j < pnum.1.length
                      · rw [List.getElem?_eq_getElem hj]
                        have hj' : j < e.num.length := hlen_num ▸ hj
                        obtain ⟨ds_j, _, hP, hsub⟩ := hnum_at j hj'
                        have hds_nz : ∀ d ∈ ds_j, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                          fun d hd => hdens_nz d (List.mem_cons_of_mem _ (List.mem_append_left _ (hsub d hd)))
                        exact ((hP (he_v.1 _ (List.getElem_mem hj'))).2.2 hds_nz
                          (hnum_def _ (List.getElem_mem hj'))).1
                      · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
                    have hden_R_dst : ∀ j, (M_dst.polyToF pden.1).coeff j ∈ R_dst := by
                      intro j; rw [CompFieldModel.polyToF_coeff]
                      by_cases hj : j < pden.1.length
                      · rw [List.getElem?_eq_getElem hj]
                        have hj' : j < e.den.length := hlen_den ▸ hj
                        obtain ⟨ds_j, _, hP, hsub⟩ := hden_at j hj'
                        have hds_nz : ∀ d ∈ ds_j, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                          fun d hd => hdens_nz d (List.mem_cons_of_mem _ (List.mem_append_right _ (hsub d hd)))
                        exact ((hP (he_v.2.1 _ (List.getElem_mem hj'))).2.2 hds_nz
                          (hden_def _ (List.getElem_mem hj'))).1
                      · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
                    have hnum_R_src : ∀ j, (M'.polyToF e.num).coeff j ∈ R' := by
                      intro j; rw [CompFieldModel.polyToF_coeff]
                      by_cases hj : j < e.num.length
                      · rw [List.getElem?_eq_getElem hj]
                        exact ElemDefinedAt.mem_subring hsp' (hnum_def _ (List.getElem_mem hj))
                      · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
                    obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
                    obtain ⟨_, hnv_R, hnv_eq⟩ := polyEval_spec_subring φ_dst hpnum_v hnum_R_dst hv₀.1 hv₀_R
                    obtain ⟨_, hdv_R, hdv_eq⟩ := polyEval_spec_subring φ_dst hpden_v hden_R_dst hv₀.1 hv₀_R
                    obtain ⟨hdv_R', hdv_nz⟩ := hdens_nz _ (List.mem_cons_self ..)
                    have hdv_nz' : φ_dst ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) pden.1 v₀), hdv_R⟩ ≠ 0 := hdv_nz
                    obtain ⟨hdv_inv_R, hdv_inv_eq⟩ := hsp_dst.inv_mem hdv_R hdv_nz'
                    have hres_toF : M_dst.toF ((B_dst.field eng.K₀).mul
                        (polyEval (B_dst.field eng.K₀) pnum.1 v₀)
                        ((B_dst.field eng.K₀).inv (polyEval (B_dst.field eng.K₀) pden.1 v₀))) =
                        M_dst.toF (polyEval (B_dst.field eng.K₀) pnum.1 v₀) *
                        (M_dst.toF (polyEval (B_dst.field eng.K₀) pden.1 v₀))⁻¹ := by
                      rw [M_dst.toF_mul hnv_spec.2 (M_dst.valid_inv hdv_spec.2),
                        M_dst.toF_inv hdv_spec.2]
                    have hres_R : M_dst.toF ((B_dst.field eng.K₀).mul
                        (polyEval (B_dst.field eng.K₀) pnum.1 v₀)
                        ((B_dst.field eng.K₀).inv (polyEval (B_dst.field eng.K₀) pden.1 v₀))) ∈ R_dst := by
                      rw [hres_toF]; exact R_dst.mul_mem hnv_R hdv_inv_R
                    obtain ⟨he_src, he_src_eq⟩ := ratFuncSpecHom_div φ' (a' 0) hnum_R_src hden_R hden_ne_src
                    have hnum_poly_eq : polyMapSubring φ_dst (M_dst.polyToF pnum.1) hnum_R_dst =
                        polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.num) hnum_R_src := by
                      ext j
                      change (polyMapSubring φ_dst (M_dst.polyToF pnum.1) hnum_R_dst).coeff j =
                        (polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.num) hnum_R_src).coeff j
                      rw [polyMapSubring_coeff, polyMapSubring_coeff]
                      by_cases hj : j < e.num.length
                      · have hj_p : j < pnum.1.length := hlen_num.symm ▸ hj
                        obtain ⟨ds_j, _, hP, hsub⟩ := hnum_at j hj
                        have hds_nz : ∀ d ∈ ds_j, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                          fun d hd => hdens_nz d (List.mem_cons_of_mem _ (List.mem_append_left _ (hsub d hd)))
                        obtain ⟨hy_R, hc_R, hyeq⟩ := (hP (he_v.1 _ (List.getElem_mem hj))).2.2 hds_nz
                          (hnum_def _ (List.getElem_mem hj))
                        have hc1 : (M_dst.polyToF pnum.1).coeff j = M_dst.toF pnum.1[j] := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_getElem hj_p]
                        have hc2 : (M'.polyToF e.num).coeff j = M'.toF e.num[j] := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_getElem hj]
                        rw [show (⟨(M_dst.polyToF pnum.1).coeff j, hnum_R_dst j⟩ : R_dst) = ⟨M_dst.toF pnum.1[j], hy_R⟩ from Subtype.ext hc1,
                          show (⟨(M'.polyToF e.num).coeff j, hnum_R_src j⟩ : R') = ⟨M'.toF e.num[j], hc_R⟩ from Subtype.ext hc2]
                        exact hyeq
                      · have hc1 : (M_dst.polyToF pnum.1).coeff j = 0 := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_none (by omega)]
                        have hc2 : (M'.polyToF e.num).coeff j = 0 := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_none (by omega)]
                        rw [show (⟨(M_dst.polyToF pnum.1).coeff j, hnum_R_dst j⟩ : R_dst) = 0 from Subtype.ext hc1,
                          show (⟨(M'.polyToF e.num).coeff j, hnum_R_src j⟩ : R') = 0 from Subtype.ext hc2,
                          map_zero, map_zero]
                    have hden_poly_eq : polyMapSubring φ_dst (M_dst.polyToF pden.1) hden_R_dst =
                        polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.den) hden_R := by
                      ext j
                      change (polyMapSubring φ_dst (M_dst.polyToF pden.1) hden_R_dst).coeff j =
                        (polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.den) hden_R).coeff j
                      rw [polyMapSubring_coeff, polyMapSubring_coeff]
                      by_cases hj : j < e.den.length
                      · have hj_p : j < pden.1.length := hlen_den.symm ▸ hj
                        obtain ⟨ds_j, _, hP, hsub⟩ := hden_at j hj
                        have hds_nz : ∀ d ∈ ds_j, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                          fun d hd => hdens_nz d (List.mem_cons_of_mem _ (List.mem_append_right _ (hsub d hd)))
                        obtain ⟨hy_R, hc_R, hyeq⟩ := (hP (he_v.2.1 _ (List.getElem_mem hj))).2.2 hds_nz
                          (hden_def _ (List.getElem_mem hj))
                        have hc1 : (M_dst.polyToF pden.1).coeff j = M_dst.toF pden.1[j] := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_getElem hj_p]
                        have hc2 : (M'.polyToF e.den).coeff j = M'.toF e.den[j] := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_getElem hj]
                        rw [show (⟨(M_dst.polyToF pden.1).coeff j, hden_R_dst j⟩ : R_dst) = ⟨M_dst.toF pden.1[j], hy_R⟩ from Subtype.ext hc1,
                          show (⟨(M'.polyToF e.den).coeff j, hden_R j⟩ : R') = ⟨M'.toF e.den[j], hc_R⟩ from Subtype.ext hc2]
                        exact hyeq
                      · have hc1 : (M_dst.polyToF pden.1).coeff j = 0 := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_none (by omega)]
                        have hc2 : (M'.polyToF e.den).coeff j = 0 := by
                          rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_none (by omega)]
                        rw [show (⟨(M_dst.polyToF pden.1).coeff j, hden_R_dst j⟩ : R_dst) = 0 from Subtype.ext hc1,
                          show (⟨(M'.polyToF e.den).coeff j, hden_R j⟩ : R') = 0 from Subtype.ext hc2,
                          map_zero, map_zero]
                    refine ⟨hres_R, he_src, ?_⟩
                    have hsub_res : (⟨M_dst.toF ((B_dst.field eng.K₀).mul
                        (polyEval (B_dst.field eng.K₀) pnum.1 v₀)
                        ((B_dst.field eng.K₀).inv (polyEval (B_dst.field eng.K₀) pden.1 v₀))), hres_R⟩ : R_dst) =
                        ⟨M_dst.toF (polyEval (B_dst.field eng.K₀) pnum.1 v₀), hnv_R⟩ *
                        ⟨(M_dst.toF (polyEval (B_dst.field eng.K₀) pden.1 v₀))⁻¹, hdv_inv_R⟩ := Subtype.ext hres_toF
                    have ha0_eq : a' ⟨0, Nat.zero_lt_succ k'⟩ = a' 0 := rfl
                    rw [hsub_res, map_mul, hdv_inv_eq, hnv_eq, hdv_eq, hv₀_eq, ha0_eq,
                      hnum_poly_eq, hden_poly_eq,
                      polyMapSubring_comp_frobPowHom φ' eng.charP M_exp hcharK hnum_R_src (a' 0),
                      polyMapSubring_comp_frobPowHom φ' eng.charP M_exp hcharK hden_R (a' 0)]
                    have hsub_src : (⟨(ratFuncModel M').toF e, he_src⟩ : ratFuncSpecSubring φ' (a' 0)) =
                        ⟨polyToRF F' (M'.polyToF e.num) / polyToRF F' (M'.polyToF e.den), he_src⟩ := rfl
                    rw [hsub_src, he_src_eq, ← div_eq_mul_inv]
                    exact (map_div₀ (frobPowHom hcharK M_exp) _ _).symm
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      letI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro vars hlen hvars e he_v res dens heval
      cases vars with
      | nil => simp at hlen
      | cons v₀ vars' =>
          have hlen' : vars'.length = k' := by simp at hlen; omega
          have hv₀ := hvars ⟨0, Nat.zero_lt_succ k'⟩
          simp only [List.getElem_cons_zero, BaseTower.frobPows,
            List.getD_cons_zero] at hv₀
          have hvars' : ∀ (i : Fin k'),
              M_dst.valid (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vars'[i.val]'(hlen'.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp
                    (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) := by
            intro i; have hi := hvars i.succ; simpa [BaseTower.frobPows] using hi
          simp only [evalInTower] at heval
          cases hp_ev : mapOptWithDens (evalInTower eng.K₀ B_dst vars') e with
          | none => rw [hp_ev] at heval; cases heval
          | some pp =>
              rw [hp_ev] at heval
              simp only [Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              have hp_spec := mapOptWithDens_spec
                (P := fun c y ds => M'.valid c → M_dst.valid y ∧ (∀ d ∈ ds, M_dst.valid d) ∧
                  ((∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                    ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c →
                    ∃ (hy : M_dst.toF y ∈ R_dst) (hc : M'.toF c ∈ R'),
                      φ_dst ⟨M_dst.toF y, hy⟩ = frobPowK eng.charP M_exp (φ' ⟨M'.toF c, hc⟩)))
                (fun c y ds hev hc_v => ih vars' hlen' hvars' c hc_v y ds hev)
                e pp.1 pp.2 hp_ev
              obtain ⟨hlen_p, hp_at⟩ := hp_spec
              have hpp_v : M_dst.PolyValid pp.1 := by
                intro c hc
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
                have hi' : i < e.length := hlen_p ▸ hi
                obtain ⟨_, _, hP, _⟩ := hp_at i hi'
                exact (hP (he_v.1 _ (List.getElem_mem hi'))).1
              have hres_spec := M_dst.polyToF_eval hpp_v hv₀.1
              have hdens_v : ∀ d ∈ pp.2, M_dst.valid d := by
                have : ∀ xs ys ds, mapOptWithDens (evalInTower eng.K₀ B_dst vars') xs = some (ys, ds) →
                    (∀ c ∈ xs, M'.valid c) → ∀ d ∈ ds, M_dst.valid d := by
                  intro xs
                  induction xs with
                  | nil =>
                      intro ys ds h _ d hd
                      simp only [mapOptWithDens, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨_, rfl⟩; simp at hd
                  | cons x xs' ihx =>
                      intro ys ds h hxv d hd
                      simp only [mapOptWithDens] at h
                      cases hfx : evalInTower eng.K₀ B_dst vars' x with
                      | none => rw [hfx] at h; cases h
                      | some px =>
                          cases hxs' : mapOptWithDens (evalInTower eng.K₀ B_dst vars') xs' with
                          | none => rw [hfx, hxs'] at h; cases h
                          | some qx =>
                              rw [hfx, hxs'] at h
                              simp only [Option.some.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨_, rfl⟩
                              rcases List.mem_append.mp hd with hd | hd
                              · exact (ih vars' hlen' hvars' x (hxv x (by simp)) px.1 px.2 hfx).2.1 d hd
                              · exact ihx qx.1 qx.2 hxs' (fun c hc => hxv c (by simp [hc])) d hd
                exact this e pp.1 pp.2 hp_ev he_v.1
              refine ⟨hres_spec.2, hdens_v, fun hdens_nz hp_def => ?_⟩
              dsimp only [ElemDefinedAt] at hp_def
              let ep : Poly (s'.Elem α₀) := e
              have hlen_ep : pp.1.length = ep.length := hlen_p
              have hp_R_dst : ∀ j, (M_dst.polyToF pp.1).coeff j ∈ R_dst := by
                intro j; rw [CompFieldModel.polyToF_coeff]
                by_cases hj : j < pp.1.length
                · rw [List.getElem?_eq_getElem hj]
                  have hj' : j < ep.length := hlen_p ▸ hj
                  obtain ⟨ds_j, _, hP, hsub⟩ := hp_at j hj'
                  have hds_nz : ∀ d ∈ ds_j, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                    fun d hd => hdens_nz d (hsub d hd)
                  exact ((hP (he_v.1 _ (List.getElem_mem hj'))).2.2 hds_nz
                    (hp_def _ (List.getElem_mem hj'))).1
                · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
              have hp_R_src : ∀ j, (M'.polyToF ep).coeff j ∈ R' := by
                intro j; rw [CompFieldModel.polyToF_coeff]
                by_cases hj : j < ep.length
                · rw [List.getElem?_eq_getElem hj]
                  exact ElemDefinedAt.mem_subring hsp' (hp_def _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
              obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
              obtain ⟨_, hres_R, hres_eq⟩ := polyEval_spec_subring φ_dst hpp_v hp_R_dst hv₀.1 hv₀_R
              obtain ⟨he_mk_R, he_mk_eq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hp_R_src
              obtain ⟨he_src, he_src_eq⟩ := @specLocHom_mem (AdjoinRoot (M'.polyToF g)) K _ _ _
                (adjoinRootSpecHom φ' hg_mon hg_R hroot) _ he_mk_R
              have hp_poly_eq : polyMapSubring φ_dst (M_dst.polyToF pp.1) hp_R_dst =
                  polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF ep) hp_R_src := by
                ext j
                change (polyMapSubring φ_dst (M_dst.polyToF pp.1) hp_R_dst).coeff j =
                  (polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF ep) hp_R_src).coeff j
                rw [polyMapSubring_coeff, polyMapSubring_coeff]
                by_cases hj : j < ep.length
                · have hj_p : j < pp.1.length := hlen_p.symm ▸ hj
                  obtain ⟨ds_j, _, hP, hsub⟩ := hp_at j hj
                  have hds_nz : ∀ d ∈ ds_j, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 :=
                    fun d hd => hdens_nz d (hsub d hd)
                  obtain ⟨hy_R, hc_R, hyeq⟩ := (hP (he_v.1 _ (List.getElem_mem hj))).2.2 hds_nz
                    (hp_def _ (List.getElem_mem hj))
                  have hc1 : (M_dst.polyToF pp.1).coeff j = M_dst.toF pp.1[j] := by
                    rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_getElem hj_p]
                  have hc2 : (M'.polyToF ep).coeff j = M'.toF ep[j] := by
                    rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_getElem hj]
                  rw [show (⟨(M_dst.polyToF pp.1).coeff j, hp_R_dst j⟩ : R_dst) = ⟨M_dst.toF pp.1[j], hy_R⟩ from Subtype.ext hc1,
                    show (⟨(M'.polyToF ep).coeff j, hp_R_src j⟩ : R') = ⟨M'.toF ep[j], hc_R⟩ from Subtype.ext hc2]
                  exact hyeq
                · have hc1 : (M_dst.polyToF pp.1).coeff j = 0 := by
                    rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_none (by omega)]
                  have hc2 : (M'.polyToF ep).coeff j = 0 := by
                    rw [CompFieldModel.polyToF_coeff, List.getElem?_eq_none (by omega)]
                  rw [show (⟨(M_dst.polyToF pp.1).coeff j, hp_R_dst j⟩ : R_dst) = 0 from Subtype.ext hc1,
                    show (⟨(M'.polyToF ep).coeff j, hp_R_src j⟩ : R') = 0 from Subtype.ext hc2,
                    map_zero, map_zero]
              refine ⟨hres_R, he_src, ?_⟩
              have ha0_eq : a' ⟨0, Nat.zero_lt_succ k'⟩ = a' 0 := rfl
              rw [hres_eq, hv₀_eq, ha0_eq, hp_poly_eq,
                polyMapSubring_comp_frobPowHom φ' eng.charP M_exp hcharK hp_R_src (frobPowK eng.charP fpow (a' 0))]
              have hsub_src : (⟨(M'.extFieldModel g hg_v).toF ep, he_src⟩ :
                  specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
                  ⟨AdjoinRoot.mk (M'.polyToF g) (M'.polyToF ep), he_src⟩ := rfl
              rw [hsub_src, he_src_eq, he_mk_eq]

end FODecide.FinFields
