/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# `p`-adic Fields — Angular Components, Hensel Lemmas, and Pas-Language Syntax

Foundations for the computable decision procedure `padicDP` for `Th(ℚ_[p])`:
1. Angular component `padicAC p m : ℚ_[p] → ZMod (p ^ m)` and its algebraic / ultrametric
   properties (`padicAC_mul`, `padicAC_add_of_val_lt`, `exists_of_val_ac`, etc.).
2. Hensel lifting corollaries on `ℚ_[p]` (unique root in a Hensel ball and linear approximation).
3. Computable syntax and semantics of the 2-sorted Pas language `PasForm`
   (field variables in `ℚ_[p]`, value-group variables in `ℤ`, and concrete residue predicates
   `ac_m(f) = r mod p^m`).
-/

@[expose] public section

namespace FODecide.Padic

/-! ### Section 1: Valuation and Angular Component on `ℚ_[p]` -/

section PadicBasics

variable {p : ℕ} [Fact p.Prime]

theorem padic_p_ne_zero : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem padic_norm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ :=
  Padic.norm_p

theorem padic_valuation_p : ((p : ℚ_[p])).valuation = 1 :=
  Padic.valuation_p

theorem padic_valuation_p_zpow (k : ℤ) : ((p : ℚ_[p]) ^ k).valuation = k := by
  have hp : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
  have hnorm : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-k) := by
    rw [norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg]
  have h2 := Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero k hp)
  rw [hnorm] at h2
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinj := (zpow_right_strictMono₀ hp1).injective h2
  omega

/-- Unit part of a nonzero `x : ℚ_[p]`: `x * p^(-v(x)) ∈ ℤ_[p]`. -/
noncomputable def padicUnit (x : ℚ_[p]) : ℤ_[p] :=
  open Classical in
  if hx : x = 0 then 0
  else ⟨x * (p : ℚ_[p]) ^ (-x.valuation), by
    change ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ ≤ 1
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg,
        neg_neg, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), neg_add_cancel, zpow_zero]⟩

theorem padicUnit_coe {x : ℚ_[p]} (hx : x ≠ 0) :
    (padicUnit x : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation) := by
  simp [padicUnit, hx]

theorem padicUnit_norm {x : ℚ_[p]} (hx : x ≠ 0) : ‖padicUnit x‖ = 1 := by
  change ‖(padicUnit x : ℚ_[p])‖ = 1
  rw [padicUnit_coe hx, norm_mul, Padic.norm_eq_zpow_neg_valuation hx, norm_zpow, Padic.norm_p,
      inv_zpow, ← zpow_neg, neg_neg, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),
      neg_add_cancel, zpow_zero]

theorem eq_p_zpow_mul_padicUnit {x : ℚ_[p]} (hx : x ≠ 0) :
    x = (p : ℚ_[p]) ^ x.valuation * (padicUnit x : ℚ_[p]) := by
  rw [padicUnit_coe hx, ← mul_assoc, mul_comm ((p : ℚ_[p]) ^ x.valuation) x, mul_assoc,
      ← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero, mul_one]

/-- Angular component `ac_m : ℚ_[p] → ZMod (p ^ m)`: `toZModPow m (padicUnit x)` for `x ≠ 0`, `0` for `x = 0`. -/
noncomputable def padicAC (p m : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ZMod (p ^ m) :=
  PadicInt.toZModPow m (padicUnit x)

theorem padicAC_zero (m : ℕ) : padicAC p m (0 : ℚ_[p]) = 0 := by
  unfold padicAC padicUnit; simp

theorem padicUnit_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicUnit (x * y) = padicUnit x * padicUnit y := by
  apply Subtype.ext
  change (padicUnit (x * y) : ℚ_[p]) = (padicUnit x : ℚ_[p]) * (padicUnit y : ℚ_[p])
  rw [padicUnit_coe (mul_ne_zero hx hy), padicUnit_coe hx, padicUnit_coe hy,
      Padic.valuation_mul hx hy, neg_add, zpow_add₀ padic_p_ne_zero]
  ring

theorem padicAC_mul (m : ℕ) {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicAC p m (x * y) = padicAC p m x * padicAC p m y := by
  unfold padicAC; rw [padicUnit_mul hx hy, map_mul]

theorem padicUnit_p_zpow_mul (k : ℤ) {x : ℚ_[p]} (hx : x ≠ 0) :
    padicUnit ((p : ℚ_[p]) ^ k * x) = padicUnit x := by
  apply Subtype.ext
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := zpow_ne_zero k padic_p_ne_zero
  rw [padicUnit_coe (mul_ne_zero hpk hx), padicUnit_coe hx,
      Padic.valuation_mul hpk hx, padic_valuation_p_zpow, neg_add, zpow_add₀ padic_p_ne_zero]
  have hcancel : (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-k) = 1 := by
    rw [← zpow_add₀ padic_p_ne_zero, add_neg_cancel, zpow_zero]
  calc (p : ℚ_[p]) ^ k * x * ((p : ℚ_[p]) ^ (-k) * (p : ℚ_[p]) ^ (-x.valuation))
      = ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-k)) * (x * (p : ℚ_[p]) ^ (-x.valuation)) := by ring
    _ = x * (p : ℚ_[p]) ^ (-x.valuation) := by rw [hcancel, one_mul]

theorem padicAC_p_zpow_mul (m : ℕ) (k : ℤ) {x : ℚ_[p]} (hx : x ≠ 0) :
    padicAC p m ((p : ℚ_[p]) ^ k * x) = padicAC p m x := by
  unfold padicAC; rw [padicUnit_p_zpow_mul k hx]

theorem norm_le_iff_valuation_ge {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖y‖ ≤ ‖x‖ ↔ x.valuation ≤ y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [zpow_le_zpow_iff_right₀ hp1]
  omega

theorem norm_lt_iff_valuation_gt {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖y‖ < ‖x‖ ↔ x.valuation < y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [zpow_lt_zpow_iff_right₀ hp1]
  omega

theorem padic_valuation_neg (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.2 hx)
    have h2 := Padic.norm_eq_zpow_neg_valuation hx
    rw [norm_neg, h2] at h1
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hinj := (zpow_right_strictMono₀ hp1).injective h1
    omega

theorem padic_add_ne_zero_of_val_lt {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : x.valuation < y.valuation) : x + y ≠ 0 := by
  intro h0
  have heq : y = -x := eq_neg_of_add_eq_zero_right h0
  have hv : y.valuation = x.valuation := by rw [heq, padic_valuation_neg]
  omega

theorem padic_valuation_add_of_val_lt {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : x.valuation < y.valuation) : (x + y).valuation = x.valuation := by
  have hxy : x + y ≠ 0 := padic_add_ne_zero_of_val_lt hx hy hlt
  have hlt_norm : ‖y‖ < ‖x‖ := (norm_lt_iff_valuation_gt hx hy).2 hlt
  have hnorm : ‖x + y‖ = ‖x‖ := by
    apply le_antisymm
    · exact le_trans (Padic.nonarchimedean x y) (max_le (le_refl _) (le_of_lt hlt_norm))
    · have h1 : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
        simpa [add_neg_cancel_right] using Padic.nonarchimedean (x + y) (-y)
      rw [norm_neg] at h1
      rcases le_max_iff.1 h1 with h | h
      · exact h
      · exact absurd h (not_le_of_gt hlt_norm)
  rw [Padic.norm_eq_zpow_neg_valuation hxy, Padic.norm_eq_zpow_neg_valuation hx] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinj := (zpow_right_strictMono₀ hp1).injective hnorm
  omega

theorem padicAC_add_of_val_ge {m : ℕ} (hm : 1 ≤ m) {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hle : x.valuation + m ≤ y.valuation) :
    padicAC p m (x + y) = padicAC p m x := by
  have hlt : x.valuation < y.valuation := by omega
  have hxy : x + y ≠ 0 := padic_add_ne_zero_of_val_lt hx hy hlt
  have hval : (x + y).valuation = x.valuation := padic_valuation_add_of_val_lt hx hy hlt
  unfold padicAC
  rw [← sub_eq_zero, ← map_sub]
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  change ‖((padicUnit (x + y) : ℚ_[p]) - (padicUnit x : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-(m : ℤ))
  rw [padicUnit_coe hxy, padicUnit_coe hx, hval, ← sub_mul, add_sub_cancel_left,
      norm_mul, Padic.norm_eq_zpow_neg_valuation hy, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg,
      neg_neg, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [zpow_le_zpow_iff_right₀ hp1]
  omega

theorem padicAC_eq_iff {m : ℕ} {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : x.valuation = y.valuation) :
    padicAC p m x = padicAC p m y ↔ x - y = 0 ∨ x.valuation + m ≤ (x - y).valuation := by
  unfold padicAC
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow]
  change ‖((padicUnit x : ℚ_[p]) - (padicUnit y : ℚ_[p]))‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ↔ _
  rw [padicUnit_coe hx, padicUnit_coe hy, ← hv, ← sub_mul]
  by_cases hsub : x - y = 0
  · simp [hsub]
  · simp only [hsub, false_or]
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hsub, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg,
        neg_neg, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [zpow_le_zpow_iff_right₀ hp1]
    omega

theorem padicAC_not_dvd_p {m : ℕ} (hm : 1 ≤ m) {x : ℚ_[p]} (hx : x ≠ 0) :
    ¬ (p ∣ (padicAC p m x).val) := by
  intro hdvd
  have h1 : ZMod.cast (padicAC p m x) = (0 : ZMod (p ^ 1)) := by
    have hpm : p ^ 1 ∣ p ^ m := pow_dvd_pow p hm
    rw [← ZMod.natCast_zmod_val (padicAC p m x), ZMod.cast_natCast hpm]
    exact (ZMod.natCast_eq_zero_iff _ (p ^ 1)).2 (by simpa using hdvd)
  have h2 : PadicInt.toZModPow 1 (padicUnit x) = 0 := by
    have hcast := PadicInt.cast_toZModPow 1 m hm (padicUnit x)
    rw [← hcast]; exact h1
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h2
  rw [padicUnit_norm hx, Nat.cast_one, zpow_neg_one] at h2
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  linarith

theorem exists_of_val_ac {m : ℕ} (hm : 1 ≤ m) (γ : ℤ) (r : ℕ) (hr : ¬ p ∣ r) :
    ∃ x : ℚ_[p], x ≠ 0 ∧ x.valuation = γ ∧ padicAC p m x = (r : ZMod (p ^ m)) := by
  have hp : p.Prime := Fact.out
  have hr_ne : (r : ℚ_[p]) ≠ 0 := by
    intro h0; exact hr (by have := Nat.cast_eq_zero.1 h0; rw [this]; exact dvd_zero p)
  have hr_norm : ‖(r : ℚ_[p])‖ = 1 := by
    have h1 : ‖(r : ℤ_[p])‖ = 1 := by
      have hle : ‖(r : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
      have hnot : ¬ (‖(r : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ)) := by
        rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
            map_natCast, ZMod.natCast_eq_zero_iff]
        simpa using hr
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · exfalso; apply hnot
        have hlt' : ‖(r : ℚ_[p])‖ < (p : ℝ) ^ (0 : ℤ) := by simpa using hlt
        rw [Padic.norm_eq_zpow_neg_valuation hr_ne] at hlt'
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hv1 : 1 ≤ ((r : ℚ_[p])).valuation := by
          have := (zpow_lt_zpow_iff_right₀ hp1).1 hlt'; omega
        change ‖(r : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ)
        rw [Padic.norm_eq_zpow_neg_valuation hr_ne, zpow_le_zpow_iff_right₀ hp1]
        omega
    exact h1
  have hr_val : ((r : ℚ_[p])).valuation = 0 := by
    have h := Padic.norm_eq_zpow_neg_valuation hr_ne
    rw [hr_norm] at h
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hinj := (zpow_right_strictMono₀ hp1).injective (by simpa using h.symm : (p : ℝ) ^ (-((r : ℚ_[p])).valuation) = (p : ℝ) ^ (0 : ℤ))
    omega
  let x : ℚ_[p] := (p : ℚ_[p]) ^ γ * (r : ℚ_[p])
  have hx : x ≠ 0 := mul_ne_zero (zpow_ne_zero γ padic_p_ne_zero) hr_ne
  refine ⟨x, hx, ?_, ?_⟩
  · dsimp only [x]
    rw [Padic.valuation_mul (zpow_ne_zero γ padic_p_ne_zero) hr_ne, padic_valuation_p_zpow, hr_val, add_zero]
  · dsimp only [x]
    rw [padicAC_p_zpow_mul m γ hr_ne]
    unfold padicAC
    have hu : padicUnit (r : ℚ_[p]) = (r : ℤ_[p]) := by
      apply Subtype.ext
      rw [padicUnit_coe hr_ne, hr_val, neg_zero, zpow_zero, mul_one]
      simp
    rw [hu, map_natCast]

/-! ### Section 2: Computable Multivariate & Univariate Polynomials -/

/-- A monomial `c * ∏ x_i ^ e[i]` over `ℤ`. -/
abbrev PMon := ℤ × List ℕ

/-- A multivariate polynomial over `ℤ` in de Bruijn-indexed field variables. -/
abbrev PPoly := List PMon

/-- Evaluate `∏ ρ i ^ e[i]` in any `CommRing`. -/
def evalExps {R : Type*} [CommRing R] : List ℕ → (ℕ → R) → R
  | [], _ => 1
  | k :: es, ρ => ρ 0 ^ k * evalExps es (fun i => ρ (i + 1))

/-- Evaluate a `PPoly` in any `CommRing`. -/
def evalPPoly {R : Type*} [CommRing R] (f : PPoly) (ρ : ℕ → R) : R :=
  match f with
  | [] => 0
  | (c, es) :: tl => (c : R) * evalExps es ρ + evalPPoly tl ρ

def addExps : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addExps as bs

def ppolyZero : PPoly := []
def ppolyConst (c : ℤ) : PPoly := if c = 0 then [] else [(c, [])]
def ppolyVar (i : ℕ) : PPoly := [(1, List.replicate i 0 ++ [1])]
def ppolyAdd (f g : PPoly) : PPoly := f ++ g
def ppolyNeg (f : PPoly) : PPoly := f.map fun m => (-m.1, m.2)
def ppolySub (f g : PPoly) : PPoly := ppolyAdd f (ppolyNeg g)
def ppolyMulMon (m : PMon) (g : PPoly) : PPoly :=
  g.map fun m' => (m.1 * m'.1, addExps m.2 m'.2)
def ppolyMul (f g : PPoly) : PPoly :=
  f.flatMap fun m => ppolyMulMon m g
def ppolyShift (f : PPoly) : PPoly :=
  f.map fun m => (m.1, 0 :: m.2)

theorem evalExps_addExps {R : Type*} [CommRing R] :
    ∀ (a b : List ℕ) (ρ : ℕ → R), evalExps (addExps a b) ρ = evalExps a ρ * evalExps b ρ
  | [], _, _ => by simp [addExps, evalExps]
  | _ :: _, [], _ => by simp [addExps, evalExps]
  | a :: as, b :: bs, ρ => by
    simp only [addExps, evalExps, evalExps_addExps as bs, pow_add]; ring

theorem evalPPoly_const {R : Type*} [CommRing R] (c : ℤ) (ρ : ℕ → R) :
    evalPPoly (ppolyConst c) ρ = (c : R) := by
  unfold ppolyConst; split_ifs with h
  · simp [h, evalPPoly]
  · simp [evalPPoly, evalExps]

theorem evalExps_replicate_zero {R : Type*} [CommRing R] :
    ∀ (i : ℕ) (ρ : ℕ → R), evalExps (List.replicate i 0 ++ [1]) ρ = ρ i
  | 0, ρ => by simp [evalExps]
  | i + 1, ρ => by
    simp only [List.replicate_succ, List.cons_append, evalExps, pow_zero, one_mul]
    exact evalExps_replicate_zero i (fun j => ρ (j + 1))

theorem evalPPoly_var {R : Type*} [CommRing R] (i : ℕ) (ρ : ℕ → R) :
    evalPPoly (ppolyVar i) ρ = ρ i := by
  simp [ppolyVar, evalPPoly, evalExps_replicate_zero]

theorem evalPPoly_add {R : Type*} [CommRing R] (f g : PPoly) (ρ : ℕ → R) :
    evalPPoly (ppolyAdd f g) ρ = evalPPoly f ρ + evalPPoly g ρ := by
  induction f with
  | nil => simp [ppolyAdd, evalPPoly]
  | cons m tl ih =>
    simp only [ppolyAdd, List.cons_append, evalPPoly]
    change (m.1 : R) * evalExps m.2 ρ + evalPPoly (ppolyAdd tl g) ρ = _
    rw [ih]; ring

theorem evalPPoly_neg {R : Type*} [CommRing R] (f : PPoly) (ρ : ℕ → R) :
    evalPPoly (ppolyNeg f) ρ = -evalPPoly f ρ := by
  induction f with
  | nil => simp [ppolyNeg, evalPPoly]
  | cons m tl ih =>
    simp only [ppolyNeg, List.map_cons, evalPPoly, Int.cast_neg]
    change -(m.1 : R) * evalExps m.2 ρ + evalPPoly (ppolyNeg tl) ρ = _
    rw [ih]; ring

theorem evalPPoly_sub {R : Type*} [CommRing R] (f g : PPoly) (ρ : ℕ → R) :
    evalPPoly (ppolySub f g) ρ = evalPPoly f ρ - evalPPoly g ρ := by
  simp [ppolySub, evalPPoly_add, evalPPoly_neg, sub_eq_add_neg]

theorem evalPPoly_mulMon {R : Type*} [CommRing R] (m : PMon) (g : PPoly) (ρ : ℕ → R) :
    evalPPoly (ppolyMulMon m g) ρ = (m.1 : R) * evalExps m.2 ρ * evalPPoly g ρ := by
  induction g with
  | nil => simp [ppolyMulMon, evalPPoly]
  | cons m' tl ih =>
    simp only [ppolyMulMon, List.map_cons, evalPPoly, Int.cast_mul, evalExps_addExps]
    change (m.1 : R) * (m'.1 : R) * (evalExps m.2 ρ * evalExps m'.2 ρ) + evalPPoly (ppolyMulMon m tl) ρ = _
    rw [ih]; ring

theorem evalPPoly_mul {R : Type*} [CommRing R] (f g : PPoly) (ρ : ℕ → R) :
    evalPPoly (ppolyMul f g) ρ = evalPPoly f ρ * evalPPoly g ρ := by
  induction f with
  | nil => simp [ppolyMul, evalPPoly]
  | cons m tl ih =>
    simp only [ppolyMul, List.flatMap_cons]
    change evalPPoly (ppolyAdd (ppolyMulMon m g) (ppolyMul tl g)) ρ = _
    rw [evalPPoly_add, evalPPoly_mulMon, ih]; simp only [evalPPoly]; ring

theorem evalPPoly_shift {R : Type*} [CommRing R] (f : PPoly) (a : R) (ρ : ℕ → R) :
    evalPPoly (ppolyShift f) (fun i => match i with | 0 => a | j + 1 => ρ j) = evalPPoly f ρ := by
  induction f with
  | nil => simp [ppolyShift, evalPPoly]
  | cons m tl ih =>
    simp only [ppolyShift, List.map_cons, evalPPoly, evalExps, pow_zero, one_mul]
    congr 1

/-! ### Section 3: Two-Sorted Pas Language (`VTerm`, `PasAtom`, `PasForm`) -/

/-- Value-group linear terms over `ℤ`, referencing integer variables and valuations of `PPoly`s. -/
inductive VTerm
  | const (c : ℤ)
  | vvar (i : ℕ)
  | valOf (f : PPoly)
  | add (t1 t2 : VTerm)
  | neg (t : VTerm)
  | smul (c : ℤ) (t : VTerm)
  deriving Repr

/-- Evaluate a `VTerm` in `ℤ` under field assignment `ρ : ℕ → ℚ_[p]` and value assignment `ν : ℕ → ℤ`. -/
noncomputable def evalVTerm {p : ℕ} [Fact p.Prime] (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) : VTerm → ℤ
  | .const c => c
  | .vvar i => ν i
  | .valOf f => (evalPPoly f ρ).valuation
  | .add t1 t2 => evalVTerm ρ ν t1 + evalVTerm ρ ν t2
  | .neg t => -evalVTerm ρ ν t
  | .smul c t => c * evalVTerm ρ ν t

/-- Atomic formulas of the 2-sorted Pas language over `ℚ_[p]`. -/
inductive PasAtom
  | eq0 (f : PPoly)
  | vle (t1 t2 : VTerm)
  | vdvd (m : ℕ) (t : VTerm)
  | acEq (m : ℕ) (f : PPoly) (r : ℕ)
  deriving Repr

/-- Semantics of `PasAtom` over `ℚ_[p]`. -/
def evalPasAtom {p : ℕ} [Fact p.Prime] (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) : PasAtom → Prop
  | .eq0 f => evalPPoly f ρ = 0
  | .vle t1 t2 => evalVTerm ρ ν t1 ≤ evalVTerm ρ ν t2
  | .vdvd m t => (m : ℤ) ∣ evalVTerm ρ ν t
  | .acEq m f r => evalPPoly f ρ ≠ 0 ∧ padicAC p m (evalPPoly f ρ) = (r : ZMod (p ^ m))

/-- Formulas of the 2-sorted Pas language over `ℚ_[p]`. -/
inductive PasForm
  | atom (a : PasAtom)
  | falsum
  | imp (φ ψ : PasForm)
  | exK (φ : PasForm)
  | exZ (φ : PasForm)
  deriving Repr

namespace PasForm

def tru : PasForm := .imp .falsum .falsum
def not (φ : PasForm) : PasForm := .imp φ .falsum
def and (φ ψ : PasForm) : PasForm := not (.imp φ (not ψ))
def or (φ ψ : PasForm) : PasForm := .imp (not φ) ψ
def allK (φ : PasForm) : PasForm := not (.exK (not φ))
def allZ (φ : PasForm) : PasForm := not (.exZ (not φ))

def bigAnd : List PasForm → PasForm
  | [] => tru
  | φ :: tl => and φ (bigAnd tl)

def bigOr : List PasForm → PasForm
  | [] => .falsum
  | φ :: tl => or φ (bigOr tl)

/-- Prepend an element to a de Bruijn environment `ℕ → α`. -/
def consEnv {α : Type*} (a : α) (ρ : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => ρ i

/-- Semantics of `PasForm` over `ℚ_[p]`. -/
def eval {p : ℕ} [Fact p.Prime] : PasForm → (ℕ → ℚ_[p]) → (ℕ → ℤ) → Prop
  | .atom a, ρ, ν => evalPasAtom ρ ν a
  | .falsum, _, _ => False
  | .imp φ ψ, ρ, ν => eval φ ρ ν → eval ψ ρ ν
  | .exK φ, ρ, ν => ∃ x : ℚ_[p], eval φ (consEnv x ρ) ν
  | .exZ φ, ρ, ν => ∃ γ : ℤ, eval φ ρ (consEnv γ ν)

@[simp] theorem eval_tru {p : ℕ} [Fact p.Prime] (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval tru ρ ν ↔ True := by simp [tru, eval]

@[simp] theorem eval_not {p : ℕ} [Fact p.Prime] (φ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (not φ) ρ ν ↔ ¬ eval φ ρ ν := by simp [not, eval]

@[simp] theorem eval_and {p : ℕ} [Fact p.Prime] (φ ψ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (and φ ψ) ρ ν ↔ eval φ ρ ν ∧ eval ψ ρ ν := by
  simp only [and, eval_not, eval]; tauto

@[simp] theorem eval_or {p : ℕ} [Fact p.Prime] (φ ψ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (or φ ψ) ρ ν ↔ eval φ ρ ν ∨ eval ψ ρ ν := by
  simp only [or, eval_not, eval]; tauto

@[simp] theorem eval_allK {p : ℕ} [Fact p.Prime] (φ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (allK φ) ρ ν ↔ ∀ x : ℚ_[p], eval φ (consEnv x ρ) ν := by
  simp [allK, eval]

@[simp] theorem eval_allZ {p : ℕ} [Fact p.Prime] (φ : PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (allZ φ) ρ ν ↔ ∀ γ : ℤ, eval φ ρ (consEnv γ ν) := by
  simp [allZ, eval]

theorem eval_bigAnd {p : ℕ} [Fact p.Prime] (l : List PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (bigAnd l) ρ ν ↔ ∀ φ ∈ l, eval φ ρ ν := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ tl ih => simp [bigAnd, ih]

theorem eval_bigOr {p : ℕ} [Fact p.Prime] (l : List PasForm) (ρ : ℕ → ℚ_[p]) (ν : ℕ → ℤ) :
    eval (bigOr l) ρ ν ↔ ∃ φ ∈ l, eval φ ρ ν := by
  induction l with
  | nil => simp [bigOr, eval]
  | cons φ tl ih => simp [bigOr, ih]

end PasForm

end PadicBasics

end FODecide.Padic
