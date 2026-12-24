/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.PadicSyntax
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# `p`-adic Fields — Univariate Polynomials, Hasse Derivatives, and Hensel Ball Lemmas

1. `PUPoly`: computable univariate polynomials in `x_0` over `PPoly` (in `x_1, x_2, ...`),
   with `toUPoly`, `ofUPoly`, `uDeriv`, `uHasseDeriv`, and `uPrem` (pseudo-remainder).
2. `padic_dominant_term`: dominant-term valuation and `ac_m` for sums in `ℚ_[p]`.
3. `padic_const_ball` & `padic_hensel_ball`: on a ball `‖u - u_0‖ ≤ p^{-(2C + m)}` in `ℤ_[p]`
   where `‖g'(u_0)‖ ≥ p^{-C}`, either `g` has constant valuation and `ac_m` (if `‖g(u_0)‖ > p^{-(2C + m)}`),
   or `g` has a unique root `α` in the ball and `g(u)` is linearly approximated by `g'(u_0) * (u - α)`
   in both valuation and `ac_m`!
-/

@[expose] public section

namespace FODecide.Padic

/-! ### Section 1: Univariate Polynomials `PUPoly` over `PPoly` -/

/-- Univariate polynomial in `x_0` whose coefficients are `PPoly`s in `x_1, x_2, ...`. -/
abbrev PUPoly := List PPoly

def uEval {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) : R :=
  match u with
  | [] => 0
  | c :: tl => evalPPoly c ρ + x * uEval tl x ρ

noncomputable def uToPoly {R : Type*} [CommRing R] (u : PUPoly) (ρ : ℕ → R) : Polynomial R :=
  match u with
  | [] => 0
  | c :: tl => Polynomial.C (evalPPoly c ρ) + Polynomial.X * uToPoly tl ρ

theorem uToPoly_eval {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) :
    (uToPoly u ρ).eval x = uEval u x ρ := by
  induction u with
  | nil => simp [uToPoly, uEval]
  | cons c tl ih => simp [uToPoly, uEval, ih]

def uAdd : PUPoly → PUPoly → PUPoly
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => ppolyAdd a b :: uAdd as bs

def uScale (c : PPoly) (u : PUPoly) : PUPoly :=
  u.map (ppolyMul c)

def uShift (k : ℕ) (u : PUPoly) : PUPoly :=
  List.replicate k ppolyZero ++ u

def uNeg (u : PUPoly) : PUPoly :=
  u.map ppolyNeg

def uSub (u v : PUPoly) : PUPoly :=
  uAdd u (uNeg v)

/-- Split a `PPoly` into a `PUPoly` in variable `0`. -/
def monToUPoly (m : PMon) : PUPoly :=
  match m.2 with
  | [] => [[(m.1, [])]]
  | k :: es => uShift k [[(m.1, es)]]

def toUPoly (f : PPoly) : PUPoly :=
  match f with
  | [] => []
  | m :: tl => uAdd (monToUPoly m) (toUPoly tl)

/-- Convert a `PUPoly` back to a `PPoly`. -/
def ofUPoly : PUPoly → PPoly
  | [] => []
  | c :: tl => ppolyAdd (ppolyShift c) (ppolyMul (ppolyVar 0) (ofUPoly tl))

/-- `k`-th Hasse derivative `∑_{j ≥ k} C(j, k) a_j X^{j - k}`. -/
def uHasseDerivAux (k : ℕ) : ℕ → PUPoly → PUPoly
  | _, [] => []
  | j, a :: tl =>
    if j < k then uHasseDerivAux k (j + 1) tl
    else ppolyMul (ppolyConst (Nat.choose j k)) a :: uHasseDerivAux k (j + 1) tl

def uHasseDeriv (k : ℕ) (u : PUPoly) : PUPoly :=
  uHasseDerivAux k 0 u

/-- Formal derivative `u' = uHasseDeriv 1 u`. -/
def uDeriv (u : PUPoly) : PUPoly :=
  uHasseDeriv 1 u

/-- Leading coefficient (last entry) and degree-1-reduced tail. -/
def uLeadCoeff : PUPoly → PPoly
  | [] => ppolyZero
  | [c] => c
  | _ :: tl => uLeadCoeff tl

/-- Drop the last element of a `PUPoly`. -/
def uDropLast : PUPoly → PUPoly
  | [] => []
  | [_] => []
  | c :: tl => c :: uDropLast tl

/-- One step of pseudo-division of `f` by `g` (assuming `g ≠ []` and `f.length ≥ g.length`):
    computes `lc(g) * f - lc(f) * X^(deg f - deg g) * g`, dropping the top zero slot. -/
def uPremStep (f g : PUPoly) : PUPoly :=
  let lcF := uLeadCoeff f
  let lcG := uLeadCoeff g
  let d := f.length - g.length
  uDropLast (uSub (uScale lcG f) (uShift d (uScale lcF g)))

/-- Pseudo-remainder `uPrem fuel f g` (structural on `fuel`):
    returns `(k, r)` such that `lc(g)^k * f ≡ r (mod g)` and `r.length < g.length`. -/
def uPremAux : ℕ → PUPoly → PUPoly → ℕ × PUPoly
  | 0, f, _ => (0, f)
  | fuel + 1, f, g =>
    if g.isEmpty || f.length < g.length then (0, f)
    else
      let (k, r) := uPremAux fuel (uPremStep f g) g
      (k + 1, r)

def uPrem (f g : PUPoly) : ℕ × PUPoly :=
  uPremAux f.length f g

theorem uEval_add {R : Type*} [CommRing R] (a b : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval (uAdd a b) x ρ = uEval a x ρ + uEval b x ρ := by
  induction a generalizing b with
  | nil => simp [uAdd, uEval]
  | cons a as ih =>
    cases b with
    | nil => simp [uAdd, uEval]
    | cons b bs =>
      simp only [uAdd, uEval, evalPPoly_add, ih bs]; ring

theorem uEval_scale {R : Type*} [CommRing R] (c : PPoly) (u : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval (uScale c u) x ρ = evalPPoly c ρ * uEval u x ρ := by
  induction u with
  | nil => simp [uScale, uEval]
  | cons a tl ih =>
    simp only [uScale, List.map_cons, uEval, evalPPoly_mul]
    change evalPPoly c ρ * evalPPoly a ρ + x * uEval (uScale c tl) x ρ = _
    rw [ih]; ring

theorem uEval_neg {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval (uNeg u) x ρ = -uEval u x ρ := by
  induction u with
  | nil => simp [uNeg, uEval]
  | cons a tl ih =>
    simp only [uNeg, List.map_cons, uEval, evalPPoly_neg]
    change -evalPPoly a ρ + x * uEval (uNeg tl) x ρ = _
    rw [ih]; ring

theorem uEval_sub {R : Type*} [CommRing R] (u v : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval (uSub u v) x ρ = uEval u x ρ - uEval v x ρ := by
  simp [uSub, uEval_add, uEval_neg, sub_eq_add_neg]

theorem uEval_shift {R : Type*} [CommRing R] (k : ℕ) (u : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval (uShift k u) x ρ = x ^ k * uEval u x ρ := by
  induction k with
  | zero => simp [uShift]
  | succ k ih =>
    simp only [uShift, List.replicate_succ, List.cons_append, uEval, ppolyZero, evalPPoly, zero_add]
    change x * uEval (uShift k u) x ρ = _
    rw [ih, pow_succ']; ring

theorem uEval_toUPoly {R : Type*} [CommRing R] (f : PPoly) (x : R) (ρ : ℕ → R) :
    uEval (toUPoly f) x ρ = evalPPoly f (PasForm.consEnv x ρ) := by
  induction f with
  | nil => simp [toUPoly, uEval, evalPPoly]
  | cons m tl ih =>
    simp only [toUPoly, uEval_add, ih, evalPPoly]
    congr 1
    rcases m with ⟨c, es⟩
    cases es with
    | nil => simp [monToUPoly, uEval, evalPPoly, evalExps]
    | cons k es' =>
      simp only [monToUPoly, uEval_shift, uEval, evalPPoly, evalExps, PasForm.consEnv,
        mul_zero, add_zero]
      ring

theorem evalPPoly_ofUPoly {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) :
    evalPPoly (ofUPoly u) (PasForm.consEnv x ρ) = uEval u x ρ := by
  induction u with
  | nil => simp [ofUPoly, evalPPoly, uEval]
  | cons c tl ih =>
    simp only [ofUPoly, evalPPoly_add, evalPPoly_mul, evalPPoly_var, PasForm.consEnv, ih, uEval]
    congr 1
    exact evalPPoly_shift c x ρ

theorem uEval_eq_sum {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval u x ρ = ∑ i ∈ Finset.range u.length, evalPPoly (u.getD i []) ρ * x ^ i := by
  induction u with
  | nil => simp [uEval]
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [uEval, List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']; ring

theorem uEval_hasseDerivAux {R : Type*} [CommRing R] (k : ℕ) (v : PUPoly) (c : R) (ρ : ℕ → R) :
    ∀ j : ℕ,
      uEval (uHasseDerivAux k j v) c ρ =
        ∑ i ∈ Finset.range v.length,
          (Nat.choose (i + j) k : R) * evalPPoly (v.getD i []) ρ * c ^ ((i + j) - max j k) := by
  induction v with
  | nil => intro j; simp [uHasseDerivAux, uEval]
  | cons a tl ih =>
    intro j
    rw [List.length_cons, Finset.sum_range_succ']
    unfold uHasseDerivAux
    split_ifs with hlt
    · rw [ih (j + 1)]
      have h0 : Nat.choose (0 + j) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [h0, Nat.cast_zero, zero_mul, add_zero, List.getD_cons_succ]
      apply Finset.sum_congr rfl
      intro i _
      have hmax1 : max (j + 1) k = k := Nat.max_eq_right (by omega)
      have hmax2 : max j k = k := Nat.max_eq_right (by omega)
      have hadd : i + (j + 1) = (i + 1) + j := by omega
      rw [hmax1, hmax2, hadd]
    · simp only [uEval, evalPPoly_mul, evalPPoly_const, ih (j + 1), Finset.mul_sum,
        List.getD_cons_zero, List.getD_cons_succ]
      have hmax0 : max j k = j := Nat.max_eq_left (by omega)
      have hmax1 : max (j + 1) k = j + 1 := Nat.max_eq_left (by omega)
      rw [hmax0, hmax1]
      have h0 : (0 + j) - j = 0 := by omega
      rw [h0, pow_zero, mul_one, zero_add, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        have h1 : i + (j + 1) - (j + 1) = i := by omega
        have h2 : i + 1 + j - j = i + 1 := by omega
        have h3 : i + (j + 1) = i + 1 + j := by omega
        rw [h1, h2, h3, pow_succ']; ring
      · simp

theorem uEval_hasseDeriv {R : Type*} [CommRing R] (k : ℕ) (u : PUPoly) (c : R) (ρ : ℕ → R) :
    uEval (uHasseDeriv k u) c ρ =
      ∑ i ∈ Finset.range u.length,
        (Nat.choose i k : R) * evalPPoly (u.getD i []) ρ * c ^ (i - k) := by
  simpa [uHasseDeriv] using uEval_hasseDerivAux k u c ρ 0

/-- Taylor expansion of `uEval u (c + t) ρ` in terms of Hasse derivatives `uHasseDeriv k u`:
    `uEval u (c + t) ρ = ∑ k ∈ Finset.range u.length, uEval (uHasseDeriv k u) c ρ * t ^ k`! -/
theorem uEval_taylor {R : Type*} [CommRing R] (u : PUPoly) (c t : R) (ρ : ℕ → R) :
    uEval u (c + t) ρ =
      ∑ k ∈ Finset.range u.length, uEval (uHasseDeriv k u) c ρ * t ^ k := by
  rw [uEval_eq_sum]
  simp_rw [uEval_hasseDeriv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < u.length := Finset.mem_range.1 hi
  have hterm : ∑ k ∈ Finset.range u.length,
      (Nat.choose i k : R) * evalPPoly (u.getD i []) ρ * c ^ (i - k) * t ^ k =
      evalPPoly (u.getD i []) ρ *
        ∑ k ∈ Finset.range u.length, t ^ k * c ^ (i - k) * (Nat.choose i k : R) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hterm]
  congr 1
  have hsub : Finset.range (i + 1) ⊆ Finset.range u.length :=
    Finset.range_mono (by omega)
  have hsum_eq : ∑ k ∈ Finset.range u.length, t ^ k * c ^ (i - k) * (Nat.choose i k : R) =
      ∑ k ∈ Finset.range (i + 1), t ^ k * c ^ (i - k) * (Nat.choose i k : R) := by
    symm
    apply Finset.sum_subset hsub
    intro k _ hk
    have hgt : i < k := by simp only [Finset.mem_range] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hsum_eq, ← add_pow, add_comm]

theorem uHasseDerivAux_length_le (k : ℕ) (v : PUPoly) :
    ∀ j : ℕ, (uHasseDerivAux k j v).length ≤ v.length - (k - j) := by
  induction v with
  | nil => intro j; simp [uHasseDerivAux]
  | cons a tl ih =>
    intro j
    unfold uHasseDerivAux
    split_ifs with hlt
    · have := ih (j + 1)
      simp only [List.length_cons]
      omega
    · have := ih (j + 1)
      simp only [List.length_cons]
      omega

theorem uHasseDeriv_length_le (k : ℕ) (u : PUPoly) :
    (uHasseDeriv k u).length ≤ u.length - k :=
  uHasseDerivAux_length_le k u 0

theorem uEval_deriv {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval (uDeriv u) x ρ = (uToPoly u ρ).derivative.eval x := by
  have hderiv : ∀ v : PUPoly, (uToPoly v ρ).derivative.eval x =
      ∑ i ∈ Finset.range v.length, (i : R) * evalPPoly (v.getD i []) ρ * x ^ (i - 1) := by
    intro v
    induction v with
    | nil => simp [uToPoly]
    | cons a tl ih =>
      simp only [uToPoly, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, uToPoly_eval, ih, uEval_eq_sum]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, List.getD_cons_succ, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ']; ring
  rw [hderiv, uDeriv, uEval_hasseDeriv]
  apply Finset.sum_congr rfl
  intro i _
  simp [Nat.choose_one_right]

theorem uDropLast_length (u : PUPoly) : (uDropLast u).length = u.length - 1 := by
  induction u with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => simp [uDropLast, ih]

theorem uEval_dropLast {R : Type*} [CommRing R] (u : PUPoly) (x : R) (ρ : ℕ → R) :
    uEval u x ρ = uEval (uDropLast u) x ρ + evalPPoly (uLeadCoeff u) ρ * x ^ (u.length - 1) := by
  induction u with
  | nil => simp [uDropLast, uLeadCoeff, uEval, ppolyZero, evalPPoly]
  | cons a tl ih =>
    cases tl with
    | nil => simp [uDropLast, uLeadCoeff, uEval]
    | cons b tl' =>
      change evalPPoly a ρ + x * uEval (b :: tl') x ρ =
        evalPPoly a ρ + x * uEval (uDropLast (b :: tl')) x ρ +
          evalPPoly (uLeadCoeff (b :: tl')) ρ * x ^ ((a :: b :: tl').length - 1)
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ']; ring

theorem uAdd_length (a b : PUPoly) : (uAdd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [uAdd]
  | cons a as ih =>
    cases b with
    | nil => simp [uAdd]
    | cons b bs => simp [uAdd, ih bs, Nat.succ_max_succ]

theorem uScale_length (c : PPoly) (u : PUPoly) : (uScale c u).length = u.length := by
  simp [uScale]

theorem uNeg_length (u : PUPoly) : (uNeg u).length = u.length := by
  simp [uNeg]

theorem uSub_length (a b : PUPoly) : (uSub a b).length = max a.length b.length := by
  simp [uSub, uAdd_length, uNeg_length]

theorem uShift_length (k : ℕ) (u : PUPoly) : (uShift k u).length = k + u.length := by
  simp [uShift]

theorem uLeadCoeff_add_eq {R : Type*} [CommRing R] (a b : PUPoly) (h : a.length = b.length)
    (ρ : ℕ → R) :
    evalPPoly (uLeadCoeff (uAdd a b)) ρ =
      evalPPoly (uLeadCoeff a) ρ + evalPPoly (uLeadCoeff b) ρ := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [uAdd, uLeadCoeff, ppolyZero, evalPPoly]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have hbs : as.length = bs.length := Nat.succ.inj h
      cases as with
      | nil =>
        cases bs with
        | nil => simp [uAdd, uLeadCoeff, evalPPoly_add]
        | cons _ _ => simp at hbs
      | cons a' as' =>
        cases bs with
        | nil => simp at hbs
        | cons b' bs' =>
          simp only [uAdd, uLeadCoeff]
          exact ih (b' :: bs') hbs

theorem uLeadCoeff_scale {R : Type*} [CommRing R] (c : PPoly) (u : PUPoly) (ρ : ℕ → R) :
    evalPPoly (uLeadCoeff (uScale c u)) ρ = evalPPoly c ρ * evalPPoly (uLeadCoeff u) ρ := by
  induction u with
  | nil => simp [uScale, uLeadCoeff, ppolyZero, evalPPoly]
  | cons a tl ih =>
    cases tl with
    | nil => simp [uScale, uLeadCoeff, evalPPoly_mul]
    | cons b tl' =>
      simpa [uScale, uLeadCoeff] using ih

theorem uLeadCoeff_neg {R : Type*} [CommRing R] (u : PUPoly) (ρ : ℕ → R) :
    evalPPoly (uLeadCoeff (uNeg u)) ρ = -evalPPoly (uLeadCoeff u) ρ := by
  induction u with
  | nil => simp [uNeg, uLeadCoeff, ppolyZero, evalPPoly]
  | cons a tl ih =>
    cases tl with
    | nil => simp [uNeg, uLeadCoeff, evalPPoly_neg]
    | cons b tl' => simpa [uNeg, uLeadCoeff] using ih

theorem uLeadCoeff_shift (k : ℕ) (u : PUPoly) (hu : u ≠ []) :
    uLeadCoeff (uShift k u) = uLeadCoeff u := by
  induction k with
  | zero => simp [uShift]
  | succ k ih =>
    simp only [uShift, List.replicate_succ, List.cons_append]
    cases h : List.replicate k ppolyZero ++ u with
    | nil =>
      have : (List.replicate k ppolyZero ++ u).length = 0 := by rw [h]; rfl
      simp at this; exact absurd this.2 hu
    | cons b tl =>
      simp only [uLeadCoeff]
      rw [← h]; exact ih

theorem uPremStep_length (f g : PUPoly) (hg : g ≠ []) (hge : g.length ≤ f.length) :
    (uPremStep f g).length = f.length - 1 := by
  unfold uPremStep
  rw [uDropLast_length, uSub_length, uScale_length, uShift_length, uScale_length]
  have : f.length - g.length + g.length = f.length := Nat.sub_add_cancel hge
  rw [this, max_self]

theorem uPremStep_spec {R : Type*} [CommRing R] (f g : PUPoly) (hg : g ≠ [])
    (hge : g.length ≤ f.length) (x : R) (ρ : ℕ → R) :
    evalPPoly (uLeadCoeff g) ρ * uEval f x ρ =
      (evalPPoly (uLeadCoeff f) ρ * x ^ (f.length - g.length)) * uEval g x ρ +
        uEval (uPremStep f g) x ρ := by
  set s := uSub (uScale (uLeadCoeff g) f) (uShift (f.length - g.length) (uScale (uLeadCoeff f) g))
  have hlen1 : (uScale (uLeadCoeff g) f).length = f.length := uScale_length _ _
  have hlen2 : (uNeg (uShift (f.length - g.length) (uScale (uLeadCoeff f) g))).length = f.length := by
    rw [uNeg_length, uShift_length, uScale_length]; omega
  have hlc_s : evalPPoly (uLeadCoeff s) ρ = 0 := by
    have h1 := uLeadCoeff_add_eq (uScale (uLeadCoeff g) f)
      (uNeg (uShift (f.length - g.length) (uScale (uLeadCoeff f) g))) (by omega) ρ
    have hsg_ne : uScale (uLeadCoeff f) g ≠ [] := by simp [uScale, hg]
    rw [uLeadCoeff_scale, uLeadCoeff_neg, uLeadCoeff_shift _ _ hsg_ne, uLeadCoeff_scale] at h1
    change evalPPoly (uLeadCoeff s) ρ = _ at h1
    rw [h1]; ring
  have hdrop := uEval_dropLast s x ρ
  rw [hlc_s, zero_mul, add_zero] at hdrop
  change uEval s x ρ = uEval (uPremStep f g) x ρ at hdrop
  have hs_eval : uEval s x ρ =
      evalPPoly (uLeadCoeff g) ρ * uEval f x ρ -
        x ^ (f.length - g.length) * (evalPPoly (uLeadCoeff f) ρ * uEval g x ρ) := by
    simp [s, uEval_sub, uEval_scale, uEval_shift]
  rw [← hdrop, hs_eval]; ring

theorem uPremAux_spec {R : Type*} [CommRing R] (fuel : ℕ) (f g : PUPoly) (hg : g ≠ [])
    (hfuel : f.length ≤ fuel) (x : R) (ρ : ℕ → R) :
    let res := uPremAux fuel f g
    res.2.length < g.length ∧
    ∃ q : R, evalPPoly (uLeadCoeff g) ρ ^ res.1 * uEval f x ρ =
      q * uEval g x ρ + uEval res.2 x ρ := by
  induction fuel generalizing f with
  | zero =>
    have hf0 : f.length = 0 := by omega
    have hgpos : 0 < g.length := List.length_pos_iff.2 hg
    exact ⟨by simp [uPremAux, hf0, hgpos], 0, by simp [uPremAux]⟩
  | succ fuel ih =>
    unfold uPremAux
    have hgn : g.isEmpty = false := by cases g with | nil => exact absurd rfl hg | cons _ _ => rfl
    simp only [hgn, Bool.false_or, decide_eq_true_eq]
    split_ifs with hlt
    · exact ⟨hlt, 0, by simp⟩
    · have hge : g.length ≤ f.length := by omega
      have hlen : (uPremStep f g).length = f.length - 1 := uPremStep_length f g hg hge
      have hfuel' : (uPremStep f g).length ≤ fuel := by omega
      obtain ⟨hr_lt, q', hq'⟩ := ih (uPremStep f g) hfuel'
      refine ⟨hr_lt, ?_⟩
      have hstep := uPremStep_spec f g hg hge x ρ
      refine ⟨q' + evalPPoly (uLeadCoeff g) ρ ^ (uPremAux fuel (uPremStep f g) g).1 *
        (evalPPoly (uLeadCoeff f) ρ * x ^ (f.length - g.length)), ?_⟩
      rw [pow_succ, mul_assoc, hstep, mul_add, hq']
      ring

theorem uPrem_spec {R : Type*} [CommRing R] (f g : PUPoly) (hg : g ≠ []) (x : R) (ρ : ℕ → R) :
    let res := uPrem f g
    res.2.length < g.length ∧
    ∃ q : R, evalPPoly (uLeadCoeff g) ρ ^ res.1 * uEval f x ρ =
      q * uEval g x ρ + uEval res.2 x ρ :=
  uPremAux_spec f.length f g hg (le_refl _) x ρ

/-- Elementary quadratic Taylor remainder for any polynomial over a commutative ring:
    `g(u) - g(a) = g'(a) * (u - a) + (u - a)^2 * q`. -/
theorem poly_eval_sub_eq_mul_add_sq_mul {R : Type*} [CommRing R] (g : Polynomial R) (u a : R) :
    ∃ q : R, g.eval u - g.eval a = g.derivative.eval a * (u - a) + (u - a) ^ 2 * q := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨rp, hrp⟩ := ihp
    obtain ⟨rq, hrq⟩ := ihq
    refine ⟨rp + rq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linear_combination hrp + hrq
  | monomial n c =>
    have hpow : ∀ k : ℕ, ∃ r : R,
        u ^ k - a ^ k = (k : R) * a ^ (k - 1) * (u - a) + (u - a) ^ 2 * r := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨r, hr⟩ := ih
        cases k with
        | zero => exact ⟨0, by simp⟩
        | succ k =>
          refine ⟨(k + 1 : R) * a ^ k + u * r, ?_⟩
          have h1 : u ^ (k + 2) - a ^ (k + 2) = u * (u ^ (k + 1) - a ^ (k + 1)) + a ^ (k + 1) * (u - a) := by
            ring
          rw [h1, hr]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
    obtain ⟨r, hr⟩ := hpow n
    refine ⟨c * r, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    linear_combination c * hr

/-! ### Section 2: Dominant-Term and Hensel Ball Lemmas on `ℚ_[p]` -/

section HenselBalls

variable {p : ℕ} [Fact p.Prime]

/-- Dominant-term valuation and angular component for a finite sum in `ℚ_[p]`. -/
theorem padic_sum_dominant {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {i0 : ι} (hi0 : i0 ∈ s)
    (hf0 : f i0 ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hdom : ∀ i ∈ s, i ≠ i0 → f i ≠ 0 → (f i0).valuation + m ≤ (f i).valuation) :
    (∑ i ∈ s, f i) ≠ 0 ∧
    (∑ i ∈ s, f i).valuation = (f i0).valuation ∧
    padicAC p m (∑ i ∈ s, f i) = padicAC p m (f i0) := by
  classical
  have hsplit : ∑ i ∈ s, f i = f i0 + ∑ i ∈ s.erase i0, f i := (Finset.add_sum_erase s f hi0).symm
  rw [hsplit]
  set rest := ∑ i ∈ s.erase i0, f i
  by_cases hrest : rest = 0
  · rw [hrest, add_zero]; exact ⟨hf0, rfl, rfl⟩
  · have hrest_val : (f i0).valuation + m ≤ rest.valuation := by
      have hnorm_le : ‖rest‖ ≤ (p : ℝ) ^ (-((f i0).valuation + m)) := by
        have haux : ∀ (T : Finset ι), (∀ i ∈ T, f i ≠ 0 → (f i0).valuation + m ≤ (f i).valuation) →
            ‖∑ i ∈ T, f i‖ ≤ (p : ℝ) ^ (-((f i0).valuation + m)) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp; exact zpow_nonneg (Nat.cast_nonneg p) _
          | insert a T ha ihT =>
            rw [Finset.sum_insert ha]
            refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ (ihT fun i hi => hT i (Finset.mem_insert_of_mem hi)))
            by_cases hfa : f a = 0
            · simp [hfa]; exact zpow_nonneg (Nat.cast_nonneg p) _
            · rw [Padic.norm_eq_zpow_neg_valuation hfa]
              have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
              rw [zpow_le_zpow_iff_right₀ hp1]
              have := hT a (Finset.mem_insert_self a T) hfa; omega
        exact haux (s.erase i0) fun i hi => hdom i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [Padic.norm_eq_zpow_neg_valuation hrest] at hnorm_le
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have := (zpow_le_zpow_iff_right₀ hp1).1 hnorm_le
      omega
    have hlt : (f i0).valuation < rest.valuation := by omega
    exact ⟨padic_add_ne_zero_of_val_lt hf0 hrest hlt,
      padic_valuation_add_of_val_lt hf0 hrest hlt,
      padicAC_add_of_val_ge hm hf0 hrest hrest_val⟩

/-- Constant-ball lemma on `ℤ_[p]`: if `g ∈ ℤ_[p][X]` and `v(g(u_0)) + m ≤ k` while
    `‖u - u_0‖ ≤ p^{-k}`, then `g(u)` has the same valuation and `ac_m` as `g(u_0)`. -/
theorem padic_const_ball (g : Polynomial ℤ_[p]) (u0 u : ℤ_[p]) {k m : ℕ} (hm : 1 ≤ m)
    (hdist : ‖u - u0‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (hg0_ne : ((g.eval u0 : ℤ_[p]) : ℚ_[p]) ≠ 0)
    (hg0_lt : ((g.eval u0 : ℤ_[p]) : ℚ_[p]).valuation + m ≤ k) :
    ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
    ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation = ((g.eval u0 : ℤ_[p]) : ℚ_[p]).valuation ∧
    padicAC p m ((g.eval u : ℤ_[p]) : ℚ_[p]) = padicAC p m ((g.eval u0 : ℤ_[p]) : ℚ_[p]) := by
  have hdiff_norm : ‖((g.eval u : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    have h1 : ‖g.eval u - g.eval u0‖ ≤ ‖u - u0‖ := by
      have := padic_polynomial_dist g u u0
      rwa [Polynomial.aeval_def, Polynomial.aeval_def] at this
    exact le_trans h1 hdist
  have hsplit : ((g.eval u : ℤ_[p]) : ℚ_[p]) =
      ((g.eval u0 : ℤ_[p]) : ℚ_[p]) + (((g.eval u : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p])) := by ring
  rw [hsplit]
  by_cases hd0 : ((g.eval u : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p]) = 0
  · rw [hd0, add_zero]; exact ⟨hg0_ne, rfl, rfl⟩
  · have hd_val : ((g.eval u0 : ℤ_[p]) : ℚ_[p]).valuation + m ≤
        (((g.eval u : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p])).valuation := by
      rw [Padic.norm_eq_zpow_neg_valuation hd0] at hdiff_norm
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have := (zpow_le_zpow_iff_right₀ hp1).1 hdiff_norm
      omega
    have hlt : ((g.eval u0 : ℤ_[p]) : ℚ_[p]).valuation <
        (((g.eval u : ℤ_[p]) : ℚ_[p]) - ((g.eval u0 : ℤ_[p]) : ℚ_[p])).valuation := by omega
    exact ⟨padic_add_ne_zero_of_val_lt hg0_ne hd0 hlt,
      padic_valuation_add_of_val_lt hg0_ne hd0 hlt,
      padicAC_add_of_val_ge hm hg0_ne hd0 hd_val⟩

/-- Hensel ball lemma on `ℤ_[p]`: if `g ∈ ℤ_[p][X]`, `u_0 ∈ ℤ_[p]`, `v(g'(u_0)) ≤ C`, and
    `v(g(u_0)) ≥ 2 * C + m` (with `m ≥ 1`), then `g` has a UNIQUE root `α ∈ ℤ_[p]` with
    `‖α - u_0‖ ≤ p^{-(C + m)}`, and for EVERY `u ∈ ℤ_[p]` with `‖u - u_0‖ ≤ p^{-(2 * C + m)}`:
    `g(u) = 0 ↔ u = α`, and if `u ≠ α` then `v(g(u)) = v(g'(u_0)) + v(u - α)` and
    `ac_m(g(u)) = ac_m(g'(u_0)) * ac_m(u - α)`! -/
theorem padic_hensel_ball (g : Polynomial ℤ_[p]) (u0 : ℤ_[p]) {C m : ℕ} (hm : 1 ≤ m)
    (hd_ne : ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]) ≠ 0)
    (hd_le : ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]).valuation ≤ C)
    (hg0_ge : ((g.eval u0 : ℤ_[p]) : ℚ_[p]) = 0 ∨ (2 * C + m : ℤ) ≤ ((g.eval u0 : ℤ_[p]) : ℚ_[p]).valuation) :
    ∃ α : ℤ_[p],
      g.eval α = 0 ∧
      ‖α - u0‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) ∧
      (∀ z : ℤ_[p], g.eval z = 0 → ‖z - u0‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) → z = α) ∧
      (∀ u : ℤ_[p], ‖u - u0‖ ≤ (p : ℝ) ^ (-((2 * C + m : ℕ) : ℤ)) →
        (g.eval u = 0 ↔ u = α) ∧
        (u ≠ α →
          ((g.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
          ((g.eval u : ℤ_[p]) : ℚ_[p]).valuation =
            ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]).valuation + ((u - α : ℤ_[p]) : ℚ_[p]).valuation ∧
          padicAC p m ((g.eval u : ℤ_[p]) : ℚ_[p]) =
            padicAC p m ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]) * padicAC p m ((u - α : ℤ_[p]) : ℚ_[p]))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm_d : ‖g.derivative.eval u0‖ = (p : ℝ) ^ (-((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]).valuation) :=
    Padic.norm_eq_zpow_neg_valuation hd_ne
  have hnorm_d_ge : (p : ℝ) ^ (-(C : ℤ)) ≤ ‖g.derivative.eval u0‖ := by
    rw [hnorm_d, zpow_le_zpow_iff_right₀ hp1]; omega
  have hnorm_g0 : ‖g.eval u0‖ ≤ (p : ℝ) ^ (-((2 * C + m : ℕ) : ℤ)) := by
    rcases hg0_ge with h0 | hge
    · have : g.eval u0 = 0 := Subtype.ext h0
      rw [this, norm_zero]; exact zpow_nonneg (Nat.cast_nonneg p) _
    · have hne : ((g.eval u0 : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro h0; simp [h0] at hge; omega
      change ‖((g.eval u0 : ℤ_[p]) : ℚ_[p])‖ ≤ _
      rw [Padic.norm_eq_zpow_neg_valuation hne, zpow_le_zpow_iff_right₀ hp1]
      push_cast; omega
  have haeval : ∀ (f : Polynomial ℤ_[p]) (x : ℤ_[p]), f.aeval x = f.eval x := fun f x => by
    rw [Polynomial.aeval_def]; exact Polynomial.eval₂_id
  have hhensel_cond : ‖g.aeval u0‖ < ‖g.derivative.aeval u0‖ ^ 2 := by
    rw [haeval, haeval]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (-(C : ℤ)) := zpow_nonneg (Nat.cast_nonneg p) _
    calc ‖g.eval u0‖
        ≤ (p : ℝ) ^ (-((2 * C + m : ℕ) : ℤ)) := hnorm_g0
      _ < (p : ℝ) ^ (-(2 * (C : ℤ))) := by
          rw [zpow_lt_zpow_iff_right₀ hp1]; push_cast; omega
      _ = ((p : ℝ) ^ (-(C : ℤ))) ^ 2 := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      _ ≤ ‖g.derivative.eval u0‖ ^ 2 := by gcongr
  obtain ⟨α, hα_root, hα_lt, hα_deriv, hα_uniq⟩ := hensels_lemma hhensel_cond
  simp only [haeval] at hα_root hα_lt hα_deriv hα_uniq
  have hα_dist : ‖α - u0‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := by
    by_cases hα0 : α = u0
    · rw [hα0, sub_self, norm_zero]; exact zpow_nonneg (Nat.cast_nonneg p) _
    · have htaylor : ∃ q : ℤ_[p], g.eval α - g.eval u0 = g.derivative.eval u0 * (α - u0) + (α - u0) ^ 2 * q :=
        poly_eval_sub_eq_mul_add_sq_mul g α u0
      obtain ⟨q, hq⟩ := htaylor
      rw [hα_root, zero_sub] at hq
      have hterm2_lt : ‖(α - u0) ^ 2 * q‖ < ‖g.derivative.eval u0 * (α - u0)‖ := by
        rw [norm_mul, norm_pow, norm_mul, sq]
        have hpos : 0 < ‖α - u0‖ := norm_pos_iff.2 (sub_ne_zero.2 hα0)
        calc ‖α - u0‖ * ‖α - u0‖ * ‖q‖
            ≤ ‖α - u0‖ * ‖α - u0‖ * 1 := by gcongr; exact PadicInt.norm_le_one q
          _ = ‖α - u0‖ * ‖α - u0‖ := mul_one _
          _ < ‖g.derivative.eval u0‖ * ‖α - u0‖ := by gcongr
      have hnorm_eq : ‖g.eval u0‖ = ‖g.derivative.eval u0‖ * ‖α - u0‖ := by
        have h1 : ‖-g.eval u0‖ = ‖g.derivative.eval u0 * (α - u0)‖ := by
          rw [hq]
          apply le_antisymm
          · exact le_trans (PadicInt.nonarchimedean _ _) (max_le (le_refl _) (le_of_lt hterm2_lt))
          · have h2 := PadicInt.nonarchimedean
              (g.derivative.eval u0 * (α - u0) + (α - u0) ^ 2 * q) (-((α - u0) ^ 2 * q))
            rw [add_neg_cancel_right, norm_neg] at h2
            rcases le_max_iff.1 h2 with h | h
            · exact h
            · exact absurd h (not_le_of_gt hterm2_lt)
        rw [norm_neg, norm_mul] at h1; exact h1
      have hd_pos : 0 < (p : ℝ) ^ (-(C : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      have hmul : (p : ℝ) ^ (-(C : ℤ)) * ‖α - u0‖ ≤ (p : ℝ) ^ (-((2 * C + m : ℕ) : ℤ)) :=
        le_trans (mul_le_mul_of_nonneg_right hnorm_d_ge (norm_nonneg _)) (hnorm_eq ▸ hnorm_g0)
      have hpow_eq : (p : ℝ) ^ (-((2 * C + m : ℕ) : ℤ)) = (p : ℝ) ^ (-(C : ℤ)) * (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]; congr 1; push_cast; ring
      rw [hpow_eq] at hmul
      exact le_of_mul_le_mul_left hmul hd_pos
  refine ⟨α, hα_root, hα_dist, ?_, ?_⟩
  · intro z hz hdist
    have hlt_d : ‖z - u0‖ < ‖g.derivative.eval u0‖ := calc
      ‖z - u0‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := hdist
      _ < (p : ℝ) ^ (-(C : ℤ)) := by rw [zpow_lt_zpow_iff_right₀ hp1]; push_cast; omega
      _ ≤ ‖g.derivative.eval u0‖ := hnorm_d_ge
    exact hα_uniq z hz hlt_d
  · intro u hu_dist
    have huα_dist : ‖u - α‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := by
      have h1 : u - α = (u - u0) - (α - u0) := by ring
      rw [h1, sub_eq_add_neg]
      refine le_trans (PadicInt.nonarchimedean _ _) (max_le ?_ (by rw [norm_neg]; exact hα_dist))
      refine le_trans hu_dist ?_
      rw [zpow_le_zpow_iff_right₀ hp1]; push_cast; omega
    have hderiv_const : ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
        ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]).valuation = ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]).valuation ∧
        padicAC p m ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) = padicAC p m ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]) :=
      padic_const_ball g.derivative u0 α hm hα_dist hd_ne (by push_cast; omega)
    constructor
    · constructor
      · intro hgu
        have hlt_d : ‖u - u0‖ < ‖g.derivative.eval u0‖ := calc
          ‖u - u0‖ ≤ (p : ℝ) ^ (-((2 * C + m : ℕ) : ℤ)) := hu_dist
          _ < (p : ℝ) ^ (-(C : ℤ)) := by rw [zpow_lt_zpow_iff_right₀ hp1]; push_cast; omega
          _ ≤ ‖g.derivative.eval u0‖ := hnorm_d_ge
        exact hα_uniq u hgu hlt_d
      · rintro rfl; exact hα_root
    · intro hne
      have htaylor : ∃ q : ℤ_[p], g.eval u - g.eval α = g.derivative.eval α * (u - α) + (u - α) ^ 2 * q :=
        poly_eval_sub_eq_mul_add_sq_mul g u α
      obtain ⟨q, hq⟩ := htaylor
      rw [hα_root, sub_zero] at hq
      have hcast : ((g.eval u : ℤ_[p]) : ℚ_[p]) =
          ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p]) +
          (((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p])) := by
        have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hq
        simpa using this
      rw [hcast]
      have huα_ne : ((u - α : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro h0; exact hne (sub_eq_zero.1 (Subtype.ext h0))
      have hlin_ne : ((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
        mul_ne_zero hderiv_const.1 huα_ne
      have hlin_val : (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])).valuation =
          ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]).valuation + ((u - α : ℤ_[p]) : ℚ_[p]).valuation := by
        rw [Padic.valuation_mul hderiv_const.1 huα_ne, hderiv_const.2.1]
      have hlin_ac : padicAC p m (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])) =
          padicAC p m ((g.derivative.eval u0 : ℤ_[p]) : ℚ_[p]) * padicAC p m ((u - α : ℤ_[p]) : ℚ_[p]) := by
        rw [padicAC_mul m hderiv_const.1 huα_ne, hderiv_const.2.2]
      by_cases hq0 : ((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p]) = 0
      · rw [hq0, add_zero]; exact ⟨hlin_ne, hlin_val, hlin_ac⟩
      · have hq_ne : ((q : ℤ_[p]) : ℚ_[p]) ≠ 0 := fun h0 => hq0 (by simp [h0])
        have hq_val_nonneg : 0 ≤ ((q : ℤ_[p]) : ℚ_[p]).valuation := by
          have h1 : ‖((q : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using PadicInt.norm_le_one q
          rw [Padic.norm_eq_zpow_neg_valuation hq_ne, zpow_le_zpow_iff_right₀ hp1] at h1; omega
        have huα_val_ge : (C + m : ℤ) ≤ ((u - α : ℤ_[p]) : ℚ_[p]).valuation := by
          have h1 : ‖((u - α : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((C + m : ℕ) : ℤ)) := huα_dist
          rw [Padic.norm_eq_zpow_neg_valuation huα_ne, zpow_le_zpow_iff_right₀ hp1] at h1
          have h1' : ((C + m : ℕ) : ℤ) ≤ ((u - α : ℤ_[p]) : ℚ_[p]).valuation := by omega
          exact_mod_cast h1'
        have hquad_val : (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])).valuation + m ≤
            (((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p])).valuation := by
          rw [hlin_val, Padic.valuation_mul (pow_ne_zero 2 huα_ne) hq_ne, sq,
              Padic.valuation_mul huα_ne huα_ne]
          omega
        have hlt : (((g.derivative.eval α : ℤ_[p]) : ℚ_[p]) * ((u - α : ℤ_[p]) : ℚ_[p])).valuation <
            (((u - α : ℤ_[p]) : ℚ_[p]) ^ 2 * ((q : ℤ_[p]) : ℚ_[p])).valuation := by omega
        exact ⟨padic_add_ne_zero_of_val_lt hlin_ne hq0 hlt,
          (padic_valuation_add_of_val_lt hlin_ne hq0 hlt).trans hlin_val,
          (padicAC_add_of_val_ge hm hlin_ne hq0 hquad_val).trans hlin_ac⟩

/-- Computable `p`-adic valuation of a natural number `n` (structural on `fuel`). -/
def padicValNatAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if p ≤ 1 || n == 0 || n % p != 0 then 0
    else 1 + padicValNatAux p fuel (n / p)

/-- Computable upper bound `max_{1 ≤ j ≤ D} v_p(j)`. -/
def maxPadicValComp (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => max (padicValNatAux p (d + 1) (d + 1)) (maxPadicValComp p d)

theorem padic_valuation_natCast_of_not_dvd {n : ℕ} (hnd : ¬ p ∣ n) :
    ((n : ℚ_[p])).valuation = 0 := by
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := fun h => hnd (h ▸ dvd_zero p)
  have hne : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hle1 : ‖(n : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (n : ℤ_[p])
  have hge1 : (1 : ℝ) ≤ ‖(n : ℚ_[p])‖ := by
    by_contra hlt
    push Not at hlt
    have hker : PadicInt.toZModPow 1 (n : ℤ_[p]) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      have hval_pos : 0 < (n : ℚ_[p]).valuation := by
        rw [Padic.norm_eq_zpow_neg_valuation hne] at hlt
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have h1 : (p : ℝ) ^ (-(n : ℚ_[p]).valuation) < (p : ℝ) ^ (0 : ℤ) := by simpa using hlt
        rw [zpow_lt_zpow_iff_right₀ hp1] at h1; omega
      have hnorm_le : ‖(n : ℚ_[p]) * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Padic.norm_eq_zpow_neg_valuation hne, Padic.norm_p]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have h1 : (p : ℝ) ^ (-(n : ℚ_[p]).valuation) * ((p : ℝ)⁻¹)⁻¹ =
            (p : ℝ) ^ (1 - (n : ℚ_[p]).valuation) := by
          rw [inv_inv, ← zpow_add_one₀ (by exact_mod_cast hp.ne_zero)]; congr 1; ring
        rw [h1]
        have hle0 : (p : ℝ) ^ (1 - (n : ℚ_[p]).valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by
          rw [zpow_le_zpow_iff_right₀ hp1]; omega
        simpa using hle0
      refine ⟨⟨(n : ℚ_[p]) * (p : ℚ_[p])⁻¹, hnorm_le⟩, Subtype.ext ?_⟩
      change (n : ℚ_[p]) = (p : ℚ_[p]) ^ 1 * ((n : ℚ_[p]) * (p : ℚ_[p])⁻¹)
      rw [pow_one, mul_comm (p : ℚ_[p]), mul_assoc, inv_mul_cancel₀ padic_p_ne_zero, mul_one]
    have hmod : ((n : ℕ) : ZMod (p ^ 1)) = 0 := by
      simpa using hker
    rw [pow_one, ZMod.natCast_eq_zero_iff] at hmod
    exact hnd hmod
  have hnorm1 : ‖(n : ℚ_[p])‖ = 1 := le_antisymm hle1 hge1
  rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h1 : (p : ℝ) ^ (-(n : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ) := by simpa using hnorm1
  have h2 := (zpow_right_strictMono₀ hp1).injective h1
  omega

theorem padicValNatAux_eq (fuel n : ℕ) (hn : 0 < n) (hle : n ≤ fuel) :
    ((n : ℚ_[p])).valuation = (padicValNatAux p fuel n : ℤ) := by
  have hp : p.Prime := Fact.out
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold padicValNatAux
    have hp1 : ¬ (p ≤ 1) := by have := hp.two_le; omega
    have hn0 : (n == 0) = false := by simp [Nat.ne_of_gt hn]
    simp only [hp1, hn0, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
    split_ifs with hmod
    · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have hmul : (n : ℚ_[p]) = (p : ℚ_[p]) * ((n / p : ℕ) : ℚ_[p]) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hmul, Padic.valuation_mul padic_p_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt hdiv_pos)),
        Padic.valuation_p, ih (n / p) hdiv_pos (by omega)]
      push_cast; ring
    · have hnd : ¬ p ∣ n := fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)
      exact padic_valuation_natCast_of_not_dvd hnd

theorem padic_valuation_natCast_le_maxPadicValComp {D k : ℕ} (hk0 : 1 ≤ k) (hkD : k ≤ D) :
    ((k : ℚ_[p])).valuation ≤ (maxPadicValComp p D : ℤ) := by
  induction D with
  | zero => omega
  | succ D ih =>
    unfold maxPadicValComp
    by_cases h : k = D + 1
    · subst h
      rw [padicValNatAux_eq (D + 1) (D + 1) (Nat.succ_pos D) (le_refl _)]
      exact_mod_cast le_max_left _ _
    · have := ih (by omega)
      exact le_trans this (by exact_mod_cast le_max_right _ _)

/-- Rescaled polynomial `g(U) = ∑_{k=0}^{f.length - 1} (p^{-M} * f^{[k]}(c) * p^{k*γ}) * U^k`
    in `ℤ_[p][U]` and the derivative valuation bound `v(g'(u)) ≤ maxPadicValComp p f.length`. -/
noncomputable def rescaledPoly (f : PUPoly) (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ M : ℤ)
    (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
      M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * γ) : Polynomial ℤ_[p] :=
  ∑ k ∈ (Finset.range f.length).attach,
    Polynomial.C ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k.1 f) c ρ * (p : ℚ_[p]) ^ ((k.1 : ℤ) * γ), by
      have hp : p.Prime := Fact.out
      show ‖(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k.1 f) c ρ * (p : ℚ_[p]) ^ ((k.1 : ℤ) * γ)‖ ≤ 1
      by_cases h0 : uEval (uHasseDeriv k.1 f) c ρ = 0
      · simp [h0]
      · have hk := (hge k.1 (Finset.mem_range.1 k.2)).resolve_left h0
        have hne : (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k.1 f) c ρ * (p : ℚ_[p]) ^ ((k.1 : ℤ) * γ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
            (zpow_ne_zero _ padic_p_ne_zero)
        rw [Padic.norm_eq_zpow_neg_valuation hne]
        rw [Padic.valuation_mul (mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) h0)
              (zpow_ne_zero _ padic_p_ne_zero),
            Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) h0,
            padic_valuation_p_zpow, padic_valuation_p_zpow]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hle0 : (p : ℝ) ^ (-(-M + (uEval (uHasseDeriv k.1 f) c ρ).valuation + (k.1 : ℤ) * γ)) ≤
            (p : ℝ) ^ (0 : ℤ) := by
          rw [zpow_le_zpow_iff_right₀ hp1]; omega
        simpa using hle0⟩ * Polynomial.X ^ k.1

theorem rescaledPoly_eval (f : PUPoly) (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ M : ℤ)
    (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
      M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * γ) (u : ℤ_[p]) :
    (((rescaledPoly f c ρ γ M hge).eval u : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ (-M) * uEval f (c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ρ := by
  rw [uEval_taylor]
  unfold rescaledPoly
  change (algebraMap ℤ_[p] ℚ_[p]) ((Polynomial.evalRingHom u) _) = _
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_attach (Finset.range f.length)]
  apply Finset.sum_congr rfl
  intro k _
  set ak : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k.1 f) c ρ * (p : ℚ_[p]) ^ ((k.1 : ℤ) * γ), _⟩
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
  change (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k.1 f) c ρ * (p : ℚ_[p]) ^ ((k.1 : ℤ) * γ) *
      (u : ℚ_[p]) ^ k.1 = _
  rw [mul_pow, ← zpow_natCast ((p : ℚ_[p]) ^ γ), ← zpow_mul]
  have hcomm : γ * (k.1 : ℤ) = (k.1 : ℤ) * γ := mul_comm _ _
  rw [hcomm]; ring

theorem rescaledPoly_deriv_eval (f : PUPoly) (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ M : ℤ)
    (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
      M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * γ) (u : ℤ_[p]) :
    (((rescaledPoly f c ρ γ M hge).derivative.eval u : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ (γ - M) * uEval (uDeriv f) (c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ρ := by
  haveI : Infinite ℚ_[p] := Infinite.of_injective Nat.cast Nat.cast_injective
  have hderiv_taylor : ∀ t : ℚ_[p],
      uEval (uDeriv f) (c + t) ρ =
        ∑ k ∈ Finset.range f.length, (k : ℚ_[p]) * uEval (uHasseDeriv k f) c ρ * t ^ (k - 1) := by
    intro t
    have hpoly : (uToPoly f ρ).comp (Polynomial.C c + Polynomial.X) =
        ∑ k ∈ Finset.range f.length, Polynomial.C (uEval (uHasseDeriv k f) c ρ) * Polynomial.X ^ k := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        uToPoly_eval, uEval_taylor]
      change _ = (Polynomial.evalRingHom z) _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hder := congrArg Polynomial.derivative hpoly
    have hlhs : ((uToPoly f ρ).comp (Polynomial.C c + Polynomial.X)).derivative.eval t =
        uEval (uDeriv f) (c + t) ρ := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_add, one_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, uEval_deriv]
    rw [← hlhs, hder, Polynomial.derivative_sum]
    change (Polynomial.evalRingHom t) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coe_evalRingHom, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [hderiv_taylor]
  unfold rescaledPoly
  rw [Polynomial.derivative_sum]
  change (algebraMap ℤ_[p] ℚ_[p]) ((Polynomial.evalRingHom u) _) = _
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_attach (Finset.range f.length)]
  apply Finset.sum_congr rfl
  intro k _
  set ak : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv k.1 f) c ρ * (p : ℚ_[p]) ^ ((k.1 : ℤ) * γ), _⟩
  change (algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.evalRingHom u) (Polynomial.derivative (Polynomial.C ak * Polynomial.X ^ k.1))) = _
  rw [Polynomial.coe_evalRingHom, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_mul, map_natCast, map_pow]
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => simp
  | succ k =>
    change (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv (k + 1) f) c ρ *
        (p : ℚ_[p]) ^ (((k + 1 : ℕ) : ℤ) * γ) * (((k + 1 : ℕ) : ℚ_[p]) * (u : ℚ_[p]) ^ k) = _
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_pow, ← zpow_natCast ((p : ℚ_[p]) ^ γ), ← zpow_mul]
    have hpne : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
    have hpow : (p : ℚ_[p]) ^ (γ - M) * (p : ℚ_[p]) ^ (γ * (k : ℤ)) =
        (p : ℚ_[p]) ^ (-M) * (p : ℚ_[p]) ^ (((k : ℤ) + 1) * γ) := by
      rw [← zpow_add₀ hpne, ← zpow_add₀ hpne]; congr 1; ring
    calc (p : ℚ_[p]) ^ (-M) * uEval (uHasseDeriv (k + 1) f) c ρ *
            (p : ℚ_[p]) ^ (((k : ℤ) + 1) * γ) * (((k : ℚ_[p]) + 1) * (u : ℚ_[p]) ^ k)
        = ((p : ℚ_[p]) ^ (-M) * (p : ℚ_[p]) ^ (((k : ℤ) + 1) * γ)) *
            (((k : ℚ_[p]) + 1) * uEval (uHasseDeriv (k + 1) f) c ρ * (u : ℚ_[p]) ^ k) := by ring
      _ = ((p : ℚ_[p]) ^ (γ - M) * (p : ℚ_[p]) ^ (γ * (k : ℤ))) *
            (((k : ℚ_[p]) + 1) * uEval (uHasseDeriv (k + 1) f) c ρ * (u : ℚ_[p]) ^ k) := by rw [hpow]
      _ = (p : ℚ_[p]) ^ (γ - M) *
            (((k : ℚ_[p]) + 1) * uEval (uHasseDeriv (k + 1) f) c ρ *
              ((p : ℚ_[p]) ^ (γ * (k : ℤ)) * (u : ℚ_[p]) ^ k)) := by ring

/-- Key derivative valuation bound on a rescaled polynomial: if `uEval (uDeriv f) (c + t) ρ ≠ 0`
    and its valuation is at most the valuation of `k2 * f^{[k2]}(c) * t^{k2 - 1}` where `1 ≤ k2 < f.length`
    achieves `v(f^{[k2]}(c)) + k2 * γ = M`, then `v(g'(u)) ≤ maxPadicValComp p f.length`! -/
theorem rescaledPoly_deriv_val_bound (f : PUPoly) (c : ℚ_[p]) (ρ : ℕ → ℚ_[p]) (γ M : ℤ)
    (hge : ∀ k < f.length, uEval (uHasseDeriv k f) c ρ = 0 ∨
      M ≤ (uEval (uHasseDeriv k f) c ρ).valuation + k * γ)
    (u : ℤ_[p]) (hu_ne : (u : ℚ_[p]) ≠ 0) (hu_val : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0)
    (hd_ne : uEval (uDeriv f) (c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ρ ≠ 0)
    {k2 : ℕ} (hk2_pos : 1 ≤ k2) (hk2_lt : k2 < f.length)
    (ha_ne : uEval (uHasseDeriv k2 f) c ρ ≠ 0)
    (ha_min : (uEval (uHasseDeriv k2 f) c ρ).valuation + k2 * γ = M)
    (hd_le : (uEval (uDeriv f) (c + (p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ρ).valuation ≤
      ((k2 : ℚ_[p]) * uEval (uHasseDeriv k2 f) c ρ *
        ((p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ^ (k2 - 1)).valuation) :
    (((rescaledPoly f c ρ γ M hge).derivative.eval u : ℤ_[p]) : ℚ_[p]) ≠ 0 ∧
    (((rescaledPoly f c ρ γ M hge).derivative.eval u : ℤ_[p]) : ℚ_[p]).valuation ≤
      (maxPadicValComp p f.length : ℤ) := by
  rw [rescaledPoly_deriv_eval]
  have hpne : (p : ℚ_[p]) ^ (γ - M) ≠ 0 := zpow_ne_zero _ padic_p_ne_zero
  refine ⟨mul_ne_zero hpne hd_ne, ?_⟩
  rw [Padic.valuation_mul hpne hd_ne, padic_valuation_p_zpow]
  have ht_ne : (p : ℚ_[p]) ^ γ * (u : ℚ_[p]) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) hu_ne
  have ht_val : ((p : ℚ_[p]) ^ γ * (u : ℚ_[p])).valuation = γ := by
    rw [Padic.valuation_mul (zpow_ne_zero _ padic_p_ne_zero) hu_ne, padic_valuation_p_zpow,
      hu_val, add_zero]
  have hk2_ne : (k2 : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpow_val : (((p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ^ (k2 - 1)).valuation =
      ((k2 - 1 : ℕ) : ℤ) * γ := by
    induction (k2 - 1) with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Padic.valuation_mul (pow_ne_zero n ht_ne) ht_ne, ih, ht_val]
      push_cast; ring
  have hrhs : ((k2 : ℚ_[p]) * uEval (uHasseDeriv k2 f) c ρ *
        ((p : ℚ_[p]) ^ γ * (u : ℚ_[p])) ^ (k2 - 1)).valuation =
      (k2 : ℚ_[p]).valuation + (uEval (uHasseDeriv k2 f) c ρ).valuation +
        ((k2 - 1 : ℕ) : ℤ) * γ := by
    rw [Padic.valuation_mul (mul_ne_zero hk2_ne ha_ne) (pow_ne_zero _ ht_ne),
      Padic.valuation_mul hk2_ne ha_ne, hpow_val]
  have hk2_val : (k2 : ℚ_[p]).valuation ≤ (maxPadicValComp p f.length : ℤ) :=
    padic_valuation_natCast_le_maxPadicValComp hk2_pos (le_of_lt hk2_lt)
  have hsub : ((k2 - 1 : ℕ) : ℤ) = (k2 : ℤ) - 1 := by omega
  rw [hrhs, hsub] at hd_le
  linarith

end HenselBalls

end FODecide.Padic
