/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.LinearQE
public import EvenWrong.Tactics.SetDecisionProcedure

/-!
# Algebraically closed fields

Quantifier elimination for algebraically closed fields of characteristic `p`. Formulas have atoms
`P = 0` for polynomials `P` with integer coefficients in de Bruijn-indexed variables. To eliminate
`∃ x_0` from a conjunction `f₁ = 0 ∧ … ∧ fₖ = 0 ∧ q ≠ 0` of polynomials in `x_0` whose
coefficients are polynomials in the other variables:

* a polynomial of length at most one in `x_0` is an atom in the other variables;
* otherwise, for the shortest `f`, split on whether its leading coefficient `a` vanishes: if it
  does, drop it from `f`; if not, replace every other `g` by the pseudo-remainder of `g` by `f`,
  which has the same zeros where `f` vanishes;
* with no equations left, `∃ x, q(x) ≠ 0` iff some coefficient of `q` is nonzero (the field is
  infinite);
* with one equation `f = 0` of degree `n ≥ 1` with `a ≠ 0` left, `∃ x, f(x) = 0 ∧ q(x) ≠ 0` iff
  `f ∤ q ^ n` (the field is algebraically closed), iff the pseudo-remainder of `q ^ n` by `f` is
  nonzero.

A general existential formula is first put in disjunctive normal form.
-/

@[expose] public section

namespace FODecide.ACF

open FirstOrder FirstOrder.Language Structure Polynomial FODecide.LinearQE

universe u

/-! ### Multivariate polynomials -/

/-- A monomial `c * ∏ x_i ^ e[i]`. -/
abbrev Mon := ℤ × List ℕ

/-- A polynomial, as a list of monomials. -/
abbrev Poly := List Mon

variable {K : Type*}

section Ring

variable [CommRing K]

/-- `∏ ρ i ^ e[i]`. -/
def prodE : List ℕ → (ℕ → K) → K
  | [], _ => 1
  | k :: e, ρ => ρ 0 ^ k * prodE e fun i => ρ (i + 1)

/-- Pointwise sum of exponent vectors. -/
def addE : List ℕ → List ℕ → List ℕ
  | [], f => f
  | k :: e, [] => k :: e
  | k :: e, j :: f => (k + j) :: addE e f

theorem prodE_addE (e f : List ℕ) (ρ : ℕ → K) :
    prodE (addE e f) ρ = prodE e ρ * prodE f ρ := by
  induction e generalizing f ρ with
  | nil => simp [addE, prodE]
  | cons k e ih =>
    cases f with
    | nil => simp [addE, prodE]
    | cons j f => simp only [addE, prodE, ih, pow_add]; ring

namespace Poly

/-- The value of a polynomial. -/
def eval (P : Poly) (ρ : ℕ → K) : K := (P.map fun m => (m.1 : K) * prodE m.2 ρ).sum

/-- Sum. -/
def add (P Q : Poly) : Poly := P ++ Q

/-- Negation. -/
def neg (P : Poly) : Poly := P.map fun m => (-m.1, m.2)

/-- Product. -/
def mul (P Q : Poly) : Poly := P.flatMap fun m => Q.map fun n => (m.1 * n.1, addE m.2 n.2)

/-- A constant. -/
def const (c : ℤ) : Poly := [(c, [])]

/-- The variable `x_i`. -/
def var (i : ℕ) : Poly := [(1, List.replicate i 0 ++ [1])]

@[simp] theorem eval_nil (ρ : ℕ → K) : eval ([] : Poly) ρ = 0 := rfl

@[simp] theorem eval_add (P Q : Poly) (ρ : ℕ → K) : (P.add Q).eval ρ = P.eval ρ + Q.eval ρ := by
  simp [add, eval]

@[simp] theorem eval_neg (P : Poly) (ρ : ℕ → K) : P.neg.eval ρ = -P.eval ρ := by
  simp only [neg, eval, List.map_map]
  induction P with
  | nil => simp
  | cons m P ih => simp [ih]; ring

theorem sum_map_mon (m : Mon) (Q : Poly) (ρ : ℕ → K) :
    (Q.map fun n => ((m.1 * n.1 : ℤ) : K) * prodE (addE m.2 n.2) ρ).sum =
      (m.1 * prodE m.2 ρ) * (Q.map fun n => (n.1 : K) * prodE n.2 ρ).sum := by
  induction Q with
  | nil => simp
  | cons n Q ih => rw [List.map_cons, List.sum_cons, ih, prodE_addE]; simp only [List.map_cons,
      List.sum_cons]; push_cast; ring

@[simp] theorem eval_mul (P Q : Poly) (ρ : ℕ → K) : (P.mul Q).eval ρ = P.eval ρ * Q.eval ρ := by
  induction P with
  | nil => simp [mul, eval]
  | cons m P ih =>
    simp only [mul, eval, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul]
    congr 1
    exact sum_map_mon m Q ρ

@[simp] theorem eval_const (c : ℤ) (ρ : ℕ → K) : (const c).eval ρ = c := by
  simp [const, eval, prodE]

@[simp] theorem eval_var (i : ℕ) (ρ : ℕ → K) : (var i).eval ρ = ρ i := by
  simp only [var, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_mul, add_zero]
  induction i generalizing ρ with
  | zero => simp [prodE]
  | succ i ih => simp [List.replicate_succ, prodE, ih]

/-- Drop trailing zero exponents. -/
def trimE : List ℕ → List ℕ
  | [] => []
  | k :: e => if k = 0 ∧ trimE e = [] then [] else k :: trimE e

theorem prodE_trimE (e : List ℕ) (ρ : ℕ → K) : prodE (trimE e) ρ = prodE e ρ := by
  induction e generalizing ρ with
  | nil => rfl
  | cons k e ih =>
    simp only [trimE]
    split_ifs with h
    · have := ih fun i => ρ (i + 1)
      rw [h.2] at this
      rw [h.1]
      simp only [prodE, pow_zero, one_mul] at this ⊢
      exact this
    · simp only [prodE, ih]

/-- Add a monomial to a polynomial, merging it with a monomial of the same exponents. -/
def insM (m : Mon) : Poly → Poly
  | [] => if m.1 = 0 then [] else [m]
  | n :: P => if n.2 = m.2 then (if n.1 + m.1 = 0 then P else (n.1 + m.1, n.2) :: P)
    else n :: insM m P

theorem eval_insM (m : Mon) (P : Poly) (ρ : ℕ → K) :
    eval (insM m P) ρ = (m.1 : K) * prodE m.2 ρ + eval P ρ := by
  induction P with
  | nil =>
    simp only [insM]
    split_ifs with h
    · simp [h]
    · simp [eval]
  | cons n P ih =>
    simp only [insM]
    split_ifs with h1 h2
    · simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [← h1]
      have : ((n.1 + m.1 : ℤ) : K) = 0 := by rw [h2]; simp
      push_cast at this
      linear_combination (-prodE n.2 ρ) * this
    · simp only [eval, List.map_cons, List.sum_cons, h1]
      push_cast
      ring
    · simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- A normal form: like monomials merged, zero coefficients and trailing zero exponents dropped. -/
def norm (P : Poly) : Poly := P.foldr (fun m acc => insM (m.1, trimE m.2) acc) []

@[simp] theorem eval_norm (P : Poly) (ρ : ℕ → K) : (norm P).eval ρ = P.eval ρ := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    simp only [norm, List.foldr_cons] at ih ⊢
    rw [eval_insM, ih, prodE_trimE]
    simp [eval]

theorem eval_cons_mon (c : ℤ) (k : ℕ) (e : List ℕ) (x : K) (ρ : ℕ → K) :
    eval [(c, k :: e)] (cons x ρ) = x ^ k * eval [(c, e)] ρ := by
  simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, prodE]
  change (c : K) * (x ^ k * prodE e ρ) = x ^ k * ((c : K) * prodE e ρ)
  ring

end Poly

/-! ### Polynomials in `x_0` with polynomial coefficients -/

/-- A polynomial in `x_0`: the coefficient of `x_0 ^ i` (a polynomial in the other variables,
shifted down) is the `i`-th entry. -/
abbrev UPoly := List Poly

namespace UPoly

/-- The polynomial over `K` with the other variables evaluated in `ρ`. -/
noncomputable def toP : UPoly → (ℕ → K) → K[X]
  | [], _ => 0
  | c :: u, ρ => C (c.eval ρ) + X * toP u ρ

/-- The value at `x_0 = x`. -/
def eval : UPoly → K → (ℕ → K) → K
  | [], _, _ => 0
  | c :: u, x, ρ => c.eval ρ + x * eval u x ρ

theorem eval_toP (u : UPoly) (x : K) (ρ : ℕ → K) : (toP u ρ).eval x = u.eval x ρ := by
  induction u with
  | nil => simp [toP, eval]
  | cons c u ih => simp [toP, eval, ih]

/-- Sum. -/
def add : UPoly → UPoly → UPoly
  | [], v => v
  | c :: u, [] => c :: u
  | c :: u, d :: v => c.add d :: add u v

/-- Multiplication by a coefficient. -/
def scale (c : Poly) (u : UPoly) : UPoly := u.map c.mul

/-- Negation. -/
def neg (u : UPoly) : UPoly := u.map Poly.neg

/-- Multiplication by `x_0 ^ k`. -/
def shift (k : ℕ) (u : UPoly) : UPoly := List.replicate k [] ++ u

/-- Product. -/
def mul : UPoly → UPoly → UPoly
  | [], _ => []
  | c :: u, v => add (scale c v) ([] :: mul u v)

/-- Power. -/
def pow (u : UPoly) : ℕ → UPoly
  | 0 => [Poly.const 1]
  | n + 1 => mul u (pow u n)

@[simp] theorem toP_add (u v : UPoly) (ρ : ℕ → K) : toP (add u v) ρ = toP u ρ + toP v ρ := by
  induction u generalizing v with
  | nil => simp [add, toP]
  | cons c u ih =>
    cases v with
    | nil => simp [add, toP]
    | cons d v => simp only [add, toP, ih, Poly.eval_add, C_add]; ring

@[simp] theorem toP_scale (c : Poly) (u : UPoly) (ρ : ℕ → K) :
    toP (scale c u) ρ = C (c.eval ρ) * toP u ρ := by
  induction u with
  | nil => simp [scale, toP]
  | cons d u ih =>
    simp only [scale, List.map_cons, toP, Poly.eval_mul, C_mul] at ih ⊢
    rw [ih]; ring

@[simp] theorem toP_neg (u : UPoly) (ρ : ℕ → K) : toP (neg u) ρ = -toP u ρ := by
  induction u with
  | nil => simp [neg, toP]
  | cons d u ih =>
    simp only [neg, List.map_cons, toP, Poly.eval_neg, C_neg] at ih ⊢
    rw [ih]; ring

@[simp] theorem toP_shift (k : ℕ) (u : UPoly) (ρ : ℕ → K) :
    toP (shift k u) ρ = X ^ k * toP u ρ := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    simp only [shift, List.replicate_succ, List.cons_append, toP, Poly.eval_nil, C_0,
      zero_add] at ih ⊢
    rw [ih]; ring

@[simp] theorem toP_mul (u v : UPoly) (ρ : ℕ → K) : toP (mul u v) ρ = toP u ρ * toP v ρ := by
  induction u with
  | nil => simp [mul, toP]
  | cons c u ih =>
    simp only [mul, toP_add, toP_scale, toP, Poly.eval_nil, C_0, zero_add, ih]
    ring

@[simp] theorem toP_pow (u : UPoly) (n : ℕ) (ρ : ℕ → K) : toP (pow u n) ρ = toP u ρ ^ n := by
  induction n with
  | zero => simp [pow, toP]
  | succ n ih => simp [pow, ih, pow_succ, mul_comm]

theorem toP_append_singleton (u : UPoly) (c : Poly) (ρ : ℕ → K) :
    toP (u ++ [c]) ρ = toP u ρ + C (c.eval ρ) * X ^ u.length := by
  induction u with
  | nil => simp [toP]
  | cons d u ih => simp only [List.cons_append, toP, ih, List.length_cons]; ring

theorem coeff_toP_of_le (u : UPoly) (ρ : ℕ → K) {i : ℕ} (hi : u.length ≤ i) :
    (toP u ρ).coeff i = 0 := by
  induction u generalizing i with
  | nil => simp [toP]
  | cons c u ih =>
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at hi; omega⟩
    simp only [toP, coeff_add, coeff_C, coeff_X_mul, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
    exact ih (by simpa using hi)

theorem degree_toP_lt (u : UPoly) (ρ : ℕ → K) : (toP u ρ).degree < u.length := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  exact coeff_toP_of_le u ρ (by exact_mod_cast hi)

/-- The last coefficient. -/
def lc (u : UPoly) : Poly := u.getLastD []

theorem toP_eq_dropLast (u : UPoly) (ρ : ℕ → K) :
    toP u ρ = toP u.dropLast ρ + C ((lc u).eval ρ) * X ^ (u.length - 1) := by
  rcases List.eq_nil_or_concat u with rfl | ⟨l, c, rfl⟩
  · simp [toP, lc]
  · simp only [List.concat_eq_append, List.dropLast_concat, toP_append_singleton, lc,
      List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.getD_some, List.length_append, List.length_singleton, Nat.add_sub_cancel]

theorem coeff_toP_lc (u : UPoly) (ρ : ℕ → K) :
    (toP u ρ).coeff (u.length - 1) = (lc u).eval ρ := by
  rw [toP_eq_dropLast u ρ, coeff_add, coeff_C_mul_X_pow, coeff_toP_of_le _ _ (by simp)]
  simp

/-- Length of a sum. -/
theorem length_add (u v : UPoly) : (add u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp [add]
  | cons c u ih =>
    cases v with
    | nil => simp [add]
    | cons d v => simp [add, ih, Nat.succ_max_succ]

end UPoly

open UPoly

/-! ### From polynomials to polynomials in `x_0` -/

/-- A monomial as a polynomial in `x_0`. -/
def monU : Mon → UPoly
  | (c, []) => [Poly.const c]
  | (c, k :: e) => shift k ([(c, e)] :: [])

/-- A polynomial as a polynomial in `x_0`. -/
def toU (P : Poly) : UPoly := P.foldr (fun m u => add (monU m) u) []

theorem eval_toU (P : Poly) (x : K) (ρ : ℕ → K) : (toU P).eval x ρ = Poly.eval P (cons x ρ) := by
  rw [← eval_toP]
  induction P with
  | nil => simp [toU, toP]
  | cons m P ih =>
    simp only [toU, List.foldr_cons] at ih ⊢
    rw [toP_add, Polynomial.eval_add, ih]
    have : Poly.eval (m :: P) (cons x ρ) = Poly.eval [m] (cons x ρ) + Poly.eval P (cons x ρ) := by
      simp [Poly.eval]
    rw [this]
    congr 1
    rcases m with ⟨c, _ | ⟨k, e⟩⟩
    · simp [monU, Poly.const, toP, Poly.eval, prodE]
    · simp only [monU, toP_shift, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Poly.eval_cons_mon, toP, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_zero,
        mul_zero, add_zero]

/-! ### Pseudo-division -/

/-- One step of pseudo-division of `f` by `g`: `lc g * f - lc f * x_0 ^ (len f - len g) * g`,
whose leading coefficient vanishes and is dropped. -/
def step (f g : UPoly) : UPoly :=
  (add (scale (lc g) f) (neg (scale (lc f) (shift (f.length - g.length) g)))).dropLast

/-- Pseudo-division with fuel. -/
def premAux : ℕ → UPoly → UPoly → UPoly
  | 0, f, _ => f
  | k + 1, f, g => if f.length < g.length then f else premAux k (step f g) g

/-- The pseudo-remainder of `f` by `g`. -/
def prem (f g : UPoly) : UPoly := premAux f.length f g

theorem step_spec {f g : UPoly} (hg : g ≠ []) (hfg : g.length ≤ f.length) (ρ : ℕ → K) :
    toP (step f g) ρ = C ((lc g).eval ρ) * toP f ρ -
      C ((lc f).eval ρ) * X ^ (f.length - g.length) * toP g ρ ∧
      (step f g).length = f.length - 1 := by
  have hg1 : 1 ≤ g.length := List.length_pos_iff.2 hg
  set H := add (scale (lc g) f) (neg (scale (lc f) (shift (f.length - g.length) g))) with hH
  have hlen : H.length = f.length := by
    simp only [hH, length_add, scale, neg, shift, List.length_map, List.length_append,
      List.length_replicate]
    omega
  have hP : toP H ρ = C ((lc g).eval ρ) * toP f ρ -
      C ((lc f).eval ρ) * X ^ (f.length - g.length) * toP g ρ := by
    simp only [hH, toP_add, toP_scale, toP_neg, toP_shift]; ring
  have hstep : step f g = H.dropLast := rfl
  refine ⟨?_, by rw [hstep, List.length_dropLast, hlen]⟩
  have hlc : (lc H).eval ρ = 0 := by
    rw [← coeff_toP_lc, hlen, hP, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', if_pos (by omega), show f.length - 1 - (f.length - g.length) =
        g.length - 1 by omega, coeff_toP_lc, coeff_toP_lc]
    ring
  rw [hstep, ← hP, toP_eq_dropLast H ρ, hlc]
  simp

theorem premAux_spec {g : UPoly} (hg : g ≠ []) (ρ : ℕ → K) (k : ℕ) (f : UPoly) :
    (∃ (j : ℕ) (S : K[X]), C ((lc g).eval ρ) ^ j * toP f ρ = S * toP g ρ + toP (premAux k f g) ρ)
      ∧ (f.length < g.length + k → (premAux k f g).length < g.length) := by
  induction k generalizing f with
  | zero => exact ⟨⟨0, 0, by simp [premAux]⟩, fun h => by simpa [premAux] using h⟩
  | succ k ih =>
    by_cases hfg : f.length < g.length
    · exact ⟨⟨0, 0, by simp [premAux, hfg]⟩, fun _ => by simp [premAux, hfg]⟩
    · have hs := step_spec hg (not_lt.1 hfg) ρ
      obtain ⟨⟨j, S, hj⟩, hl⟩ := ih (step f g)
      refine ⟨⟨j + 1, S + C ((lc g).eval ρ) ^ j * C ((lc f).eval ρ) *
        X ^ (f.length - g.length), ?_⟩, fun h => ?_⟩
      · simp only [premAux, hfg, ↓reduceIte]
        rw [hs.1] at hj
        linear_combination hj
      · simp only [premAux, hfg, ↓reduceIte]
        apply hl
        rw [hs.2]
        have h2 := not_lt.1 hfg
        have h3 : 0 < g.length := List.length_pos_iff.2 hg
        omega

theorem length_prem_lt {f g : UPoly} (hg : g ≠ []) : (prem f g).length < g.length := by
  have h1 : 0 < g.length := List.length_pos_iff.2 hg
  exact (premAux_spec (K := ℤ) hg (fun _ => 0) f.length f).2 (by omega)

end Ring

/-! ### Facts about polynomials over algebraically closed fields -/

section Field

open UPoly

variable [Field K]

theorem toP_eq_zero_iff (u : UPoly) (ρ : ℕ → K) : toP u ρ = 0 ↔ ∀ c ∈ u, c.eval ρ = 0 := by
  induction u with
  | nil => simp [toP]
  | cons c u ih =>
    simp only [toP, List.mem_cons, forall_eq_or_imp, ← ih]
    constructor
    · intro h
      have h0 : c.eval ρ = 0 := by
        have := congrArg (fun p : K[X] => p.coeff 0) h
        simpa using this
      refine ⟨h0, ?_⟩
      rw [h0, C_0, zero_add, mul_eq_zero] at h
      exact h.resolve_left X_ne_zero
    · rintro ⟨h0, h1⟩
      simp [h0, h1]

theorem natDegree_toP {u : UPoly} (ρ : ℕ → K) (hu : (lc u).eval ρ ≠ 0) :
    (toP u ρ).natDegree = u.length - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    apply coeff_toP_of_le
    omega
  · rwa [coeff_toP_lc]

/-- Divisibility by `g` is decided by the pseudo-remainder. -/
theorem dvd_iff_prem {f g : UPoly} (ρ : ℕ → K) (hg : (lc g).eval ρ ≠ 0) :
    toP g ρ ∣ toP f ρ ↔ toP (prem f g) ρ = 0 := by
  have hg' : g ≠ [] := by rintro rfl; simp [lc] at hg
  obtain ⟨⟨j, S, hj⟩, -⟩ := premAux_spec hg' ρ f.length f
  have hlen := length_prem_lt (f := f) hg'
  have hdeg : (toP (prem f g) ρ).degree < (toP g ρ).degree := by
    have h1 := degree_toP_lt (prem f g) ρ
    have hG : toP g ρ ≠ 0 := fun h => hg (by rw [← coeff_toP_lc, h, coeff_zero])
    rw [degree_eq_natDegree hG, natDegree_toP ρ hg]
    exact lt_of_lt_of_le h1 (by exact_mod_cast (by omega : (prem f g).length ≤ g.length - 1))
  constructor
  · intro h
    apply eq_zero_of_dvd_of_degree_lt _ hdeg
    have : toP g ρ ∣ C ((lc g).eval ρ) ^ j * toP f ρ := dvd_mul_of_dvd_right h _
    rw [hj] at this
    exact (dvd_add_right (dvd_mul_left _ _)).1 this
  · intro h
    have hu : IsUnit (C ((lc g).eval ρ) ^ j) := (isUnit_C.2 (Ne.isUnit hg)).pow j
    rw [← hu.dvd_mul_left, hj, show premAux f.length f g = prem f g from rfl, h, add_zero]
    exact dvd_mul_left _ _

theorem prem_zero_iff {f g : UPoly} (ρ : ℕ → K) (hg : (lc g).eval ρ ≠ 0) {x : K}
    (hx : g.eval x ρ = 0) : f.eval x ρ = 0 ↔ (prem f g).eval x ρ = 0 := by
  have hg' : g ≠ [] := by rintro rfl; simp [lc] at hg
  obtain ⟨⟨j, S, hj⟩, -⟩ := premAux_spec hg' ρ f.length f
  have := congrArg (Polynomial.eval x) hj
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    eval_toP] at this
  rw [hx, mul_zero, zero_add] at this
  rw [prem, ← this]
  simp [hg]

variable [IsAlgClosed K]

theorem exists_ne_zero_iff (u : UPoly) (ρ : ℕ → K) :
    (∃ x, u.eval x ρ ≠ 0) ↔ ∃ c ∈ u, c.eval ρ ≠ 0 := by
  rw [← not_iff_not]
  push Not
  rw [← toP_eq_zero_iff]
  constructor
  · intro h
    exact Polynomial.funext fun x => by rw [eval_toP, h]; simp
  · intro h x
    rw [← eval_toP, h, Polynomial.eval_zero]

/-- Over an algebraically closed field, `f` has a root that is not a root of `q` iff
`f ∤ q ^ deg f`. -/
theorem exists_root_not_root_iff {f q : K[X]} (hf : f ≠ 0) :
    (∃ x, f.eval x = 0 ∧ q.eval x ≠ 0) ↔ ¬f ∣ q ^ f.natDegree := by
  classical
  constructor
  · rintro ⟨x, hx, hq⟩ hd
    have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd hx
    rw [Polynomial.eval_pow] at this
    exact hq (pow_eq_zero_iff'.1 this).1
  · intro h
    by_contra hc
    push Not at hc
    apply h
    by_cases hn : f.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hn] at hf ⊢
      exact (isUnit_C.2 (Ne.isUnit fun h0 => hf (by rw [h0, C_0]))).dvd
    by_cases hq : q = 0
    · rw [hq, zero_pow hn]
      exact dvd_zero _
    rw [IsAlgClosed.dvd_iff_roots_le_roots hf (pow_ne_zero _ hq), roots_pow, Multiset.le_iff_count]
    intro r
    rw [Multiset.count_nsmul]
    by_cases hr : r ∈ f.roots
    · have hqr : 1 ≤ q.roots.count r :=
        Multiset.count_pos.2 ((mem_roots hq).2 (hc r ((mem_roots hf).1 hr)))
      calc f.roots.count r ≤ Multiset.card f.roots := Multiset.count_le_card _ _
        _ ≤ f.natDegree := card_roots' f
        _ ≤ f.natDegree * q.roots.count r := Nat.le_mul_of_pos_right _ hqr
    · rw [Multiset.count_eq_zero.2 hr]
      exact Nat.zero_le _

end Field

open UPoly

/-! ### Quantifier-free formulas -/

/-- Quantifier-free formulas whose atoms are polynomial equations `P = 0`. -/
inductive RF
  | tt
  | ff
  | eq (P : Poly)
  | and (a b : RF)
  | or (a b : RF)
  | not (a : RF)

namespace RF

/-- The meaning of a formula. -/
def eval [CommRing K] : RF → (ℕ → K) → Prop
  | tt, _ => True
  | ff, _ => False
  | eq P, ρ => P.eval ρ = 0
  | .and a b, ρ => a.eval ρ ∧ b.eval ρ
  | .or a b, ρ => a.eval ρ ∨ b.eval ρ
  | not a, ρ => ¬a.eval ρ

/-- The sum of the coefficients of the monomials in no variable. -/
def val0 (P : Poly) : ℤ := (P.map fun m => if m.2.all (· = 0) then m.1 else 0).sum

/-- The truth value of a closed formula in characteristic `p`. -/
def evalZ (p : ℕ) : RF → Bool
  | tt => true
  | ff => false
  | eq P => val0 P % (p : ℤ) == 0
  | .and a b => a.evalZ p && b.evalZ p
  | .or a b => a.evalZ p || b.evalZ p
  | not a => !a.evalZ p

/-- A disjunction. -/
def disj (l : List RF) : RF := l.foldr .or ff

section Ring

variable [CommRing K]

@[simp] theorem eval_disj (l : List RF) (ρ : ℕ → K) : (disj l).eval ρ ↔ ∃ a ∈ l, a.eval ρ := by
  induction l with
  | nil => simp [disj, eval]
  | cons a l ih => simp only [disj, List.foldr_cons] at ih ⊢; simp [eval, ih]

theorem prodE_zero (e : List ℕ) :
    prodE e (fun _ => (0 : K)) = if e.all (· = 0) then 1 else 0 := by
  induction e with
  | nil => simp [prodE]
  | cons k e ih =>
    simp only [prodE, ih, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : k = 0 <;> simp [hk]

theorem eval_zero (P : Poly) : P.eval (fun _ => (0 : K)) = (val0 P : K) := by
  induction P with
  | nil => simp [val0]
  | cons m P ih =>
    simp only [Poly.eval, val0, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, prodE_zero]
    split_ifs <;> push_cast <;> ring

theorem evalZ_iff (p : ℕ) [CharP K p] (φ : RF) :
    φ.evalZ p = true ↔ φ.eval (fun _ => (0 : K)) := by
  induction φ with
  | tt => simp [evalZ, eval]
  | ff => simp [evalZ, eval]
  | eq P =>
    rw [evalZ, eval, eval_zero, CharP.intCast_eq_zero_iff K p, Int.dvd_iff_emod_eq_zero]
    simp
  | and a b iha ihb => simp [evalZ, eval, iha, ihb]
  | or a b iha ihb => simp [evalZ, eval, iha, ihb]
  | not a ih => rw [evalZ, eval, ← ih]; simp

end Ring

end RF

/-! ### Disjunctive normal form -/

/-- A literal: `P = 0` (if the flag is `true`) or `P ≠ 0`. -/
abbrev Lit := Bool × Poly

/-- The meaning of a literal. -/
def Lit.eval [CommRing K] (l : Lit) (ρ : ℕ → K) : Prop :=
  if l.1 then l.2.eval ρ = 0 else l.2.eval ρ ≠ 0

/-- Conjunction of two disjunctions of conjunctions. -/
def prodDNF (a b : List (List Lit)) : List (List Lit) :=
  a.flatMap fun c => b.map fun d => c ++ d

/-- The disjunctive normal form of `φ` (if `s`) or of `¬φ` (if not `s`). -/
def dnf : Bool → RF → List (List Lit)
  | true, .tt => [List.nil]
  | false, .tt => []
  | true, .ff => []
  | false, .ff => [List.nil]
  | s, .eq P => [(s, P)] :: []
  | true, .and a b => prodDNF (dnf true a) (dnf true b)
  | false, .and a b => dnf false a ++ dnf false b
  | true, .or a b => dnf true a ++ dnf true b
  | false, .or a b => prodDNF (dnf false a) (dnf false b)
  | s, .not a => dnf (!s) a

section Ring

variable [CommRing K]

theorem prodDNF_iff (a b : List (List Lit)) (ρ : ℕ → K) :
    (∃ c ∈ prodDNF a b, ∀ l ∈ c, l.eval ρ) ↔
      (∃ c ∈ a, ∀ l ∈ c, l.eval ρ) ∧ ∃ c ∈ b, ∀ l ∈ c, l.eval ρ := by
  simp only [prodDNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    exact ⟨⟨c, hc, fun l hl => h l (List.mem_append_left _ hl)⟩,
      ⟨d, hd, fun l hl => h l (List.mem_append_right _ hl)⟩⟩
  · rintro ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩
    refine ⟨c ++ d, ⟨c, hc, d, hd, rfl⟩, fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    exacts [h1 l hl, h2 l hl]

theorem dnf_iff (s : Bool) (φ : RF) (ρ : ℕ → K) :
    (∃ c ∈ dnf s φ, ∀ l ∈ c, l.eval ρ) ↔ (φ.eval ρ ↔ s = true) := by
  induction φ generalizing s with
  | tt => cases s <;> simp [dnf, RF.eval]
  | ff => cases s <;> simp [dnf, RF.eval]
  | eq P => cases s <;> simp [dnf, RF.eval, Lit.eval]
  | and a b iha ihb =>
    cases s
    · simp only [dnf, List.mem_append, or_and_right, exists_or, iha, ihb, RF.eval]
      simp only [Bool.false_eq_true, iff_false]
      tauto
    · simp only [dnf, prodDNF_iff, iha, ihb, RF.eval]
      simp
  | or a b iha ihb =>
    cases s
    · simp only [dnf, prodDNF_iff, iha, ihb, RF.eval]
      simp only [Bool.false_eq_true, iff_false]
      tauto
    · simp only [dnf, List.mem_append, or_and_right, exists_or, iha, ihb, RF.eval]
      simp
  | not a ih =>
    simp only [dnf, ih, RF.eval]
    cases s <;> simp

end Ring

/-! ### Eliminating one existential quantifier -/

/-- Remove from `f :: gs` an entry of least length, returning it and the others. -/
def pickMin (f : UPoly) : List UPoly → UPoly × List UPoly
  | [] => (f, [])
  | g :: gs =>
    if g.length < f.length then ((pickMin g gs).1, f :: (pickMin g gs).2)
    else ((pickMin f gs).1, g :: (pickMin f gs).2)

theorem pickMin_spec (f : UPoly) (gs : List UPoly) :
    ((pickMin f gs).1 :: (pickMin f gs).2).Perm (f :: gs) ∧
      ∀ g ∈ (pickMin f gs).2, (pickMin f gs).1.length ≤ g.length := by
  induction gs generalizing f with
  | nil => simp [pickMin]
  | cons g gs ih =>
    by_cases h : g.length < f.length
    · obtain ⟨h1, h2⟩ := ih g
      simp only [pickMin, h, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · exact (List.Perm.swap _ _ _).trans (h1.cons f)
      · simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨?_, h2⟩
        have hm : (pickMin g gs).1.length ≤ g.length := by
          rcases List.mem_cons.1 (h1.symm.subset (List.mem_cons_self (a := g))) with h3 | h3
          · exact le_of_eq (congrArg List.length h3.symm)
          · exact h2 g h3
        omega
    · obtain ⟨h1, h2⟩ := ih f
      simp only [pickMin, h, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · exact ((List.Perm.swap _ _ _).trans (h1.cons g)).trans (List.Perm.swap _ _ _)
      · simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨?_, h2⟩
        have hm : (pickMin f gs).1.length ≤ f.length := by
          rcases List.mem_cons.1 (h1.symm.subset (List.mem_cons_self (a := f))) with h3 | h3
          · exact le_of_eq (congrArg List.length h3.symm)
          · exact h2 f h3
        omega

/-- `x ≠ 0` for some coefficient `x` of `q`. -/
def final0 (q : UPoly) : RF := RF.disj (q.map fun c => .not (.eq c))

/-- Some root of `f` is not a root of `q` (if the leading coefficient of `f` is nonzero). -/
def final1 (f q : UPoly) : RF := final0 (prem (pow q (f.length - 1)) f)

/-- `∃ x, (∀ f ∈ fs, f(x) = 0) ∧ q(x) ≠ 0`, with fuel. -/
def core : ℕ → List UPoly → UPoly → RF
  | 0, _, _ => .ff
  | _ + 1, [], q => final0 q
  | n + 1, f :: fs, q =>
    match pickMin f fs with
    | ([], rest) => core n rest q
    | ([c], rest) => .and (.eq c) (core n rest q)
    | (c :: d :: u, rest) =>
      .or (.and (.eq (lc (c :: d :: u))) (core n ((c :: d :: u).dropLast :: rest) q))
        (.and (.not (.eq (lc (c :: d :: u))))
          (if rest.isEmpty then final1 (c :: d :: u) q
            else core n ((c :: d :: u) :: rest.map fun g => prem g (c :: d :: u)) q))

/-- The size of a system of equations. -/
def measure (fs : List UPoly) : ℕ := (fs.map fun f => f.length + 1).sum

theorem measure_cons (f : UPoly) (fs : List UPoly) :
    measure (f :: fs) = f.length + 1 + measure fs := by
  simp [measure]

theorem measure_perm {fs gs : List UPoly} (h : fs.Perm gs) : measure fs = measure gs :=
  (h.map _).sum_eq

theorem measure_map_lt {f : UPoly} {rest : List UPoly} (hr : rest ≠ []) (hf : f ≠ [])
    (hmin : ∀ g ∈ rest, f.length ≤ g.length) :
    measure (rest.map fun g => prem g f) < measure rest := by
  induction rest with
  | nil => exact absurd rfl hr
  | cons g rest ih =>
    have h1 := length_prem_lt (f := g) hf
    have h2 := hmin g List.mem_cons_self
    simp only [measure, List.map_cons, List.map_map, List.sum_cons] at ih ⊢
    rcases rest with _ | ⟨g', rest'⟩
    · simp only [List.map_nil, List.sum_nil]; omega
    · have := ih (List.cons_ne_nil _ _) fun g hg => hmin g (List.mem_cons_of_mem _ hg)
      simp only [Function.comp_def] at this ⊢
      omega

section Field

variable [Field K]

theorem final0_iff [IsAlgClosed K] (q : UPoly) (ρ : ℕ → K) :
    (final0 q).eval ρ ↔ ∃ x, q.eval x ρ ≠ 0 := by
  rw [exists_ne_zero_iff, final0, RF.eval_disj]
  simp [RF.eval]

theorem eval_dropLast {u : UPoly} (ρ : ℕ → K) (h : (lc u).eval ρ = 0) (x : K) :
    u.eval x ρ = UPoly.eval u.dropLast x ρ := by
  rw [← eval_toP, ← eval_toP, toP_eq_dropLast u ρ, h]
  simp

theorem final1_iff [IsAlgClosed K] (f q : UPoly) (ρ : ℕ → K) (hf : (lc f).eval ρ ≠ 0) :
    (final1 f q).eval ρ ↔ ∃ x, f.eval x ρ = 0 ∧ q.eval x ρ ≠ 0 := by
  have hF : toP f ρ ≠ 0 := fun h => hf (by rw [← coeff_toP_lc, h, coeff_zero])
  simp only [← eval_toP]
  rw [exists_root_not_root_iff hF, natDegree_toP ρ hf, ← toP_pow, dvd_iff_prem ρ hf, final1,
    final0, RF.eval_disj, toP_eq_zero_iff]
  simp [RF.eval]

theorem core_spec [IsAlgClosed K] (n : ℕ) (fs : List UPoly) (q : UPoly) (ρ : ℕ → K)
    (hn : measure fs < n) :
    (core n fs q).eval ρ ↔ ∃ x, (∀ f ∈ fs, f.eval x ρ = 0) ∧ q.eval x ρ ≠ 0 := by
  induction n generalizing fs with
  | zero => omega
  | succ n ih =>
    rcases fs with _ | ⟨f, fs⟩
    · simp [core, final0_iff]
    rw [core]
    obtain ⟨hperm, hmin⟩ := pickMin_spec f fs
    have hmeas := measure_perm hperm
    have hmem : ∀ x, (∀ g ∈ f :: fs, g.eval x ρ = 0) ↔
        ∀ g ∈ (pickMin f fs).1 :: (pickMin f fs).2, g.eval x ρ = 0 :=
      fun x => ⟨fun h g hg => h g (hperm.subset hg), fun h g hg => h g (hperm.symm.subset hg)⟩
    simp only [hmem]
    generalize pickMin f fs = r at hmeas hmin
    obtain ⟨g, rest⟩ := r
    simp only at hmeas hmin
    rcases g with _ | ⟨c, _ | ⟨d, u⟩⟩
    · rw [measure_cons] at hmeas hn
      rw [ih rest (by rw [measure_cons] at hmeas; omega)]
      simp [UPoly.eval]
    · simp only [RF.eval]
      rw [measure_cons] at hmeas hn
      rw [ih rest (by rw [measure_cons] at hmeas; omega)]
      simp only [UPoly.eval, mul_zero, add_zero, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h0, x, h1, h2⟩
        exact ⟨x, ⟨h0, h1⟩, h2⟩
      · rintro ⟨x, ⟨h0, h1⟩, h2⟩
        exact ⟨h0, x, h1, h2⟩
    · simp only [RF.eval]
      set g := c :: d :: u with hg
      have hg0 : g ≠ [] := by simp [hg]
      by_cases hlc : (lc g).eval ρ = 0
      · have hm : measure (g.dropLast :: rest) < n := by
          rw [measure_cons] at hmeas ⊢
          rw [List.length_dropLast]
          have : 0 < g.length := List.length_pos_iff.2 hg0
          omega
        rw [ih _ hm]
        simp only [hlc, true_and, not_true_eq_false, false_and, or_false, List.mem_cons,
          forall_eq_or_imp, eval_dropLast ρ hlc]
      · simp only [hlc, false_and, false_or, not_false_eq_true, true_and]
        rcases rest with _ | ⟨h, rest⟩
        · simp [final1_iff g q ρ hlc]
        · have hm : measure (g :: (h :: rest).map fun g' => prem g' g) < n := by
            have := measure_map_lt (List.cons_ne_nil h rest) hg0 hmin
            rw [measure_cons] at hmeas ⊢
            omega
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [ih _ hm]
          generalize h :: rest = L
          refine exists_congr fun x => and_congr_left fun _ => ?_
          simp only [List.forall_mem_cons, List.forall_mem_map]
          exact and_congr_right fun h0 => forall₂_congr fun g' _ => (prem_zero_iff ρ hlc h0).symm

end Field

/-- The equations of a conjunction of literals, as polynomials in `x_0`. -/
def eqsOf (c : List Lit) : List UPoly := c.filterMap fun l => if l.1 then some (toU l.2) else none

/-- The product of the inequations of a conjunction of literals. -/
def neqOf (c : List Lit) : UPoly :=
  (c.filterMap fun l => if l.1 then none else some (toU l.2)).foldr mul [Poly.const 1]

/-- `∃ x_0, φ`. -/
def exElim (φ : RF) : RF :=
  RF.disj ((dnf true φ).map fun c => core (measure (eqsOf c) + 1) (eqsOf c) (neqOf c))

section Field

variable [Field K]

theorem eval_mul' (u v : UPoly) (x : K) (ρ : ℕ → K) :
    (mul u v).eval x ρ = u.eval x ρ * v.eval x ρ := by
  rw [← eval_toP, toP_mul, Polynomial.eval_mul, eval_toP, eval_toP]

theorem lits_iff (c : List Lit) (x : K) (ρ : ℕ → K) :
    (∀ l ∈ c, l.eval (cons x ρ)) ↔ (∀ f ∈ eqsOf c, f.eval x ρ = 0) ∧ (neqOf c).eval x ρ ≠ 0 := by
  induction c with
  | nil =>
    simp [eqsOf, neqOf, UPoly.eval]
  | cons l c ih =>
    obtain ⟨b, P⟩ := l
    cases b
    · simp only [List.mem_cons, forall_eq_or_imp, ih, eqsOf, neqOf, List.filterMap_cons,
        Bool.false_eq_true, ↓reduceIte, List.foldr_cons, eval_mul', eval_toU, Lit.eval]
      simp only [eqsOf, neqOf] at ih
      rw [mul_ne_zero_iff]
      tauto
    · simp only [List.mem_cons, forall_eq_or_imp, ih, eqsOf, neqOf, List.filterMap_cons,
        ↓reduceIte, Lit.eval, Option.mem_def, eval_toU]
      simp only [eqsOf, neqOf] at ih
      tauto

theorem exElim_iff [IsAlgClosed K] (φ : RF) (ρ : ℕ → K) :
    (exElim φ).eval ρ ↔ ∃ x, φ.eval (cons x ρ) := by
  simp only [exElim, RF.eval_disj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    rw [core_spec _ _ _ _ (Nat.lt_succ_self _)] at h
    obtain ⟨x, hx⟩ := h
    refine ⟨x, ?_⟩
    have := (dnf_iff true φ (cons x ρ)).1 ⟨c, hc, (lits_iff c x ρ).2 hx⟩
    simpa using this
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, h⟩ := (dnf_iff true φ (cons x ρ)).2 (by simpa using hx)
    exact ⟨_, ⟨c, hc, rfl⟩, (core_spec _ _ _ _ (Nat.lt_succ_self _)).2 ⟨x, (lits_iff c x ρ).1 h⟩⟩

end Field

/-! ### Deciding sentences of the language of rings -/

/-- The polynomial of a term. -/
def polyOf {n : ℕ} : Language.ring.Term (Empty ⊕ Fin n) → Poly
  | .var (.inl e) => e.elim
  | .var (.inr i) => Poly.var (n - 1 - i)
  | .func ringFunc.add ts => (polyOf (ts 0)).add (polyOf (ts 1))
  | .func ringFunc.mul ts => (polyOf (ts 0)).mul (polyOf (ts 1))
  | .func ringFunc.neg ts => (polyOf (ts 0)).neg
  | .func ringFunc.zero _ => []
  | .func ringFunc.one _ => Poly.const 1

/-- Translate a formula, eliminating its quantifiers. -/
def qe : ∀ {n}, Language.ring.BoundedFormula Empty n → RF
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => .eq ((polyOf t₁).add (polyOf t₂).neg)
  | _, .rel R _ => Empty.elim R
  | _, .imp φ ψ => .or (.not (qe φ)) (qe ψ)
  | _, .all φ => .not (exElim (.not (qe φ)))

section Model

variable [Field K] [FirstOrder.Ring.CompatibleRing K]

theorem polyOf_eval {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) (xs : Fin n → K) :
    (polyOf t).eval (envOf xs) = tval xs t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · change (Poly.var (n - 1 - i)).eval (envOf xs) = _
      rw [Poly.eval_var]
      have := eval_var_envOf xs i
      rwa [Lin.eval_var] at this
  | func f ts ih =>
    cases f with
    | add =>
      simp only [polyOf, Poly.eval_add, ih]
      exact (FirstOrder.Ring.CompatibleRing.funMap_add (R := K) fun i => tval xs (ts i)).symm
    | mul =>
      simp only [polyOf, Poly.eval_mul, ih]
      exact (FirstOrder.Ring.CompatibleRing.funMap_mul (R := K) fun i => tval xs (ts i)).symm
    | neg =>
      simp only [polyOf, Poly.eval_neg, ih]
      exact (FirstOrder.Ring.CompatibleRing.funMap_neg (R := K) fun i => tval xs (ts i)).symm
    | zero =>
      simp only [polyOf, Poly.eval_nil]
      exact (FirstOrder.Ring.CompatibleRing.funMap_zero (R := K) _).symm
    | one =>
      simp only [polyOf, Poly.eval_const, Int.cast_one]
      exact (FirstOrder.Ring.CompatibleRing.funMap_one (R := K) _).symm

theorem qe_iff [IsAlgClosed K] {n : ℕ} (φ : Language.ring.BoundedFormula Empty n)
    (xs : Fin n → K) : (qe φ).eval (envOf xs) ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [qe, RF.eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [qe, RF.eval, Poly.eval_add, Poly.eval_neg, polyOf_eval, ← sub_eq_add_neg,
      sub_eq_zero]
    rfl
  | rel R _ => exact Empty.elim R
  | imp φ ψ ihφ ihψ =>
    simp only [qe, RF.eval, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    simp only [qe, RF.eval, exElim_iff, BoundedFormula.realize_all, ← envOf_snoc, ih]
    push Not
    rfl

theorem realize_iff_evalZ (p : ℕ) [IsAlgClosed K] [CharP K p] (φ : Language.ring.Sentence) :
    K ⊨ φ ↔ (qe φ).evalZ p = true := by
  rw [RF.evalZ_iff (K := K) p, ← envOf_zero, qe_iff φ default]
  change BoundedFormula.Realize φ default default ↔ _
  rw [Subsingleton.elim (default : Empty → K) Empty.elim]

end Model

/-- In a model of `ACF p` with `p` prime or zero, a sentence holds iff `qe` says so. -/
theorem model_iff_evalZ {p : ℕ} (M : Theory.ModelType.{0, 0, 0} (Theory.ACF p))
    (φ : Language.ring.Sentence) : M ⊨ φ ↔ (qe φ).evalZ p = true := by
  letI := FirstOrder.Field.fieldOfModelACF p M
  haveI := FirstOrder.Field.modelField_of_modelACF p M
  letI := FirstOrder.Field.compatibleRingOfModelField M
  haveI := FirstOrder.Field.isAlgClosed_of_model_ACF p M
  haveI := FirstOrder.Field.charP_of_model_fieldOfChar p M
  exact realize_iff_evalZ p φ

/-- The decision procedure for the consequences of `ACF p`. It answers when `p` is `0` or prime. -/
def setDP (p : ℕ) :
    Theories.SetDecisionProcedure {φ : Language.ring.Sentence | Theory.ACF p ⊨ᵇ φ} where
  run φ := if p = 0 ∨ p.Prime then some ((qe φ).evalZ p) else none
  sound φ b hb := by
    split_ifs at hb with hp
    cases hb
    simp only [Set.mem_ofPred_eq]
    rw [Theory.models_sentence_iff]
    constructor
    · intro h
      obtain ⟨M⟩ := FirstOrder.Field.ACF_isSatisfiable hp.symm
      exact (model_iff_evalZ M φ).1 (h M)
    · intro h M
      exact (model_iff_evalZ M φ).2 h

theorem setDP_isComplete {p : ℕ} (hp : p.Prime ∨ p = 0) : (setDP p).IsComplete := by
  intro φ
  simp [setDP, hp.symm]

end FODecide.ACF
