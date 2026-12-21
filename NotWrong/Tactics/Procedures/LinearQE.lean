/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.BackForth

/-!
# Quantifier elimination for linear arithmetic over ordered fields (Ferrante–Rackoff)

Quantifier-free formulas `QF` have atoms `l = 0`, `l < 0`, `l ≤ 0` for linear forms `l` with
integer coefficients in de Bruijn-indexed variables. Over an ordered field the truth of `φ(x)` only
changes at the roots of the atoms of `φ`, so `∃ x, φ(x)` holds exactly when `φ` holds at `-∞`, at
`+∞`, or at the midpoint of two (possibly equal) roots. Substituting these test points back into
`φ` eliminates the quantifier (`elim_iff`).

A language whose terms are linear and whose relations are `≤` (or none) can then be decided by
translating a sentence to `QF` bottom-up, eliminating each quantifier, and evaluating the resulting
closed formula over `ℤ` (`DecisionProcedure.ofLinear`).
-/

@[expose] public section

namespace FODecide.LinearQE

universe u v

open FirstOrder FirstOrder.Language Structure

variable {K : Type*}

/-! ### Linear forms -/

/-- Extend an environment by a new variable `0`. -/
def cons (x : K) (ρ : ℕ → K) : ℕ → K
  | 0 => x
  | i + 1 => ρ i

section Ring

variable [CommRing K]

/-- `∑ v[i] * ρ i`. -/
def evalV : List ℤ → (ℕ → K) → K
  | [], _ => 0
  | a :: v, ρ => a * ρ 0 + evalV v fun i => ρ (i + 1)

/-- A linear form `c + ∑ v[i] * x_i`. -/
structure Lin where
  c : ℤ
  v : List ℤ
deriving DecidableEq

namespace Lin

/-- The value of a linear form. -/
def eval (l : Lin) (ρ : ℕ → K) : K := l.c + evalV l.v ρ

/-- Coefficientwise sum. -/
def addV : List ℤ → List ℤ → List ℤ
  | [], w => w
  | a :: v, [] => a :: v
  | a :: v, b :: w => (a + b) :: addV v w

theorem evalV_addV (v w : List ℤ) (ρ : ℕ → K) :
    evalV (addV v w) ρ = evalV v ρ + evalV w ρ := by
  induction v generalizing w ρ with
  | nil => simp [addV, evalV]
  | cons a v ih =>
    cases w with
    | nil => simp [addV, evalV]
    | cons b w => simp only [addV, evalV, ih]; push_cast; ring

theorem evalV_map (k : ℤ) (v : List ℤ) (ρ : ℕ → K) :
    evalV (v.map (k * ·)) ρ = k * evalV v ρ := by
  induction v generalizing ρ with
  | nil => simp [evalV]
  | cons a v ih => simp only [List.map_cons, evalV, ih]; push_cast; ring

theorem evalV_zero (v : List ℤ) : evalV v (fun _ => (0 : K)) = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [evalV, ih]

/-- The sum of two linear forms. -/
def add (l m : Lin) : Lin := ⟨l.c + m.c, addV l.v m.v⟩

/-- A multiple of a linear form. -/
def smul (k : ℤ) (l : Lin) : Lin := ⟨k * l.c, l.v.map (k * ·)⟩

/-- The difference of two linear forms. -/
def sub (l m : Lin) : Lin := l.add (m.smul (-1))

/-- The variable `x_i`. -/
def var (i : ℕ) : Lin := ⟨0, List.replicate i 0 ++ [1]⟩

/-- A constant. -/
def const (c : ℤ) : Lin := ⟨c, []⟩

/-- The coefficient of `x_0`. -/
def head (l : Lin) : ℤ := l.v.headD 0

/-- The form without `x_0`, with the other variables shifted down. -/
def tail (l : Lin) : Lin := ⟨l.c, l.v.tail⟩

@[simp] theorem eval_add (l m : Lin) (ρ : ℕ → K) : (l.add m).eval ρ = l.eval ρ + m.eval ρ := by
  simp only [eval, add, evalV_addV]; push_cast; ring

@[simp] theorem eval_smul (k : ℤ) (l : Lin) (ρ : ℕ → K) : (l.smul k).eval ρ = k * l.eval ρ := by
  simp only [eval, smul, evalV_map]; push_cast; ring

@[simp] theorem eval_sub (l m : Lin) (ρ : ℕ → K) : (l.sub m).eval ρ = l.eval ρ - m.eval ρ := by
  simp only [sub, eval_add, eval_smul]; push_cast; ring

@[simp] theorem eval_const (c : ℤ) (ρ : ℕ → K) : (const c).eval ρ = c := by
  simp [const, eval, evalV]

@[simp] theorem eval_var (i : ℕ) (ρ : ℕ → K) : (var i).eval ρ = ρ i := by
  simp only [var, eval, Int.cast_zero, zero_add]
  induction i generalizing ρ with
  | zero => simp [evalV]
  | succ i ih => simp [List.replicate_succ, evalV, ih]

theorem eval_cons (l : Lin) (x : K) (ρ : ℕ → K) :
    l.eval (cons x ρ) = l.head * x + l.tail.eval ρ := by
  rcases l with ⟨c, _ | ⟨a, v⟩⟩ <;> simp [eval, evalV, head, tail, cons] <;> ring

theorem eval_zero (l : Lin) : l.eval (fun _ => (0 : K)) = l.c := by
  simp [eval, evalV_zero]

end Lin

/-- The environment of a tuple: variable `j` (de Bruijn) is the `j`-th last entry. -/
def envOf {n : ℕ} (xs : Fin n → K) : ℕ → K :=
  fun j => if h : j < n then xs ⟨n - 1 - j, by omega⟩ else 0

theorem envOf_snoc {n : ℕ} (xs : Fin n → K) (x : K) :
    envOf (Fin.snoc xs x : Fin (n + 1) → K) = cons x (envOf xs) := by
  funext j
  rcases j with _ | j
  · simp [envOf, cons, Fin.snoc]
  · by_cases h : j < n
    · have h1 : n + 1 - 1 - (j + 1) < n := by omega
      simp only [envOf, cons, Fin.snoc, h, dite_true, Nat.add_lt_add_iff_right, h1, cast_eq]
      congr 1
      ext
      simp only [Fin.coe_castLT]
      omega
    · simp [envOf, cons, h]

theorem envOf_zero : envOf (default : Fin 0 → K) = fun _ => 0 := by
  funext j
  simp [envOf]

theorem eval_var_envOf {n : ℕ} (xs : Fin n → K) (i : Fin n) :
    (Lin.var (n - 1 - i)).eval (envOf xs) = xs i := by
  simp only [Lin.eval_var, envOf]
  rw [dif_pos (by omega)]
  congr 1
  ext
  simp only
  omega

end Ring

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Quantifier-free formulas -/

/-- Quantifier-free formulas with linear atoms `l = 0`, `l < 0`, `l ≤ 0`. -/
inductive QF
  | tt
  | ff
  | eq (l : Lin)
  | lt (l : Lin)
  | le (l : Lin)
  | and (p q : QF)
  | or (p q : QF)
  | not (p : QF)

namespace QF

/-- The truth value of a formula. -/
def eval : QF → (ℕ → K) → Prop
  | tt, _ => True
  | ff, _ => False
  | eq l, ρ => l.eval ρ = 0
  | lt l, ρ => l.eval ρ < 0
  | le l, ρ => l.eval ρ ≤ 0
  | and p q, ρ => p.eval ρ ∧ q.eval ρ
  | or p q, ρ => p.eval ρ ∨ q.eval ρ
  | not p, ρ => ¬p.eval ρ

/-- The truth value of a closed formula, computed over `ℤ`. -/
def evalZ : QF → Bool
  | tt => true
  | ff => false
  | eq l => decide (l.c = 0)
  | lt l => decide (l.c < 0)
  | le l => decide (l.c ≤ 0)
  | and p q => p.evalZ && q.evalZ
  | or p q => p.evalZ || q.evalZ
  | not p => !p.evalZ

theorem evalZ_iff (φ : QF) : φ.evalZ = true ↔ φ.eval (fun _ => (0 : K)) := by
  induction φ with
  | tt => simp [evalZ, eval]
  | ff => simp [evalZ, eval]
  | eq l => simp [evalZ, eval, Lin.eval_zero]
  | lt l => simp [evalZ, eval, Lin.eval_zero]
  | le l => simp [evalZ, eval, Lin.eval_zero]
  | and p q ihp ihq => simp [evalZ, eval, ihp, ihq]
  | or p q ihp ihq => simp [evalZ, eval, ihp, ihq]
  | not p ih => rw [evalZ, eval, ← ih]; simp

/-- Disjunction, simplifying constants. -/
def mkOr : QF → QF → QF
  | tt, _ => tt
  | ff, q => q
  | p, ff => p
  | p, q => or p q

/-- Negation, simplifying constants. -/
def mkNot : QF → QF
  | tt => ff
  | ff => tt
  | not p => p
  | p => not p

/-- `l = 0`, evaluated when `l` is constant. -/
def mkEq (l : Lin) : QF := if l.v.all (· = 0) then (if l.c = 0 then tt else ff) else eq l

/-- `l < 0`, evaluated when `l` is constant. -/
def mkLt (l : Lin) : QF := if l.v.all (· = 0) then (if l.c < 0 then tt else ff) else lt l

/-- `l ≤ 0`, evaluated when `l` is constant. -/
def mkLe (l : Lin) : QF := if l.v.all (· = 0) then (if l.c ≤ 0 then tt else ff) else le l

/-- A finite disjunction. -/
def disj (l : List QF) : QF := l.foldr mkOr ff

@[simp] theorem eval_mkOr (p q : QF) (ρ : ℕ → K) : (mkOr p q).eval ρ ↔ p.eval ρ ∨ q.eval ρ := by
  cases p <;> cases q <;> simp [mkOr, eval]

@[simp] theorem eval_mkNot (p : QF) (ρ : ℕ → K) : (mkNot p).eval ρ ↔ ¬p.eval ρ := by
  cases p <;> simp [mkNot, eval]

theorem evalV_of_all {v : List ℤ} (h : v.all (· = 0) = true) (ρ : ℕ → K) : evalV v ρ = 0 := by
  induction v generalizing ρ with
  | nil => rfl
  | cons a v ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [evalV, h.1, ih h.2]

@[simp] theorem eval_mkEq (l : Lin) (ρ : ℕ → K) : (mkEq l).eval ρ ↔ l.eval ρ = 0 := by
  unfold mkEq
  split_ifs with h hc
  · simp [eval, Lin.eval, evalV_of_all h, hc]
  · simp [eval, Lin.eval, evalV_of_all h, hc]
  · rfl

@[simp] theorem eval_mkLt (l : Lin) (ρ : ℕ → K) : (mkLt l).eval ρ ↔ l.eval ρ < 0 := by
  unfold mkLt
  split_ifs with h hc
  · simp [eval, Lin.eval, evalV_of_all h, hc]
  · simp [eval, Lin.eval, evalV_of_all h, hc]
  · rfl

@[simp] theorem eval_mkLe (l : Lin) (ρ : ℕ → K) : (mkLe l).eval ρ ↔ l.eval ρ ≤ 0 := by
  unfold mkLe
  split_ifs with h hc
  · simp [eval, Lin.eval, evalV_of_all h, hc]
  · simp [eval, Lin.eval, evalV_of_all h, hc]
  · rfl

@[simp] theorem eval_disj (l : List QF) (ρ : ℕ → K) : (disj l).eval ρ ↔ ∃ p ∈ l, p.eval ρ := by
  induction l with
  | nil => simp [disj, eval]
  | cons p l ih => simp only [disj, List.foldr_cons] at ih ⊢; simp [ih]

end QF

/-! ### Eliminating `x_0` -/

open QF

/-- The root `x_0 = s / d` (with `0 < d`) of the atom `l`, if `l` involves `x_0`. -/
def root (l : Lin) : List (Lin × ℤ) :=
  if 0 < l.head then [(l.tail.smul (-1), l.head)]
  else if l.head < 0 then [(l.tail, -l.head)] else []

/-- The roots of the atoms of a formula. -/
def roots : QF → List (Lin × ℤ)
  | .eq l | .lt l | .le l => root l
  | .and p q | .or p q => roots p ++ roots q
  | .not p => roots p
  | .tt | .ff => []

/-- The atom `l` with `x_0 := s / d`, multiplied by `d`. -/
def substLin (s : Lin) (d : ℤ) (l : Lin) : Lin := (s.smul l.head).add (l.tail.smul d)

/-- The formula with `x_0 := s / d`. -/
def subst (s : Lin) (d : ℤ) : QF → QF
  | .tt => tt
  | .ff => ff
  | .eq l => mkEq (substLin s d l)
  | .lt l => mkLt (substLin s d l)
  | .le l => mkLe (substLin s d l)
  | .and p q => .and (subst s d p) (subst s d q)
  | .or p q => .or (subst s d p) (subst s d q)
  | .not p => .not (subst s d p)

/-- The formula with `x_0 := +∞`. -/
def posInf : QF → QF
  | .tt => tt
  | .ff => ff
  | .eq l => if l.head = 0 then mkEq l.tail else ff
  | .lt l => if l.head = 0 then mkLt l.tail else if l.head < 0 then tt else ff
  | .le l => if l.head = 0 then mkLe l.tail else if l.head < 0 then tt else ff
  | .and p q => .and (posInf p) (posInf q)
  | .or p q => .or (posInf p) (posInf q)
  | .not p => .not (posInf p)

/-- The formula with `x_0 := -∞`. -/
def negInf : QF → QF
  | .tt => tt
  | .ff => ff
  | .eq l => if l.head = 0 then mkEq l.tail else ff
  | .lt l => if l.head = 0 then mkLt l.tail else if 0 < l.head then tt else ff
  | .le l => if l.head = 0 then mkLe l.tail else if 0 < l.head then tt else ff
  | .and p q => .and (negInf p) (negInf q)
  | .or p q => .or (negInf p) (negInf q)
  | .not p => .not (negInf p)

/-- The midpoint of two roots. -/
def mid (p q : Lin × ℤ) : Lin × ℤ := ((p.1.smul q.2).add (q.1.smul p.2), 2 * p.2 * q.2)

/-- A quantifier-free formula equivalent to `∃ x_0, φ`. -/
def elim (φ : QF) : QF :=
  let rs := roots φ
  mkOr (negInf φ) <| mkOr (posInf φ) <| disj <|
    (rs.flatMap fun p => rs.map fun q => mid p q).map fun m => subst m.1 m.2 φ

/-- The value of a root. -/
def rval (p : Lin × ℤ) (ρ : ℕ → K) : K := p.1.eval ρ / p.2

theorem root_spec {l : Lin} {p : Lin × ℤ} (hp : p ∈ root l) (x : K) (ρ : ℕ → K) :
    0 < p.2 ∧ l.eval (cons x ρ) = l.head * (x - rval p ρ) := by
  rw [Lin.eval_cons]
  unfold root at hp
  split_ifs at hp with h1 h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
  · subst hp
    refine ⟨h1, ?_⟩
    have : (l.head : K) ≠ 0 := by exact_mod_cast h1.ne'
    simp only [rval, Lin.eval_smul]
    field_simp
    push_cast
    ring
  · subst hp
    refine ⟨by omega, ?_⟩
    have : (l.head : K) ≠ 0 := by exact_mod_cast h2.ne
    simp only [rval]
    push_cast
    field_simp
    ring

theorem root_nil {l : Lin} (h : root l = []) : l.head = 0 := by
  unfold root at h
  split_ifs at h with h1 h2
  omega

theorem roots_pos {φ : QF} {p : Lin × ℤ} (hp : p ∈ roots φ) : 0 < p.2 := by
  induction φ with
  | tt | ff => simp [roots] at hp
  | eq l | lt l | le l => exact (root_spec (K := ℚ) hp 0 fun _ => 0).1
  | and p q ihp ihq | or p q ihp ihq =>
    rcases List.mem_append.1 hp with h | h
    exacts [ihp h, ihq h]
  | not p ih => exact ih hp

/-- Sign facts used for the atoms: the sign of `a * (x - r)` only depends on the position of `x`
relative to `r`. -/
theorem atom_congr {a r x y : K} (hr : (r < x ↔ r < y) ∧ (x < r ↔ y < r)) :
    (a * (x - r) = 0 ↔ a * (y - r) = 0) ∧ (a * (x - r) < 0 ↔ a * (y - r) < 0) ∧
      (a * (x - r) ≤ 0 ↔ a * (y - r) ≤ 0) := by
  have hx : x = r ↔ y = r := by
    constructor <;> intro e
    · rcases lt_trichotomy y r with h | h | h
      · exact absurd (hr.2.2 h) (by rw [e]; exact lt_irrefl _)
      · exact h
      · exact absurd (hr.1.2 h) (by rw [e]; exact lt_irrefl _)
    · rcases lt_trichotomy x r with h | h | h
      · exact absurd (hr.2.1 h) (by rw [e]; exact lt_irrefl _)
      · exact h
      · exact absurd (hr.1.1 h) (by rw [e]; exact lt_irrefl _)
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases lt_trichotomy x r with h | h | h
    · have := hr.2.1 h
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩ <;> nlinarith
    · subst h
      have := hx.1 rfl
      subst this
      simp
    · have := hr.1.1 h
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩ <;> nlinarith
  · simp [ha]
  · rcases lt_trichotomy x r with h | h | h
    · have := hr.2.1 h
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩ <;> nlinarith
    · subst h
      have := hx.1 rfl
      subst this
      simp
    · have := hr.1.1 h
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩ <;> nlinarith

/-- `φ(x)` and `φ(y)` agree when `x` and `y` lie on the same sides of every root. -/
theorem eval_congr (φ : QF) (ρ : ℕ → K) {x y : K}
    (h : ∀ p ∈ roots φ, (rval p ρ < x ↔ rval p ρ < y) ∧ (x < rval p ρ ↔ y < rval p ρ)) :
    φ.eval (cons x ρ) ↔ φ.eval (cons y ρ) := by
  induction φ with
  | tt | ff => rfl
  | eq l | lt l | le l =>
    simp only [eval]
    rcases hr : root l with _ | ⟨p, _⟩
    · have := root_nil hr
      simp [Lin.eval_cons, this]
    · have hp : p ∈ root l := by rw [hr]; exact List.mem_cons_self
      rw [(root_spec hp x ρ).2, (root_spec hp y ρ).2]
      have := atom_congr (a := (l.head : K)) (h p (by simpa [roots] using hp))
      first | exact this.1 | exact this.2.1 | exact this.2.2
  | and p q ihp ihq =>
    simp only [eval]
    rw [ihp fun r hr => h r (List.mem_append_left _ hr),
      ihq fun r hr => h r (List.mem_append_right _ hr)]
  | or p q ihp ihq =>
    simp only [eval]
    rw [ihp fun r hr => h r (List.mem_append_left _ hr),
      ihq fun r hr => h r (List.mem_append_right _ hr)]
  | not p ih => simp only [eval]; rw [ih h]

theorem eval_posInf (φ : QF) (ρ : ℕ → K) {x : K} (h : ∀ p ∈ roots φ, rval p ρ < x) :
    φ.eval (cons x ρ) ↔ (posInf φ).eval ρ := by
  induction φ with
  | tt | ff => simp [eval, posInf]
  | eq l | lt l | le l =>
    simp only [eval, posInf]
    rcases hr : root l with _ | ⟨p, _⟩
    · have := root_nil hr
      simp [Lin.eval_cons, this]
    · have hp : p ∈ root l := by rw [hr]; exact List.mem_cons_self
      have hx := h p (by simpa [roots] using hp)
      rw [(root_spec hp x ρ).2]
      have hne : l.head ≠ 0 := fun h0 => by simp [root, h0] at hp
      rcases lt_or_gt_of_ne hne with ha | ha
      · have ha' : (l.head : K) < 0 := by exact_mod_cast ha
        have hv : (l.head : K) * (x - rval p ρ) < 0 := mul_neg_of_neg_of_pos ha' (sub_pos.2 hx)
        simp [eval, hne, ha, hv, hv.ne, hv.le]
      · have ha' : (0 : K) < l.head := by exact_mod_cast ha
        have hv : 0 < (l.head : K) * (x - rval p ρ) := mul_pos ha' (sub_pos.2 hx)
        simp [eval, hne, not_lt.2 ha.le, hv.ne', not_lt.2 hv.le, not_le.2 hv]
  | and p q ihp ihq =>
    simp only [eval, posInf]
    rw [ihp fun r hr => h r (List.mem_append_left _ hr),
      ihq fun r hr => h r (List.mem_append_right _ hr)]
  | or p q ihp ihq =>
    simp only [eval, posInf]
    rw [ihp fun r hr => h r (List.mem_append_left _ hr),
      ihq fun r hr => h r (List.mem_append_right _ hr)]
  | not p ih => simp only [eval, posInf]; rw [ih h]

theorem eval_negInf (φ : QF) (ρ : ℕ → K) {x : K} (h : ∀ p ∈ roots φ, x < rval p ρ) :
    φ.eval (cons x ρ) ↔ (negInf φ).eval ρ := by
  induction φ with
  | tt | ff => simp [eval, negInf]
  | eq l | lt l | le l =>
    simp only [eval, negInf]
    rcases hr : root l with _ | ⟨p, _⟩
    · have := root_nil hr
      simp [Lin.eval_cons, this]
    · have hp : p ∈ root l := by rw [hr]; exact List.mem_cons_self
      have hx := h p (by simpa [roots] using hp)
      rw [(root_spec hp x ρ).2]
      have hne : l.head ≠ 0 := fun h0 => by simp [root, h0] at hp
      rcases lt_or_gt_of_ne hne with ha | ha
      · have ha' : (l.head : K) < 0 := by exact_mod_cast ha
        have hv : 0 < (l.head : K) * (x - rval p ρ) := mul_pos_of_neg_of_neg ha' (sub_neg.2 hx)
        simp [eval, hne, not_lt.2 ha.le, hv.ne', not_lt.2 hv.le, not_le.2 hv]
      · have ha' : (0 : K) < l.head := by exact_mod_cast ha
        have hv : (l.head : K) * (x - rval p ρ) < 0 := mul_neg_of_pos_of_neg ha' (sub_neg.2 hx)
        simp [eval, hne, ha, hv, hv.ne, hv.le]
  | and p q ihp ihq =>
    simp only [eval, negInf]
    rw [ihp fun r hr => h r (List.mem_append_left _ hr),
      ihq fun r hr => h r (List.mem_append_right _ hr)]
  | or p q ihp ihq =>
    simp only [eval, negInf]
    rw [ihp fun r hr => h r (List.mem_append_left _ hr),
      ihq fun r hr => h r (List.mem_append_right _ hr)]
  | not p ih => simp only [eval, negInf]; rw [ih h]

theorem eval_subst (φ : QF) (ρ : ℕ → K) {s : Lin} {d : ℤ} (hd : 0 < d) :
    (subst s d φ).eval ρ ↔ φ.eval (cons (s.eval ρ / d) ρ) := by
  have hd' : (0 : K) < d := by exact_mod_cast hd
  have key : ∀ l : Lin, (substLin s d l).eval ρ = d * l.eval (cons (s.eval ρ / d) ρ) := by
    intro l
    simp only [substLin, Lin.eval_add, Lin.eval_smul, Lin.eval_cons]
    field_simp
  induction φ with
  | tt | ff => rfl
  | eq l => simp only [subst, eval_mkEq, key, eval, mul_eq_zero, hd'.ne', false_or]
  | lt l =>
    simp only [subst, eval_mkLt, key, eval]
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  | le l =>
    simp only [subst, eval_mkLe, key, eval]
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  | and p q ihp ihq => simp only [subst, eval, ihp, ihq]
  | or p q ihp ihq => simp only [subst, eval, ihp, ihq]
  | not p ih => simp only [subst, eval, ih]

theorem rval_mid {p q : Lin × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) (ρ : ℕ → K) :
    rval (mid p q) ρ = (rval p ρ + rval q ρ) / 2 := by
  have hp' : (p.2 : K) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.2 : K) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [rval, mid, Lin.eval_add, Lin.eval_smul]
  push_cast
  field_simp

theorem exists_lt_all (R : List K) : ∃ x, ∀ r ∈ R, x < r := by
  induction R with
  | nil => exact ⟨0, by simp⟩
  | cons a R ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨min x (a - 1), fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hx r hr)

theorem exists_gt_all (R : List K) : ∃ x, ∀ r ∈ R, r < x := by
  obtain ⟨x, hx⟩ := exists_lt_all (R.map Neg.neg)
  exact ⟨-x, fun r hr => by have := hx (-r) (List.mem_map_of_mem hr); linarith⟩

/-- **Ferrante–Rackoff.** -/
theorem elim_iff (φ : QF) (ρ : ℕ → K) : (elim φ).eval ρ ↔ ∃ x, φ.eval (cons x ρ) := by
  classical
  simp only [elim, eval_mkOr, eval_disj, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (h | h | ⟨ψ, ⟨m, ⟨p, hp, q, hq, rfl⟩, rfl⟩, h⟩)
    · obtain ⟨x, hx⟩ := exists_lt_all ((roots φ).map fun p => rval p ρ)
      exact ⟨x, (eval_negInf φ ρ fun p hp => hx _ (List.mem_map_of_mem hp)).2 h⟩
    · obtain ⟨x, hx⟩ := exists_gt_all ((roots φ).map fun p => rval p ρ)
      exact ⟨x, (eval_posInf φ ρ fun p hp => hx _ (List.mem_map_of_mem hp)).2 h⟩
    · have hd : 0 < (mid p q).2 := by
        have := roots_pos hp; have := roots_pos hq; simp only [mid]; positivity
      exact ⟨_, (eval_subst φ ρ hd).1 h⟩
  rintro ⟨x, hx⟩
  have hsub : ∀ p ∈ roots φ, ∀ q ∈ roots φ, φ.eval (cons ((rval p ρ + rval q ρ) / 2) ρ) →
      ∃ ψ, (∃ m, (∃ p ∈ roots φ, ∃ q ∈ roots φ, mid p q = m) ∧ subst m.1 m.2 φ = ψ) ∧
        ψ.eval ρ := by
    intro p hp q hq h
    have hd : 0 < (mid p q).2 := by
      have := roots_pos hp; have := roots_pos hq; simp only [mid]; positivity
    refine ⟨_, ⟨mid p q, ⟨p, hp, q, hq, rfl⟩, rfl⟩, (eval_subst φ ρ hd).2 ?_⟩
    rw [← rval_mid (roots_pos hp) (roots_pos hq)] at h
    exact h
  by_cases hroot : ∃ p ∈ roots φ, rval p ρ = x
  · obtain ⟨p, hp, rfl⟩ := hroot
    exact Or.inr (Or.inr (hsub p hp p hp (by rwa [add_self_div_two])))
  push Not at hroot
  by_cases hU : ∃ p ∈ roots φ, x < rval p ρ
  · by_cases hL : ∃ p ∈ roots φ, rval p ρ < x
    · obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image
        ((roots φ).toFinset.filter fun p => rval p ρ < x) (fun p => rval p ρ)
        (by obtain ⟨p, hp, h⟩ := hL; exact ⟨p, by simp [hp, h]⟩)
      obtain ⟨u, hu, humin⟩ := Finset.exists_min_image
        ((roots φ).toFinset.filter fun p => x < rval p ρ) (fun p => rval p ρ)
        (by obtain ⟨p, hp, h⟩ := hU; exact ⟨p, by simp [hp, h]⟩)
      simp only [Finset.mem_filter, List.mem_toFinset] at hl hu hlmax humin
      refine Or.inr (Or.inr (hsub l hl.1 u hu.1 ((eval_congr φ ρ fun p hp => ?_).1 hx)))
      rcases lt_or_gt_of_ne (hroot p hp) with h | h
      · have := hlmax p ⟨hp, h⟩
        constructor <;> constructor <;> intro <;> linarith [hl.2, hu.2]
      · have := humin p ⟨hp, h⟩
        constructor <;> constructor <;> intro <;> linarith [hl.2, hu.2]
    · push Not at hL
      refine Or.inl ((eval_negInf φ ρ fun p hp => ?_).1 hx)
      exact lt_of_le_of_ne (hL p hp) (hroot p hp).symm
  · push Not at hU
    refine Or.inr (Or.inl ((eval_posInf φ ρ fun p hp => ?_).1 hx))
    exact lt_of_le_of_ne (hU p hp) (hroot p hp)

/-! ### Deciding first-order sentences -/

variable {L : FirstOrder.Language.{u, v}}

/-- Translate a formula, eliminating its quantifiers, given translations of terms and atoms. -/
def qe (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → QF) :
    ∀ {n}, L.BoundedFormula Empty n → QF
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => mkEq ((lin t₁).sub (lin t₂))
  | _, .rel R ts => atom R fun i => lin (ts i)
  | _, .imp φ ψ => mkOr (mkNot (qe lin atom φ)) (qe lin atom ψ)
  | _, .all φ => mkNot (elim (mkNot (qe lin atom φ)))

variable [L.Structure K]

theorem qe_iff (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → QF)
    (hlin : ∀ {n} (t : L.Term (Empty ⊕ Fin n)) (xs : Fin n → K),
      (lin t).eval (envOf xs) = tval xs t)
    (hatom : ∀ {l} (R : L.Relations l) (ls : Fin l → Lin) (ρ : ℕ → K),
      (atom R ls).eval ρ ↔ RelMap R fun i => (ls i).eval ρ)
    {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → K) :
    (qe lin atom φ).eval (envOf xs) ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [qe, eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [qe, eval_mkEq, Lin.eval_sub, hlin, sub_eq_zero]
    rfl
  | rel R ts =>
    rw [qe, hatom]
    simp only [hlin]
    rfl
  | imp φ ψ ihφ ihψ =>
    simp only [qe, eval_mkOr, eval_mkNot, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    simp only [qe, eval_mkNot, elim_iff, BoundedFormula.realize_all, ← envOf_snoc, ih]
    push Not
    rfl

/-- The decision procedure for a structure on an ordered field whose terms are linear forms and
whose atoms are linear (in)equalities. -/
def _root_.FODecide.DecisionProcedure.ofLinear (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → QF)
    (hlin : ∀ {n} (t : L.Term (Empty ⊕ Fin n)) (xs : Fin n → K),
      (lin t).eval (envOf xs) = tval xs t)
    (hatom : ∀ {l} (R : L.Relations l) (ls : Fin l → Lin) (ρ : ℕ → K),
      (atom R ls).eval ρ ↔ RelMap R fun i => (ls i).eval ρ) :
    DecisionProcedure L K :=
  DecisionProcedure.ofBool (fun φ => (qe lin atom φ).evalZ) fun φ => by
    rw [evalZ_iff (K := K), ← envOf_zero, qe_iff lin atom hlin hatom φ default]
    change BoundedFormula.Realize φ default default ↔ _
    rw [Subsingleton.elim (default : Empty → K) Empty.elim]

theorem _root_.FODecide.DecisionProcedure.ofLinear_isComplete
    (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → QF)
    (hlin : ∀ {n} (t : L.Term (Empty ⊕ Fin n)) (xs : Fin n → K),
      (lin t).eval (envOf xs) = tval xs t)
    (hatom : ∀ {l} (R : L.Relations l) (ls : Fin l → Lin) (ρ : ℕ → K),
      (atom R ls).eval ρ ↔ RelMap R fun i => (ls i).eval ρ) :
    (DecisionProcedure.ofLinear lin atom hlin hatom).IsComplete :=
  DecisionProcedure.ofBool_isComplete _ _

end FODecide.LinearQE
