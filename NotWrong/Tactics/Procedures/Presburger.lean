/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.LinearQE

/-!
# Presburger arithmetic (Cooper's algorithm)

Quantifier-free formulas `PF` over `ℤ` have atoms `l < 0`, `l = 0` and `d ∣ l` for linear forms
`l` with integer coefficients in de Bruijn-indexed variables. To eliminate `∃ x_0`:

1. Scale every atom so that `x_0` has coefficient `±1` in terms of `y = δ * x_0`, where `δ` is
   the least common multiple of the coefficients of `x_0`, and add the atom `δ ∣ y` (`prep`).
2. With `D` the least common multiple of the moduli of the divisibility atoms in `y`, the formula
   holds for some `y` iff it holds at `-∞` for some `y ∈ [0, D)` (where only the divisibility atoms
   still depend on `y`, periodically), or it holds at `b + j` for a boundary point `b` of an atom
   and `j ∈ [1, D]` (`elim_iff`).

Natural-number quantifiers are integer quantifiers restricted to `0 ≤ x`.
-/

@[expose] public section

namespace FODecide.Presburger

open FirstOrder FirstOrder.Language Structure FODecide.LinearQE

universe u v

/-! ### Linear forms -/

/-- The linear form `h * x_0 + t` with `t` in the variables after `x_0`. -/
def mk0 (h : ℤ) (t : Lin) : Lin := ⟨t.c, h :: t.v⟩

@[simp] theorem head_mk0 (h : ℤ) (t : Lin) : (mk0 h t).head = h := rfl

@[simp] theorem tail_mk0 (h : ℤ) (t : Lin) : (mk0 h t).tail = t := rfl

theorem eval_mk0 (h : ℤ) (t : Lin) (x : ℤ) (ρ : ℕ → ℤ) :
    (mk0 h t).eval (cons x ρ) = h * x + t.eval ρ := by
  rw [Lin.eval_cons, head_mk0, tail_mk0, Int.cast_id]

/-- `l` with `x_0 := s`. -/
def sub0 (s l : Lin) : Lin := (s.smul l.head).add l.tail

theorem eval_sub0 (s l : Lin) (ρ : ℕ → ℤ) : (sub0 s l).eval ρ = l.eval (cons (s.eval ρ) ρ) := by
  rw [sub0, Lin.eval_add, Lin.eval_smul, Lin.eval_cons, Int.cast_id, mul_comm]

/-! ### Quantifier-free formulas -/

/-- Quantifier-free formulas with atoms `l < 0`, `l = 0` and `d ∣ l`. -/
inductive PF
  | tt
  | ff
  | lt (l : Lin)
  | eq (l : Lin)
  | dvd (d : ℕ) (l : Lin)
  | and (p q : PF)
  | or (p q : PF)
  | not (p : PF)

namespace PF

/-- The truth value of a formula. -/
def eval : PF → (ℕ → ℤ) → Prop
  | tt, _ => True
  | ff, _ => False
  | lt l, ρ => l.eval ρ < 0
  | eq l, ρ => l.eval ρ = 0
  | dvd d l, ρ => (d : ℤ) ∣ l.eval ρ
  | and p q, ρ => p.eval ρ ∧ q.eval ρ
  | or p q, ρ => p.eval ρ ∨ q.eval ρ
  | not p, ρ => ¬p.eval ρ

/-- The truth value of a closed formula. -/
def evalZ : PF → Bool
  | tt => true
  | ff => false
  | lt l => decide (l.c < 0)
  | eq l => decide (l.c = 0)
  | dvd d l => decide (l.c % (d : ℤ) = 0)
  | and p q => p.evalZ && q.evalZ
  | or p q => p.evalZ || q.evalZ
  | not p => !p.evalZ

theorem evalZ_iff (φ : PF) : φ.evalZ = true ↔ φ.eval (fun _ => 0) := by
  induction φ with
  | tt => simp [evalZ, eval]
  | ff => simp [evalZ, eval]
  | lt l => simp [evalZ, eval, Lin.eval_zero]
  | eq l => simp [evalZ, eval, Lin.eval_zero]
  | dvd d l =>
    rw [evalZ, eval, Lin.eval_zero, decide_eq_true_iff, Int.cast_id, Int.dvd_iff_emod_eq_zero]
  | and p q ihp ihq => simp [evalZ, eval, ihp, ihq]
  | or p q ihp ihq => simp [evalZ, eval, ihp, ihq]
  | not p ih => rw [evalZ, eval, ← ih]; simp

/-- Disjunction, simplifying constants. -/
def mkOr : PF → PF → PF
  | tt, _ => tt
  | ff, q => q
  | p, ff => p
  | p, q => or p q

/-- Conjunction, simplifying constants. -/
def mkAnd : PF → PF → PF
  | ff, _ => ff
  | tt, q => q
  | p, tt => p
  | p, q => and p q

/-- Negation, simplifying constants. -/
def mkNot : PF → PF
  | tt => ff
  | ff => tt
  | not p => p
  | p => not p

/-- A finite disjunction. -/
def disj (l : List PF) : PF := l.foldr mkOr ff

/-- Whether a linear form is constant. -/
def isConst (l : Lin) : Bool := l.v.all (· = 0)

theorem evalV_of_all {v : List ℤ} (h : v.all (· = 0) = true) (ρ : ℕ → ℤ) : evalV v ρ = 0 := by
  induction v generalizing ρ with
  | nil => rfl
  | cons a v ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [evalV, h.1, ih h.2]

theorem eval_of_isConst {l : Lin} (h : isConst l = true) (ρ : ℕ → ℤ) : l.eval ρ = l.c := by
  simp only [Lin.eval, evalV_of_all h, Int.cast_id, add_zero]

/-- `l < 0`, evaluated when `l` is constant. -/
def mkLt (l : Lin) : PF := if isConst l then (if l.c < 0 then tt else ff) else lt l

/-- `l = 0`, evaluated when `l` is constant. -/
def mkEq (l : Lin) : PF := if isConst l then (if l.c = 0 then tt else ff) else eq l

/-- `d ∣ l`, evaluated when `l` is constant. -/
def mkDvd (d : ℕ) (l : Lin) : PF :=
  if isConst l then (if l.c % (d : ℤ) = 0 then tt else ff) else dvd d l

@[simp] theorem eval_mkOr (p q : PF) (ρ : ℕ → ℤ) : (mkOr p q).eval ρ ↔ p.eval ρ ∨ q.eval ρ := by
  cases p <;> cases q <;> simp [mkOr, eval]

@[simp] theorem eval_mkAnd (p q : PF) (ρ : ℕ → ℤ) :
    (mkAnd p q).eval ρ ↔ p.eval ρ ∧ q.eval ρ := by
  cases p <;> cases q <;> simp [mkAnd, eval]

@[simp] theorem eval_mkNot (p : PF) (ρ : ℕ → ℤ) : (mkNot p).eval ρ ↔ ¬p.eval ρ := by
  cases p <;> simp [mkNot, eval]

@[simp] theorem eval_disj (l : List PF) (ρ : ℕ → ℤ) : (disj l).eval ρ ↔ ∃ p ∈ l, p.eval ρ := by
  induction l with
  | nil => simp [disj, eval]
  | cons p l ih => simp only [disj, List.foldr_cons] at ih ⊢; simp [ih]

@[simp] theorem eval_mkLt (l : Lin) (ρ : ℕ → ℤ) : (mkLt l).eval ρ ↔ l.eval ρ < 0 := by
  unfold mkLt
  split_ifs with h hc
  · simp [eval, eval_of_isConst h, hc]
  · simp [eval, eval_of_isConst h, hc]
  · rfl

@[simp] theorem eval_mkEq (l : Lin) (ρ : ℕ → ℤ) : (mkEq l).eval ρ ↔ l.eval ρ = 0 := by
  unfold mkEq
  split_ifs with h hc
  · simp [eval, eval_of_isConst h, hc]
  · simp [eval, eval_of_isConst h, hc]
  · rfl

@[simp] theorem eval_mkDvd (d : ℕ) (l : Lin) (ρ : ℕ → ℤ) :
    (mkDvd d l).eval ρ ↔ (d : ℤ) ∣ l.eval ρ := by
  unfold mkDvd
  split_ifs with h hc
  · simp only [eval, eval_of_isConst h, true_iff]
    exact Int.dvd_iff_emod_eq_zero.2 hc
  · simp only [eval, eval_of_isConst h, false_iff]
    exact fun hd => hc (Int.dvd_iff_emod_eq_zero.1 hd)
  · rfl

end PF

open PF

/-! ### Substitution -/

/-- The formula with `x_0 := s`. -/
def subst (s : Lin) : PF → PF
  | .tt => .tt
  | .ff => .ff
  | .lt l => mkLt (sub0 s l)
  | .eq l => mkEq (sub0 s l)
  | .dvd d l => mkDvd d (sub0 s l)
  | .and p q => mkAnd (subst s p) (subst s q)
  | .or p q => mkOr (subst s p) (subst s q)
  | .not p => mkNot (subst s p)

theorem eval_subst (s : Lin) (φ : PF) (ρ : ℕ → ℤ) :
    (subst s φ).eval ρ ↔ φ.eval (cons (s.eval ρ) ρ) := by
  induction φ with
  | tt | ff => rfl
  | lt l => simp [subst, eval, eval_sub0]
  | eq l => simp [subst, eval, eval_sub0]
  | dvd d l => simp [subst, eval, eval_sub0]
  | and p q ihp ihq => simp [subst, eval, ihp, ihq]
  | or p q ihp ihq => simp [subst, eval, ihp, ihq]
  | not p ih => simp [subst, eval, ih]

/-! ### Making the coefficients of `x_0` units -/

/-- The least common multiple of a list, with `0` counted as `1`. -/
def lcmList (l : List ℕ) : ℕ := l.foldr (fun a b => Nat.lcm (max a 1) b) 1

theorem lcmList_pos (l : List ℕ) : 0 < lcmList l := by
  induction l with
  | nil => simp [lcmList]
  | cons a l ih =>
    simp only [lcmList, List.foldr_cons] at ih ⊢
    exact Nat.lcm_pos (by omega) ih

theorem dvd_lcmList {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ∣ lcmList l ∨ a = 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [lcmList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · rcases Nat.eq_zero_or_pos a with h0 | h0
      · exact Or.inr h0
      · left
        rw [show max a 1 = a by omega]
        exact Nat.dvd_lcm_left _ _
    · rcases ih h with h' | h'
      · exact Or.inl (h'.trans (Nat.dvd_lcm_right _ _))
      · exact Or.inr h'

/-- The coefficients of `x_0`. -/
def heads : PF → List ℕ
  | .lt l | .eq l | .dvd _ l => [l.head.natAbs]
  | .and p q | .or p q => heads p ++ heads q
  | .not p => heads p
  | .tt | .ff => []

/-- Rescale an atom in which `x_0` has coefficient `a ≠ 0` to coefficient `sign a`, in terms of
`y = δ * x_0`. -/
def scale (δ : ℕ) (l : Lin) : Lin := mk0 l.head.sign (l.tail.smul ((δ / l.head.natAbs : ℕ) : ℤ))

/-- Rescale all atoms to make the coefficient of `x_0` a unit, in terms of `y = δ * x_0`. -/
def normalize (δ : ℕ) : PF → PF
  | .tt => .tt
  | .ff => .ff
  | .lt l => if l.head = 0 then .lt l else .lt (scale δ l)
  | .eq l => if l.head = 0 then .eq l else .eq (scale δ l)
  | .dvd d l =>
    if l.head = 0 then .dvd d l
    else if d = 0 then .eq (scale δ l)
    else .dvd ((δ / l.head.natAbs) * d) (scale δ l)
  | .and p q => .and (normalize δ p) (normalize δ q)
  | .or p q => .or (normalize δ p) (normalize δ q)
  | .not p => .not (normalize δ p)

theorem eval_scale {δ : ℕ} {l : Lin} (hl : l.head ≠ 0) (hδ : l.head.natAbs ∣ δ) (x : ℤ)
    (ρ : ℕ → ℤ) :
    (scale δ l).eval (cons (δ * x) ρ) = ((δ / l.head.natAbs : ℕ) : ℤ) * l.eval (cons x ρ) := by
  obtain ⟨m, hm⟩ := hδ
  have ha : 0 < l.head.natAbs := Int.natAbs_pos.2 hl
  have hdiv : δ / l.head.natAbs = m := by rw [hm, Nat.mul_div_cancel_left _ ha]
  rw [scale, hdiv, eval_mk0, Lin.eval_cons, Lin.eval_smul, hm]
  have := Int.sign_mul_natAbs l.head
  simp only [Int.cast_id, Nat.cast_mul]
  linear_combination (m * x : ℤ) * this

/-- The coefficients of `x_0` in a normalized formula are units, and divisibility atoms in `x_0`
have positive moduli. -/
def NF : PF → Prop
  | .lt l | .eq l => l.head = 0 ∨ l.head = 1 ∨ l.head = -1
  | .dvd d l => l.head = 0 ∨ ((l.head = 1 ∨ l.head = -1) ∧ 0 < d)
  | .and p q | .or p q => NF p ∧ NF q
  | .not p => NF p
  | .tt | .ff => True

theorem sign_cases {a : ℤ} (h : a ≠ 0) : a.sign = 1 ∨ a.sign = -1 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact Or.inl (Int.sign_eq_one_of_pos h)

theorem normalize_spec (δ : ℕ) (φ : PF) (hδ : ∀ a ∈ heads φ, a ≠ 0 → a ∣ δ) (hδ0 : 0 < δ) :
    NF (normalize δ φ) ∧ ∀ x ρ, (normalize δ φ).eval (cons (δ * x) ρ) ↔ φ.eval (cons x ρ) := by
  induction φ with
  | tt | ff => exact ⟨trivial, fun _ _ => Iff.rfl⟩
  | lt l =>
    by_cases h : l.head = 0
    · exact ⟨by simp [normalize, NF, h], fun x ρ => by
        simp [normalize, h, eval, Lin.eval_cons]⟩
    have hd := hδ l.head.natAbs (by simp [heads]) (Int.natAbs_ne_zero.2 h)
    have hm : 0 < δ / l.head.natAbs :=
      Nat.div_pos (Nat.le_of_dvd hδ0 hd) (Int.natAbs_pos.2 h)
    have hm' : (0 : ℤ) < ((δ / l.head.natAbs : ℕ) : ℤ) := by exact_mod_cast hm
    refine ⟨by simpa [normalize, NF, h, scale] using sign_cases h, fun x ρ => ?_⟩
    simp only [normalize, h, ↓reduceIte, eval, eval_scale h hd]
    constructor <;> intro e <;> nlinarith
  | eq l =>
    by_cases h : l.head = 0
    · exact ⟨by simp [normalize, NF, h], fun x ρ => by
        simp [normalize, h, eval, Lin.eval_cons]⟩
    have hd := hδ l.head.natAbs (by simp [heads]) (Int.natAbs_ne_zero.2 h)
    have hm : 0 < δ / l.head.natAbs :=
      Nat.div_pos (Nat.le_of_dvd hδ0 hd) (Int.natAbs_pos.2 h)
    have hm' : (0 : ℤ) < ((δ / l.head.natAbs : ℕ) : ℤ) := by exact_mod_cast hm
    refine ⟨by simpa [normalize, NF, h, scale] using sign_cases h, fun x ρ => ?_⟩
    simp only [normalize, h, ↓reduceIte, eval, eval_scale h hd, mul_eq_zero, hm'.ne', false_or]
  | dvd d l =>
    by_cases h : l.head = 0
    · exact ⟨by simp [normalize, NF, h], fun x ρ => by
        simp [normalize, h, eval, Lin.eval_cons]⟩
    have hd := hδ l.head.natAbs (by simp [heads]) (Int.natAbs_ne_zero.2 h)
    have hm : 0 < δ / l.head.natAbs :=
      Nat.div_pos (Nat.le_of_dvd hδ0 hd) (Int.natAbs_pos.2 h)
    have hm' : (0 : ℤ) < ((δ / l.head.natAbs : ℕ) : ℤ) := by exact_mod_cast hm
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨by simpa [normalize, NF, h, scale] using sign_cases h, fun x ρ => ?_⟩
      simp only [normalize, h, ↓reduceIte, eval, eval_scale h hd, mul_eq_zero, hm'.ne',
        false_or, Nat.cast_zero, zero_dvd_iff]
    refine ⟨by simpa [normalize, NF, h, hd0, scale, Nat.pos_of_ne_zero hd0, hm] using
      sign_cases h, fun x ρ => ?_⟩
    simp only [normalize, h, hd0, ↓reduceIte, eval, eval_scale h hd, Nat.cast_mul]
    exact Int.mul_dvd_mul_iff_left hm'.ne'
  | and p q ihp ihq | or p q ihp ihq =>
    have hp := ihp fun a ha => hδ a (List.mem_append_left _ ha)
    have hq := ihq fun a ha => hδ a (List.mem_append_right _ ha)
    exact ⟨⟨hp.1, hq.1⟩, fun x ρ => by simp only [normalize, eval, hp.2, hq.2]⟩
  | not p ih =>
    have hp := ih hδ
    exact ⟨hp.1, fun x ρ => by simp only [normalize, eval, hp.2]⟩

/-- Make the coefficients of `x_0` units: `∃ x, φ(x)` iff `∃ y, prep φ (y)`. -/
def prep (φ : PF) : PF :=
  .and (.dvd (lcmList (heads φ)) (mk0 1 (Lin.const 0))) (normalize (lcmList (heads φ)) φ)

theorem prep_spec (φ : PF) (ρ : ℕ → ℤ) :
    NF (prep φ) ∧ ((∃ y, (prep φ).eval (cons y ρ)) ↔ ∃ x, φ.eval (cons x ρ)) := by
  have hδ0 := lcmList_pos (heads φ)
  have hn := normalize_spec (lcmList (heads φ)) φ
    (fun a ha hne => (dvd_lcmList ha).resolve_right hne) hδ0
  refine ⟨⟨Or.inr ⟨Or.inl rfl, hδ0⟩, hn.1⟩, ?_⟩
  simp only [prep, eval, eval_mk0, Lin.eval_const, Int.cast_id, one_mul, add_zero]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, h⟩
    exact ⟨k, (hn.2 k ρ).1 h⟩
  · rintro ⟨x, h⟩
    exact ⟨_, dvd_mul_right _ x, (hn.2 x ρ).2 h⟩

/-! ### Cooper's elimination -/

@[simp] theorem eval_cons_int (l : Lin) (x : ℤ) (ρ : ℕ → ℤ) :
    l.eval (cons x ρ) = l.head * x + l.tail.eval ρ := by
  rw [Lin.eval_cons, Int.cast_id]

/-- The moduli of the divisibility atoms in `x_0`. -/
def moduli : PF → List ℕ
  | .dvd d l => if l.head = 0 then [] else [d]
  | .and p q | .or p q => moduli p ++ moduli q
  | .not p => moduli p
  | _ => []

/-- The boundary points of the atoms: `x_0` is one more than (or equal to) one of them where an
atom changes its value. -/
def bpts : PF → List Lin
  | .lt l =>
    if l.head = 1 then [(l.tail.smul (-1)).add (Lin.const (-1))]
    else if l.head = -1 then [l.tail] else []
  | .eq l =>
    if l.head = 1 then [(l.tail.smul (-1)).add (Lin.const (-1)), l.tail.smul (-1)]
    else if l.head = -1 then [l.tail.add (Lin.const (-1)), l.tail] else []
  | .and p q | .or p q => bpts p ++ bpts q
  | .not p => bpts p
  | _ => []

/-- The formula at `x_0 → -∞`, keeping the divisibility atoms. -/
def minf : PF → PF
  | .lt l => if l.head = 1 then .tt else if l.head = -1 then .ff else .lt l
  | .eq l => if l.head = 0 then .eq l else .ff
  | .and p q => .and (minf p) (minf q)
  | .or p q => .or (minf p) (minf q)
  | .not p => .not (minf p)
  | p => p

/-- A quantifier-free formula equivalent to `∃ x_0, ψ`, for `ψ` in `NF`. -/
def cooper (ψ : PF) : PF :=
  mkOr (disj ((List.range (lcmList (moduli ψ))).map fun j : ℕ =>
      subst (Lin.const (j : ℤ)) (minf ψ)))
    (disj ((bpts ψ).flatMap fun b => (List.range (lcmList (moduli ψ))).map fun j : ℕ =>
      subst (b.add (Lin.const ((j : ℤ) + 1))) ψ))

theorem moduli_pos {ψ : PF} (hψ : NF ψ) {d : ℕ} (hd : d ∈ moduli ψ) : 0 < d := by
  induction ψ with
  | dvd d' l =>
    simp only [moduli] at hd
    split_ifs at hd with h
    · simp at hd
    · simp only [List.mem_singleton] at hd
      subst hd
      exact (hψ.resolve_left h).2
  | and p q ihp ihq | or p q ihp ihq =>
    rcases List.mem_append.1 hd with h | h
    exacts [ihp hψ.1 h, ihq hψ.2 h]
  | not p ih => exact ih hψ hd
  | _ => simp [moduli] at hd

theorem dvd_of_moduli {ψ : PF} (hψ : NF ψ) {d : ℕ} (hd : d ∈ moduli ψ) :
    (d : ℤ) ∣ lcmList (moduli ψ) :=
  Int.natCast_dvd_natCast.2 ((dvd_lcmList hd).resolve_right (moduli_pos hψ hd).ne')

/-- Where the divisibility atoms are periodic, `minf` is. -/
theorem minf_congr {ψ : PF} (hψ : NF ψ) {D : ℤ} (hD : ∀ d ∈ moduli ψ, (d : ℤ) ∣ D) {x y : ℤ}
    (hxy : D ∣ x - y) (ρ : ℕ → ℤ) : (minf ψ).eval (cons x ρ) ↔ (minf ψ).eval (cons y ρ) := by
  induction ψ with
  | tt | ff => rfl
  | lt l =>
    have : l.head = 0 ∨ l.head = 1 ∨ l.head = -1 := hψ
    rcases this with h | h | h <;> simp [minf, h, eval]
  | eq l =>
    have : l.head = 0 ∨ l.head = 1 ∨ l.head = -1 := hψ
    rcases this with h | h | h <;> simp [minf, h, eval]
  | dvd d l =>
    simp only [minf, eval, eval_cons_int]
    by_cases h : l.head = 0
    · simp [h]
    have hd : (d : ℤ) ∣ l.head * (x - y) :=
      ((hD d (by simp [moduli, h])).trans hxy).mul_left _
    rw [show l.head * x + l.tail.eval ρ = l.head * y + l.tail.eval ρ + l.head * (x - y) by ring]
    exact dvd_add_left hd
  | and p q ihp ihq =>
    simp only [minf, eval]
    rw [ihp hψ.1 fun d hd => hD d (List.mem_append_left _ hd),
      ihq hψ.2 fun d hd => hD d (List.mem_append_right _ hd)]
  | or p q ihp ihq =>
    simp only [minf, eval]
    rw [ihp hψ.1 fun d hd => hD d (List.mem_append_left _ hd),
      ihq hψ.2 fun d hd => hD d (List.mem_append_right _ hd)]
  | not p ih => simp only [minf, eval]; rw [ih hψ hD]

theorem neg_one_eq_one_eq : ((-1 : ℤ) = 1) = False := by decide

/-- Below all boundary points, `ψ` agrees with `minf ψ`. -/
theorem eval_minf {ψ : PF} (hψ : NF ψ) {y : ℤ} (ρ : ℕ → ℤ)
    (hy : ∀ b ∈ bpts ψ, y < b.eval ρ) : ψ.eval (cons y ρ) ↔ (minf ψ).eval (cons y ρ) := by
  induction ψ with
  | tt | ff => rfl
  | lt l =>
    have : l.head = 0 ∨ l.head = 1 ∨ l.head = -1 := hψ
    rcases this with h | h | h
    · simp [minf, h, eval]
    · have := hy ((l.tail.smul (-1)).add (Lin.const (-1))) (by simp [bpts, h])
      simp only [Lin.eval_add, Lin.eval_smul, Lin.eval_const, Int.cast_id] at this
      simp only [minf, h, ↓reduceIte, eval, eval_cons_int, iff_true, neg_one_eq_one_eq]
      omega
    · have := hy l.tail (by simp [bpts, h])
      simp only [minf, h, ↓reduceIte, eval, eval_cons_int, iff_false, neg_one_eq_one_eq,
        one_ne_zero, neg_eq_zero, not_lt]
      omega
  | eq l =>
    have : l.head = 0 ∨ l.head = 1 ∨ l.head = -1 := hψ
    rcases this with h | h | h
    · simp [minf, h, eval]
    · have := hy ((l.tail.smul (-1)).add (Lin.const (-1))) (by simp [bpts, h])
      simp only [Lin.eval_add, Lin.eval_smul, Lin.eval_const, Int.cast_id] at this
      simp only [minf, h, ↓reduceIte, eval, eval_cons_int, iff_false, neg_one_eq_one_eq,
        one_ne_zero, neg_eq_zero, not_lt]
      omega
    · have := hy (l.tail.add (Lin.const (-1))) (by simp [bpts, h])
      simp only [Lin.eval_add, Lin.eval_const, Int.cast_id] at this
      simp only [minf, h, ↓reduceIte, eval, eval_cons_int, iff_false, neg_one_eq_one_eq,
        one_ne_zero, neg_eq_zero, not_lt]
      omega
  | dvd d l => rfl
  | and p q ihp ihq =>
    simp only [minf, eval]
    rw [ihp hψ.1 fun b hb => hy b (List.mem_append_left _ hb),
      ihq hψ.2 fun b hb => hy b (List.mem_append_right _ hb)]
  | or p q ihp ihq =>
    simp only [minf, eval]
    rw [ihp hψ.1 fun b hb => hy b (List.mem_append_left _ hb),
      ihq hψ.2 fun b hb => hy b (List.mem_append_right _ hb)]
  | not p ih => simp only [minf, eval]; rw [ih hψ hy]

/-- Away from the windows `(b, b + D]`, `ψ` is periodic. -/
theorem eval_sub_D {ψ : PF} (hψ : NF ψ) {D : ℤ} (hD0 : 0 < D)
    (hD : ∀ d ∈ moduli ψ, (d : ℤ) ∣ D) {x : ℤ} (ρ : ℕ → ℤ)
    (hx : ∀ b ∈ bpts ψ, x ≤ b.eval ρ ∨ b.eval ρ + D < x) :
    ψ.eval (cons x ρ) ↔ ψ.eval (cons (x - D) ρ) := by
  induction ψ with
  | tt | ff => rfl
  | lt l =>
    have : l.head = 0 ∨ l.head = 1 ∨ l.head = -1 := hψ
    rcases this with h | h | h
    · simp [h, eval]
    · have := hx ((l.tail.smul (-1)).add (Lin.const (-1))) (by simp [bpts, h])
      simp only [Lin.eval_add, Lin.eval_smul, Lin.eval_const, Int.cast_id] at this
      simp only [h, eval, eval_cons_int]
      omega
    · have := hx l.tail (by simp [bpts, h])
      simp only [h, eval, eval_cons_int]
      omega
  | eq l =>
    have : l.head = 0 ∨ l.head = 1 ∨ l.head = -1 := hψ
    rcases this with h | h | h
    · simp [h, eval]
    · have h1 := hx ((l.tail.smul (-1)).add (Lin.const (-1))) (by simp [bpts, h])
      have h2 := hx (l.tail.smul (-1)) (by simp [bpts, h])
      simp only [Lin.eval_add, Lin.eval_smul, Lin.eval_const, Int.cast_id] at h1 h2
      simp only [h, eval, eval_cons_int]
      omega
    · have h1 := hx (l.tail.add (Lin.const (-1))) (by simp [bpts, h])
      have h2 := hx l.tail (by simp [bpts, h])
      simp only [Lin.eval_add, Lin.eval_const, Int.cast_id] at h1 h2
      simp only [h, eval, eval_cons_int]
      omega
  | dvd d l =>
    simp only [eval, eval_cons_int]
    by_cases h : l.head = 0
    · simp [h]
    have hd : (d : ℤ) ∣ l.head * D := (hD d (by simp [moduli, h])).mul_left _
    rw [show l.head * x + l.tail.eval ρ = l.head * (x - D) + l.tail.eval ρ + l.head * D by ring]
    exact dvd_add_left hd
  | and p q ihp ihq =>
    simp only [eval]
    rw [ihp hψ.1 (fun d hd => hD d (List.mem_append_left _ hd))
        fun b hb => hx b (List.mem_append_left _ hb),
      ihq hψ.2 (fun d hd => hD d (List.mem_append_right _ hd))
        fun b hb => hx b (List.mem_append_right _ hb)]
  | or p q ihp ihq =>
    simp only [eval]
    rw [ihp hψ.1 (fun d hd => hD d (List.mem_append_left _ hd))
        fun b hb => hx b (List.mem_append_left _ hb),
      ihq hψ.2 (fun d hd => hD d (List.mem_append_right _ hd))
        fun b hb => hx b (List.mem_append_right _ hb)]
  | not p ih => simp only [eval]; rw [ih hψ hD hx]

theorem exists_lt_all (R : List ℤ) : ∃ x, ∀ r ∈ R, x < r := by
  induction R with
  | nil => exact ⟨0, by simp⟩
  | cons a R ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨min x (a - 1), fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · omega
    · have := hx r hr; omega

/-- **Cooper's theorem.** -/
theorem cooper_iff {ψ : PF} (hψ : NF ψ) (ρ : ℕ → ℤ) :
    (cooper ψ).eval ρ ↔ ∃ x, ψ.eval (cons x ρ) := by
  have hD0' := lcmList_pos (moduli ψ)
  have hD : ∀ d ∈ moduli ψ, (d : ℤ) ∣ (lcmList (moduli ψ) : ℤ) := fun d hd => dvd_of_moduli hψ hd
  simp only [cooper, eval_mkOr, eval_disj, List.mem_map, List.mem_range, List.mem_flatMap]
  generalize lcmList (moduli ψ) = D at hD0' hD ⊢
  have hD0 : (0 : ℤ) < D := by exact_mod_cast hD0'
  obtain ⟨z, hz⟩ := exists_lt_all ((bpts ψ).map fun b => b.eval ρ)
  have hz' : ∀ b ∈ bpts ψ, z < b.eval ρ := fun b hb => hz _ (List.mem_map_of_mem hb)
  -- every value is congruent to one below all boundary points
  have hlow : ∀ x : ℤ, x - D * (x - z).toNat ≤ z := fun x => by
    have : (x - z) ≤ (x - z).toNat := Int.self_le_toNat _
    have : (0 : ℤ) ≤ (x - z).toNat := by positivity
    nlinarith
  constructor
  · rintro (⟨_, ⟨j, hj, rfl⟩, h⟩ | ⟨_, ⟨b, hb, j, hj, rfl⟩, h⟩)
    · rw [eval_subst, Lin.eval_const, Int.cast_id] at h
      refine ⟨_, (eval_minf hψ ρ fun b hb => lt_of_le_of_lt (hlow j) (hz' b hb)).2
        ((minf_congr hψ hD ⟨((j : ℤ) - z).toNat, by ring⟩ ρ).1 h)⟩
    · exact ⟨_, (eval_subst _ _ _).1 h⟩
  · rintro ⟨x, hx⟩
    -- descend by steps of `D` until a window is hit or all boundary points are passed
    have key : ∀ n : ℕ, ψ.eval (cons (x - D * n) ρ) ∨
        ∃ b ∈ bpts ψ, ∃ j < D, ψ.eval (cons (b.eval ρ + (j + 1)) ρ) := by
      intro n
      induction n with
      | zero => left; simpa using hx
      | succ n ih =>
        rcases ih with ih | ih
        · by_cases hw : ∀ b ∈ bpts ψ, x - D * n ≤ b.eval ρ ∨ b.eval ρ + D < x - D * n
          · left
            have := (eval_sub_D hψ hD0 hD ρ hw).1 ih
            rw [show x - D * ((n + 1 : ℕ) : ℤ) = x - D * n - D by push_cast; ring]
            exact this
          · push Not at hw
            obtain ⟨b, hb, h1, h2⟩ := hw
            right
            refine ⟨b, hb, (x - D * n - b.eval ρ - 1).toNat, by omega, ?_⟩
            rw [show b.eval ρ + (((x - D * n - b.eval ρ - 1).toNat : ℕ) + 1 : ℤ) = x - D * n by
              omega]
            exact ih
        · exact Or.inr ih
    rcases key (x - z).toNat with h | ⟨b, hb, j, hj, h⟩
    · left
      have hm := (eval_minf hψ ρ fun b hb => lt_of_le_of_lt (hlow x) (hz' b hb)).1 h
      generalize x - D * (x - z).toNat = y at hm
      have h1 := Int.emod_lt_of_pos y hD0
      have h2 := Int.emod_nonneg y hD0.ne'
      refine ⟨_, ⟨(y % D).toNat, by omega, rfl⟩, ?_⟩
      rw [eval_subst, Lin.eval_const, Int.cast_id, Int.toNat_of_nonneg h2]
      exact (minf_congr hψ hD ⟨y / D, by rw [Int.emod_def]; ring⟩ ρ).1 hm
    · right
      refine ⟨_, ⟨b, hb, j, hj, rfl⟩, ?_⟩
      rw [eval_subst, Lin.eval_add, Lin.eval_const, Int.cast_id]
      exact h

/-- A quantifier-free formula equivalent to `∃ x_0, φ`. -/
def elimEx (φ : PF) : PF := cooper (prep φ)

theorem elimEx_iff (φ : PF) (ρ : ℕ → ℤ) : (elimEx φ).eval ρ ↔ ∃ x, φ.eval (cons x ρ) := by
  rw [elimEx, cooper_iff (prep_spec φ ρ).1, (prep_spec φ ρ).2]

/-! ### Deciding first-order sentences -/

variable {L : FirstOrder.Language.{u, v}}

/-- Translate a formula, eliminating its quantifiers; quantified variables range over the
integers satisfying `dom`. -/
def qe (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → PF) (dom : PF) :
    ∀ {n}, L.BoundedFormula Empty n → PF
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => mkEq ((lin t₁).sub (lin t₂))
  | _, .rel R ts => atom R fun i => lin (ts i)
  | _, .imp φ ψ => mkOr (mkNot (qe lin atom dom φ)) (qe lin atom dom ψ)
  | _, .all φ => mkNot (elimEx (mkAnd dom (mkNot (qe lin atom dom φ))))

variable {M : Type*} [L.Structure M]

/-- The hypotheses under which `qe` is correct for a structure `M` embedded in `ℤ` by `e`. -/
structure Spec (e : M → ℤ) (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → PF) (dom : PF) : Prop where
  inj : Function.Injective e
  dom_iff : ∀ z ρ, dom.eval (cons z ρ) ↔ ∃ m, e m = z
  lin_eval : ∀ {n} (t : L.Term (Empty ⊕ Fin n)) (xs : Fin n → M),
    (lin t).eval (envOf (e ∘ xs)) = e (tval xs t)
  atom_iff : ∀ {n l} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) (xs : Fin n → M),
    (atom R fun i => lin (ts i)).eval (envOf (e ∘ xs)) ↔ RelMap R fun i => tval xs (ts i)

theorem qe_iff {e : M → ℤ} {lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin}
    {atom : ∀ {l}, L.Relations l → (Fin l → Lin) → PF} {dom : PF} (h : Spec e lin atom dom)
    {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → M) :
    (qe lin atom dom φ).eval (envOf (e ∘ xs)) ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [qe, eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [qe, eval_mkEq, Lin.eval_sub, h.lin_eval, sub_eq_zero, h.inj.eq_iff]
    rfl
  | rel R ts => exact h.atom_iff R ts xs
  | imp φ ψ ihφ ihψ =>
    simp only [qe, eval_mkOr, eval_mkNot, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    simp only [qe, eval_mkNot, elimEx_iff, eval_mkAnd, h.dom_iff, BoundedFormula.realize_all]
    constructor
    · intro hx m
      by_contra hm
      refine hx ⟨e m, ⟨m, rfl⟩, ?_⟩
      rwa [← envOf_snoc, ← Fin.comp_snoc, ih]
    · rintro hx ⟨_, ⟨m, rfl⟩, hm⟩
      rw [← envOf_snoc, ← Fin.comp_snoc, ih] at hm
      exact hm (hx m)

/-- The decision procedure for a structure embedded in `ℤ` whose terms are linear forms and whose
atoms are Presburger formulas. -/
def _root_.FODecide.DecisionProcedure.ofPresburger (e : M → ℤ)
    (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → PF) (dom : PF) (h : Spec e lin atom dom) :
    DecisionProcedure L M :=
  DecisionProcedure.ofBool (fun φ => (qe lin atom dom φ).evalZ) fun φ => by
    rw [evalZ_iff, show (fun _ => (0 : ℤ)) = envOf (e ∘ (default : Fin 0 → M)) by
      rw [Subsingleton.elim (e ∘ (default : Fin 0 → M)) default]; exact envOf_zero.symm,
      qe_iff h]
    change BoundedFormula.Realize φ default default ↔ _
    rw [Subsingleton.elim (default : Empty → M) Empty.elim]

theorem _root_.FODecide.DecisionProcedure.ofPresburger_isComplete (e : M → ℤ)
    (lin : ∀ {n}, L.Term (Empty ⊕ Fin n) → Lin)
    (atom : ∀ {l}, L.Relations l → (Fin l → Lin) → PF) (dom : PF) (h : Spec e lin atom dom) :
    (DecisionProcedure.ofPresburger e lin atom dom h).IsComplete :=
  DecisionProcedure.ofBool_isComplete _ _

end FODecide.Presburger
