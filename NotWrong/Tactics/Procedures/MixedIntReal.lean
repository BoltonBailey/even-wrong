/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.Presburger
public import EvenWrong.Tactics.Languages

/-!
# Mixed integer-real arithmetic: `Th(ℝ, 0, 1, +, ≤, ℤ)`

Following Weispfenning, every real `x` is split as `⌊x⌋ + fract x`. A linear atom
`c + ∑ v_i x_i ≤ 0` becomes `I + s ≤ 0` with `I = c + ∑ v_i ⌊x_i⌋ ∈ ℤ` and `s = ∑ v_i fract x_i`,
and `|s| ≤ A = ∑ |v_i|`; so the atom holds iff `I < -A`, or `I = j` and `s + j ≤ 0` for some
`j ∈ [-A, A]`. Formulas are kept as *separated* disjunctive normal forms: disjunctions of
conjunctions of a Presburger formula in the integer parts and a linear formula in the fractional
parts. Then `∃ x` distributes over the disjunction and splits as `∃ n : ℤ` (Cooper's algorithm,
`Presburger.elimEx`) and `∃ r ∈ [0, 1)` (Ferrante–Rackoff, `LinearQE.elim`).
-/

@[expose] public section

namespace FODecide.MixedIntReal

open FirstOrder FirstOrder.Language Structure FODecide.LinearQE FODecide.Presburger
  FODecide.Theories

/-! ### Separated disjunctive normal forms -/

/-- A disjunction of conjunctions `α ∧ β` of a formula `α` in the integer parts and a formula
`β` in the fractional parts. -/
abbrev SF := List (PF × QF)

namespace SF

/-- The meaning, with integer parts `σ` and fractional parts `τ`. -/
def eval (φ : SF) (σ : ℕ → ℤ) (τ : ℕ → ℝ) : Prop := ∃ p ∈ φ, p.1.eval σ ∧ p.2.eval τ

/-- The truth value of a closed formula. -/
def evalZ (φ : SF) : Bool := φ.any fun p => p.1.evalZ && p.2.evalZ

/-- Conjunction. -/
def and (a b : SF) : SF := a.flatMap fun p => b.map fun q => (PF.mkAnd p.1 q.1, QF.and p.2 q.2)

/-- `0 ≤ x_0 < 1`. -/
def frac0 : QF := QF.and (QF.mkLe ((Lin.var 0).smul (-1))) (QF.mkLt ((Lin.var 0).sub (Lin.const 1)))

/-- `∃ x_0`. -/
def ex (φ : SF) : SF := φ.map fun p => (elimEx p.1, elim (QF.and frac0 p.2))

@[simp] theorem eval_nil (σ : ℕ → ℤ) (τ : ℕ → ℝ) : SF.eval [] σ τ ↔ False := by simp [eval]

@[simp] theorem eval_append (a b : SF) (σ : ℕ → ℤ) (τ : ℕ → ℝ) :
    SF.eval (a ++ b) σ τ ↔ a.eval σ τ ∨ b.eval σ τ := by
  simp only [eval, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    exacts [Or.inl ⟨p, hp, h⟩, Or.inr ⟨p, hp, h⟩]
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    exacts [⟨p, Or.inl hp, h⟩, ⟨p, Or.inr hp, h⟩]

@[simp] theorem eval_and (a b : SF) (σ : ℕ → ℤ) (τ : ℕ → ℝ) :
    (SF.and a b).eval σ τ ↔ a.eval σ τ ∧ b.eval σ τ := by
  simp only [eval, SF.and, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, h1, h2⟩
    simp only [PF.eval_mkAnd, QF.eval] at h1 h2
    exact ⟨⟨p, hp, h1.1, h2.1⟩, ⟨q, hq, h1.2, h2.2⟩⟩
  · rintro ⟨⟨p, hp, h1⟩, ⟨q, hq, h2⟩⟩
    refine ⟨_, ⟨p, hp, q, hq, rfl⟩, ?_⟩
    simp only [PF.eval_mkAnd, QF.eval]
    exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

theorem eval_frac0 (x : ℝ) (τ : ℕ → ℝ) : frac0.eval (cons x τ) ↔ 0 ≤ x ∧ x < 1 := by
  simp only [frac0, QF.eval, QF.eval_mkLe, QF.eval_mkLt, Lin.eval_smul, Lin.eval_sub,
    Lin.eval_var, Lin.eval_const, cons]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> push_cast at * <;> linarith

theorem eval_ex (φ : SF) (σ : ℕ → ℤ) (τ : ℕ → ℝ) :
    (ex φ).eval σ τ ↔ ∃ n : ℤ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ φ.eval (cons n σ) (cons r τ) := by
  simp only [ex, eval, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩
    obtain ⟨n, hn⟩ := (elimEx_iff _ _).1 h1
    obtain ⟨r, hr⟩ := (elim_iff _ _).1 h2
    rw [QF.eval, eval_frac0] at hr
    exact ⟨n, r, hr.1.1, hr.1.2, p, hp, hn, hr.2⟩
  · rintro ⟨n, r, h0, h1, p, hp, hn, hr⟩
    refine ⟨_, ⟨p, hp, rfl⟩, (elimEx_iff _ _).2 ⟨n, hn⟩, (elim_iff _ _).2 ⟨r, ?_⟩⟩
    rw [QF.eval, eval_frac0]
    exact ⟨⟨h0, h1⟩, hr⟩

theorem evalZ_iff (φ : SF) : φ.evalZ = true ↔ φ.eval (fun _ => 0) (fun _ => 0) := by
  simp only [evalZ, List.any_eq_true, Bool.and_eq_true, PF.evalZ_iff, QF.evalZ_iff (K := ℝ), eval]

end SF

/-! ### Atoms -/

/-- `A = ∑ |v_i|`, a bound on `∑ v_i x_i` for `x_i ∈ [0, 1)`. -/
def bound (l : Lin) : ℕ := (l.v.map Int.natAbs).sum

/-- The candidates `j ∈ [-A, A]` for the integer part. -/
def cands (A : ℕ) : List ℤ := (List.range (2 * A + 1)).map fun k : ℕ => (k : ℤ) - A

theorem mem_cands {A : ℕ} {j : ℤ} : j ∈ cands A ↔ -A ≤ j ∧ j ≤ A := by
  simp only [cands, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(j + A).toNat, by omega, by omega⟩

/-- The integer part `c + ∑ v_i ⌊x_i⌋ - j`. -/
def ipart (l : Lin) (j : ℤ) : Lin := ⟨l.c - j, l.v⟩

/-- The fractional part `∑ v_i (fract x_i) + j`. -/
def fpart (l : Lin) (j : ℤ) : Lin := ⟨j, l.v⟩

/-- `l ≤ 0`. -/
def atomLe (l : Lin) : SF :=
  (PF.mkLt (ipart l (-(bound l : ℤ))), QF.tt) ::
    (cands (bound l)).map fun j => (PF.mkEq (ipart l j), QF.mkLe (fpart l j))

/-- `l < 0`. -/
def atomLt (l : Lin) : SF :=
  (PF.mkLt (ipart l (-(bound l : ℤ))), QF.tt) ::
    (cands (bound l)).map fun j => (PF.mkEq (ipart l j), QF.mkLt (fpart l j))

/-- `l = 0`. -/
def atomEq (l : Lin) : SF := (cands (bound l)).map fun j => (PF.mkEq (ipart l j), QF.mkEq (fpart l j))

/-- `l ∈ ℤ`. -/
def atomInt (l : Lin) : SF := (cands (bound l)).map fun j => (PF.tt, QF.mkEq (fpart l j))

/-- A finite conjunction. -/
def qconj (l : List QF) : QF := l.foldr QF.and QF.tt

theorem eval_qconj (l : List QF) (τ : ℕ → ℝ) : (qconj l).eval τ ↔ ∀ q ∈ l, q.eval τ := by
  induction l with
  | nil => simp [qconj, QF.eval]
  | cons q l ih => simp only [qconj, List.foldr_cons] at ih ⊢; simp [QF.eval, ih]

/-- `l ∉ ℤ`. -/
def atomNInt (l : Lin) : SF :=
  [(PF.tt, qconj ((cands (bound l)).map fun j => QF.mkNot (QF.mkEq (fpart l j))))]

theorem atomNInt_iff (l : Lin) (σ : ℕ → ℤ) (τ : ℕ → ℝ) :
    (atomNInt l).eval σ τ ↔ ¬(atomInt l).eval σ τ := by
  simp [atomNInt, atomInt, SF.eval, eval_qconj, PF.eval]

theorem evalV_cast (v : List ℤ) (σ : ℕ → ℤ) :
    ((evalV v σ : ℤ) : ℝ) = evalV v fun j => (σ j : ℝ) := by
  induction v generalizing σ with
  | nil => simp [evalV]
  | cons a v ih => simp [evalV, ih]

theorem evalV_add (v : List ℤ) (ρ τ : ℕ → ℝ) :
    evalV v (fun j => ρ j + τ j) = evalV v ρ + evalV v τ := by
  induction v generalizing ρ τ with
  | nil => simp [evalV]
  | cons a v ih => simp only [evalV, ih]; ring

theorem abs_evalV_le (v : List ℤ) (τ : ℕ → ℝ) (hτ : ∀ j, 0 ≤ τ j ∧ τ j < 1) :
    |evalV v τ| ≤ ((v.map Int.natAbs).sum : ℕ) := by
  induction v generalizing τ with
  | nil => simp [evalV]
  | cons a v ih =>
    simp only [evalV, List.map_cons, List.sum_cons, Nat.cast_add]
    have h1 := ih (fun i => τ (i + 1)) fun j => hτ (j + 1)
    have h2 : |(a : ℝ) * τ 0| ≤ (a.natAbs : ℝ) := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      have := hτ 0
      exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg this.1]; exact this.2.le)
    exact (abs_add_le _ _).trans (add_le_add h2 h1)

/-- The value of `l` at `σ + τ`, split into its integer and fractional parts. -/
theorem eval_split (l : Lin) (σ : ℕ → ℤ) (τ : ℕ → ℝ) (j : ℤ) :
    l.eval (fun i => (σ i : ℝ) + τ i) = ((ipart l j).eval σ : ℤ) + (fpart l j).eval τ := by
  simp only [Lin.eval, ipart, fpart, evalV_add, ← evalV_cast]
  push_cast
  ring

/-- Real environments with integer parts `σ` and fractional parts `τ`. -/
def Split (σ : ℕ → ℤ) (τ : ℕ → ℝ) : Prop := ∀ j, 0 ≤ τ j ∧ τ j < 1

theorem atomLe_iff (l : Lin) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (atomLe l).eval σ τ ↔ l.eval (fun i => (σ i : ℝ) + τ i) ≤ 0 := by
  have hb := abs_evalV_le l.v τ hτ
  have e0 : l.eval (fun i => (σ i : ℝ) + τ i) = ((l.c + evalV l.v σ : ℤ) : ℝ) + evalV l.v τ := by
    simp only [Lin.eval, evalV_add, ← evalV_cast]
    push_cast
    ring
  set A := (l.v.map Int.natAbs).sum
  rw [e0]
  simp only [atomLe, SF.eval, List.mem_cons, List.mem_map, bound]
  rw [abs_le] at hb
  constructor
  · rintro ⟨p, hp | ⟨j, hj, rfl⟩, h1, h2⟩
    · subst hp
      simp only [PF.eval_mkLt, ipart, Lin.eval, Int.cast_id] at h1
      have : ((l.c + evalV l.v σ : ℤ) : ℝ) + A < 0 := by exact_mod_cast (by omega)
      push_cast at this ⊢
      linarith [hb.2]
    · simp only [PF.eval_mkEq, QF.eval_mkLe, ipart, fpart, Lin.eval, Int.cast_id] at h1 h2
      have h3 : ((l.c + evalV l.v σ : ℤ) : ℝ) = j := by
        rw [show l.c + evalV l.v σ = j by omega]
      linarith
  · intro h
    by_cases hI : l.c + evalV l.v σ < -(A : ℤ)
    · refine ⟨_, Or.inl rfl, ?_, trivial⟩
      simp only [PF.eval_mkLt, ipart, Lin.eval, Int.cast_id]
      omega
    · have hup : l.c + evalV l.v σ ≤ (A : ℤ) := by
        have : ((l.c + evalV l.v σ : ℤ) : ℝ) ≤ A := by linarith [hb.1]
        exact_mod_cast this
      refine ⟨_, Or.inr ⟨l.c + evalV l.v σ, mem_cands.2 ⟨by omega, hup⟩, rfl⟩, ?_, ?_⟩
      · simp [ipart, Lin.eval]
      · simp only [QF.eval_mkLe, fpart, Lin.eval]
        push_cast at h ⊢
        linarith

theorem atomLt_iff (l : Lin) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (atomLt l).eval σ τ ↔ l.eval (fun i => (σ i : ℝ) + τ i) < 0 := by
  have hb := abs_evalV_le l.v τ hτ
  have e0 : l.eval (fun i => (σ i : ℝ) + τ i) = ((l.c + evalV l.v σ : ℤ) : ℝ) + evalV l.v τ := by
    simp only [Lin.eval, evalV_add, ← evalV_cast]
    push_cast
    ring
  set A := (l.v.map Int.natAbs).sum
  rw [e0]
  simp only [atomLt, SF.eval, List.mem_cons, List.mem_map, bound]
  rw [abs_le] at hb
  constructor
  · rintro ⟨p, hp | ⟨j, hj, rfl⟩, h1, h2⟩
    · subst hp
      simp only [PF.eval_mkLt, ipart, Lin.eval, Int.cast_id] at h1
      have : ((l.c + evalV l.v σ : ℤ) : ℝ) + A < 0 := by exact_mod_cast (by omega)
      push_cast at this ⊢
      linarith [hb.2]
    · simp only [PF.eval_mkEq, QF.eval_mkLt, ipart, fpart, Lin.eval, Int.cast_id] at h1 h2
      have h3 : ((l.c + evalV l.v σ : ℤ) : ℝ) = j := by
        rw [show l.c + evalV l.v σ = j by omega]
      linarith
  · intro h
    by_cases hI : l.c + evalV l.v σ < -(A : ℤ)
    · refine ⟨_, Or.inl rfl, ?_, trivial⟩
      simp only [PF.eval_mkLt, ipart, Lin.eval, Int.cast_id]
      omega
    · have hup : l.c + evalV l.v σ ≤ (A : ℤ) := by
        have : ((l.c + evalV l.v σ : ℤ) : ℝ) ≤ A := by linarith [hb.1]
        exact_mod_cast this
      refine ⟨_, Or.inr ⟨l.c + evalV l.v σ, mem_cands.2 ⟨by omega, hup⟩, rfl⟩, ?_, ?_⟩
      · simp [ipart, Lin.eval]
      · simp only [QF.eval_mkLt, fpart, Lin.eval]
        push_cast at h ⊢
        linarith

theorem atomEq_iff (l : Lin) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (atomEq l).eval σ τ ↔ l.eval (fun i => (σ i : ℝ) + τ i) = 0 := by
  have hb := abs_evalV_le l.v τ hτ
  have e0 : l.eval (fun i => (σ i : ℝ) + τ i) = ((l.c + evalV l.v σ : ℤ) : ℝ) + evalV l.v τ := by
    simp only [Lin.eval, evalV_add, ← evalV_cast]
    push_cast
    ring
  set A := (l.v.map Int.natAbs).sum
  rw [e0]
  simp only [atomEq, SF.eval, List.mem_map, bound]
  rw [abs_le] at hb
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h1, h2⟩
    simp only [PF.eval_mkEq, QF.eval_mkEq, ipart, fpart, Lin.eval, Int.cast_id] at h1 h2
    have h3 : ((l.c + evalV l.v σ : ℤ) : ℝ) = j := by
      rw [show l.c + evalV l.v σ = j by omega]
    linarith
  · intro h
    have hup : l.c + evalV l.v σ ≤ (A : ℤ) := by
      have : ((l.c + evalV l.v σ : ℤ) : ℝ) ≤ A := by linarith [hb.1]
      exact_mod_cast this
    have hlo : -(A : ℤ) ≤ l.c + evalV l.v σ := by
      have : -(A : ℝ) ≤ ((l.c + evalV l.v σ : ℤ) : ℝ) := by linarith [hb.2]
      exact_mod_cast this
    refine ⟨_, ⟨l.c + evalV l.v σ, mem_cands.2 ⟨hlo, hup⟩, rfl⟩, ?_, ?_⟩
    · simp [ipart, Lin.eval]
    · simp only [QF.eval_mkEq, fpart, Lin.eval]
      push_cast at h ⊢
      linarith

theorem atomInt_iff (l : Lin) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (atomInt l).eval σ τ ↔ ∃ k : ℤ, l.eval (fun i => (σ i : ℝ) + τ i) = k := by
  have hb := abs_evalV_le l.v τ hτ
  have e0 : l.eval (fun i => (σ i : ℝ) + τ i) = ((l.c + evalV l.v σ : ℤ) : ℝ) + evalV l.v τ := by
    simp only [Lin.eval, evalV_add, ← evalV_cast]
    push_cast
    ring
  set A := (l.v.map Int.natAbs).sum
  rw [e0]
  simp only [atomInt, SF.eval, List.mem_map, bound]
  rw [abs_le] at hb
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, -, h2⟩
    simp only [QF.eval_mkEq, fpart, Lin.eval] at h2
    exact ⟨l.c + evalV l.v σ - j, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    have hs : evalV l.v τ = ((k - (l.c + evalV l.v σ) : ℤ) : ℝ) := by push_cast at hk ⊢; linarith
    set j := k - (l.c + evalV l.v σ)
    have hup : j ≤ (A : ℤ) := by
      have : (j : ℝ) ≤ A := by rw [← hs]; exact hb.2
      exact_mod_cast this
    have hlo : -(A : ℤ) ≤ j := by
      have : -(A : ℝ) ≤ j := by rw [← hs]; exact hb.1
      exact_mod_cast this
    refine ⟨_, ⟨-j, mem_cands.2 ⟨by omega, by omega⟩, rfl⟩, trivial, ?_⟩
    simp only [QF.eval_mkEq, fpart, Lin.eval, hs]
    push_cast
    ring

/-! ### Formulas -/

/-- Atoms in the reals. -/
inductive Atom
  | le (l : Lin)
  | lt (l : Lin)
  | eq (l : Lin)
  | int (l : Lin)

/-- The meaning of an atom. -/
def Atom.eval : Atom → (ℕ → ℝ) → Prop
  | le l, ρ => l.eval ρ ≤ 0
  | lt l, ρ => l.eval ρ < 0
  | eq l, ρ => l.eval ρ = 0
  | int l, ρ => ∃ k : ℤ, l.eval ρ = k

/-- The truth value of a closed atom. -/
def Atom.evalZ : Atom → Bool
  | le l => decide (l.c ≤ 0)
  | lt l => decide (l.c < 0)
  | eq l => decide (l.c = 0)
  | int _ => true

/-- An atom (if `s`) or its negation (if not `s`), as a separated normal form. -/
def atomSF : Bool → Atom → SF
  | true, .le l => atomLe l
  | false, .le l => atomLt (l.smul (-1))
  | true, .lt l => atomLt l
  | false, .lt l => atomLe (l.smul (-1))
  | true, .eq l => atomEq l
  | false, .eq l => atomLt l ++ atomLt (l.smul (-1))
  | true, .int l => atomInt l
  | false, .int l => atomNInt l

theorem atomSF_iff (s : Bool) (a : Atom) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (atomSF s a).eval σ τ ↔ (a.eval (fun i => (σ i : ℝ) + τ i) ↔ s = true) := by
  cases s <;> cases a <;>
    simp only [atomSF, Atom.eval, atomLe_iff _ hτ, atomLt_iff _ hτ, atomEq_iff _ hτ,
      atomInt_iff _ hτ, atomNInt_iff, SF.eval_append, Lin.eval_smul, iff_true, iff_false,
      Bool.false_eq_true]
  all_goals push_cast
  · constructor
    · intro h; linarith
    · intro h; push Not at h; linarith
  · constructor
    · intro h; linarith
    · intro h; push Not at h; linarith
  · constructor
    · rintro (h | h) h' <;> linarith
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)

/-- Quantifier-free formulas over the reals, mixing atoms in the reals, Presburger formulas in
the integer parts and linear formulas in the fractional parts. -/
inductive MF
  | tt
  | ff
  | atom (a : Atom)
  | P (α : PF)
  | Q (β : QF)
  | and (a b : MF)
  | or (a b : MF)
  | not (a : MF)

namespace MF

/-- The meaning, with integer parts `σ` and fractional parts `τ`. -/
def eval : MF → (ℕ → ℤ) → (ℕ → ℝ) → Prop
  | tt, _, _ => True
  | ff, _, _ => False
  | atom a, σ, τ => a.eval fun i => (σ i : ℝ) + τ i
  | P α, σ, _ => α.eval σ
  | Q β, _, τ => β.eval τ
  | .and a b, σ, τ => a.eval σ τ ∧ b.eval σ τ
  | .or a b, σ, τ => a.eval σ τ ∨ b.eval σ τ
  | not a, σ, τ => ¬a.eval σ τ

/-- The truth value of a closed formula. -/
def evalZ : MF → Bool
  | tt => true
  | ff => false
  | atom a => a.evalZ
  | P α => α.evalZ
  | Q β => β.evalZ
  | .and a b => a.evalZ && b.evalZ
  | .or a b => a.evalZ || b.evalZ
  | not a => !a.evalZ

theorem evalZ_iff (φ : MF) : φ.evalZ = true ↔ φ.eval (fun _ => 0) (fun _ => 0) := by
  induction φ with
  | tt => simp [evalZ, eval]
  | ff => simp [evalZ, eval]
  | atom a =>
    cases a <;> simp [evalZ, eval, Atom.evalZ, Atom.eval, Lin.eval_zero]
  | P α => rw [evalZ, eval, PF.evalZ_iff]
  | Q β => rw [evalZ, eval, QF.evalZ_iff (K := ℝ)]
  | and a b iha ihb => simp [evalZ, eval, iha, ihb]
  | or a b iha ihb => simp [evalZ, eval, iha, ihb]
  | not a ih => rw [evalZ, eval, ← ih]; simp

/-- The separated disjunctive normal form of `φ` (if `s`) or of `¬φ` (if not `s`). -/
def dnf : Bool → MF → SF
  | true, tt => [(PF.tt, QF.tt)]
  | false, tt => []
  | true, ff => []
  | false, ff => [(PF.tt, QF.tt)]
  | s, atom a => atomSF s a
  | true, P α => [(α, QF.tt)]
  | false, P α => [(PF.mkNot α, QF.tt)]
  | true, Q β => [(PF.tt, β)]
  | false, Q β => [(PF.tt, QF.mkNot β)]
  | true, .and a b => SF.and (dnf true a) (dnf true b)
  | false, .and a b => dnf false a ++ dnf false b
  | true, .or a b => dnf true a ++ dnf true b
  | false, .or a b => SF.and (dnf false a) (dnf false b)
  | s, not a => dnf (!s) a

theorem dnf_iff (s : Bool) (φ : MF) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (dnf s φ).eval σ τ ↔ (φ.eval σ τ ↔ s = true) := by
  induction φ generalizing s with
  | tt => cases s <;> simp [dnf, eval, SF.eval, PF.eval, QF.eval]
  | ff => cases s <;> simp [dnf, eval, SF.eval, PF.eval, QF.eval]
  | atom a => rw [dnf, atomSF_iff s a hτ, eval]
  | P α => cases s <;> simp [dnf, eval, SF.eval, PF.eval, QF.eval]
  | Q β => cases s <;> simp [dnf, eval, SF.eval, PF.eval, QF.eval]
  | and a b iha ihb =>
    cases s
    · simp only [dnf, SF.eval_append, iha, ihb, eval]
      simp only [Bool.false_eq_true, iff_false]
      tauto
    · simp only [dnf, SF.eval_and, iha, ihb, eval]
      simp
  | or a b iha ihb =>
    cases s
    · simp only [dnf, SF.eval_and, iha, ihb, eval]
      simp only [Bool.false_eq_true, iff_false]
      tauto
    · simp only [dnf, SF.eval_append, iha, ihb, eval]
      simp
  | not a ih =>
    simp only [dnf, ih, eval]
    cases s <;> simp

/-- A separated normal form as a formula. -/
def ofSF (φ : SF) : MF := φ.foldr (fun p acc => .or (.and (P p.1) (Q p.2)) acc) ff

theorem eval_ofSF (φ : SF) (σ : ℕ → ℤ) (τ : ℕ → ℝ) : (ofSF φ).eval σ τ ↔ φ.eval σ τ := by
  induction φ with
  | nil => simp [ofSF, eval, SF.eval]
  | cons p φ ih =>
    simp only [ofSF, List.foldr_cons] at ih ⊢
    simp only [eval, ih, SF.eval, List.mem_cons, exists_eq_or_imp]

/-- `∃ x_0`. -/
def ex (φ : MF) : MF := ofSF (SF.ex (dnf true φ))

theorem split_cons {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) {n : ℤ} {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r < 1) : Split (cons n σ) (cons r τ) := by
  intro j
  cases j
  exacts [⟨h0, h1⟩, hτ _]

theorem eval_ex (φ : MF) {σ : ℕ → ℤ} {τ : ℕ → ℝ} (hτ : Split σ τ) :
    (ex φ).eval σ τ ↔ ∃ n : ℤ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ φ.eval (cons n σ) (cons r τ) := by
  rw [ex, eval_ofSF, SF.eval_ex]
  refine exists_congr fun n => exists_congr fun r => ?_
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, by simpa using (dnf_iff true φ (split_cons hτ h0 h1)).1 h⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, (dnf_iff true φ (split_cons hτ h0 h1)).2 (by simpa using h)⟩

end MF

/-! ### Deciding sentences -/


/-- The linear form of a term. -/
def lin {n : ℕ} : mixedLang.Term (Empty ⊕ Fin n) → Lin
  | .var (.inl e) => e.elim
  | .var (.inr i) => Lin.var (n - 1 - i)
  | .func AddFunc.zero _ => Lin.const 0
  | .func AddFunc.one _ => Lin.const 1
  | .func AddFunc.add ts => (lin (ts 0)).add (lin (ts 1))

/-- Translate a formula, eliminating its quantifiers. -/
def qe : ∀ {n}, mixedLang.BoundedFormula Empty n → MF
  | _, .falsum => .ff
  | _, .equal t₁ t₂ => .atom (.eq ((lin t₁).sub (lin t₂)))
  | _, .rel MixedRel.le ts => .atom (.le ((lin (ts 0)).sub (lin (ts 1))))
  | _, .rel MixedRel.isInt ts => .atom (.int (lin (ts 0)))
  | _, .imp φ ψ => .or (.not (qe φ)) (qe ψ)
  | _, .all φ => .not (MF.ex (.not (qe φ)))

theorem lin_eval {n : ℕ} (t : mixedLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℝ) :
    (lin t).eval (envOf xs) = tval xs t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact eval_var_envOf xs i
  | func f ts ih =>
    cases f with
    | zero => simp [lin]; rfl
    | one => simp [lin]; rfl
    | add =>
      simp only [lin, Lin.eval_add, ih]
      rfl

/-- The integer parts of an environment. -/
noncomputable def ip (ρ : ℕ → ℝ) : ℕ → ℤ := fun j => ⌊ρ j⌋

/-- The fractional parts of an environment. -/
noncomputable def fp (ρ : ℕ → ℝ) : ℕ → ℝ := fun j => Int.fract (ρ j)

theorem split_ip_fp (ρ : ℕ → ℝ) : Split (ip ρ) (fp ρ) :=
  fun j => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem ip_add_fp (ρ : ℕ → ℝ) : (fun i => ((ip ρ i : ℤ) : ℝ) + fp ρ i) = ρ := by
  funext i
  simp [ip, fp, Int.floor_add_fract]

theorem ip_cons (x : ℝ) (ρ : ℕ → ℝ) : ip (cons x ρ) = cons ⌊x⌋ (ip ρ) := by
  funext j; cases j <;> rfl

theorem fp_cons (x : ℝ) (ρ : ℕ → ℝ) : fp (cons x ρ) = cons (Int.fract x) (fp ρ) := by
  funext j; cases j <;> rfl

theorem eval_ip_fp (ρ : ℕ → ℝ) (l : Lin) :
    l.eval (fun i => ((ip ρ i : ℤ) : ℝ) + fp ρ i) = l.eval ρ := by
  rw [ip_add_fp]

theorem qe_iff {n : ℕ} (φ : mixedLang.BoundedFormula Empty n) (xs : Fin n → ℝ) :
    (qe φ).eval (ip (envOf xs)) (fp (envOf xs)) ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [qe, MF.eval, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    rw [qe, MF.eval, Atom.eval, eval_ip_fp, Lin.eval_sub, lin_eval, lin_eval, sub_eq_zero]
    rfl
  | rel R ts =>
    cases R with
    | le =>
      rw [qe, MF.eval, Atom.eval, eval_ip_fp, Lin.eval_sub, lin_eval, lin_eval, sub_nonpos]
      rfl
    | isInt =>
      rw [qe, MF.eval, Atom.eval, eval_ip_fp, lin_eval]
      rfl
  | imp φ ψ ihφ ihψ =>
    simp only [qe, MF.eval, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | all φ ih =>
    simp only [qe, MF.eval, MF.eval_ex _ (split_ip_fp _), BoundedFormula.realize_all]
    rw [← not_iff_not]
    push Not
    constructor
    · rintro ⟨n, r, h0, h1, h⟩
      refine ⟨n + r, ?_⟩
      have hf : Int.fract ((n : ℝ) + r) = r := by
        rw [add_comm, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]
      have hi : ⌊(n : ℝ) + r⌋ = n := by
        rw [add_comm, Int.floor_add_intCast, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩, zero_add]
      rw [← ih, envOf_snoc, ip_cons, fp_cons, hf, hi]
      exact h
    · rintro ⟨x, hx⟩
      refine ⟨⌊x⌋, Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x, ?_⟩
      rw [← ih, envOf_snoc, ip_cons, fp_cons] at hx
      exact hx

theorem realize_iff (φ : mixedLang.Sentence) : ℝ ⊨ φ ↔ (qe φ).evalZ = true := by
  rw [MF.evalZ_iff]
  have h0 : ip (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext j; simp [ip]
  have h1 : fp (fun _ => (0 : ℝ)) = fun _ => 0 := by
    funext j; simp [fp]
  rw [← h1, ← h0, ← envOf_zero]
  refine Iff.trans ?_ (qe_iff φ _).symm
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- The decision procedure for `Th(ℝ, 0, 1, +, ≤, ℤ)`. -/
def dp : DecisionProcedure mixedLang ℝ where
  run φ := some (qe φ).evalZ
  sound φ b hb := by
    cases hb
    exact realize_iff φ

theorem dp_isComplete : dp.IsComplete := fun _ => rfl

end FODecide.MixedIntReal
