/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.LinearQE
public import EvenWrong.Tactics.Languages

/-!
# Linear arithmetic over ordered fields: `Th(ℝ, 0, 1, +, ≤)` and `Th(ℚ, 0, +, -)`

Terms of these languages are linear forms with integer coefficients, so the Ferrante–Rackoff
elimination of `NotWrong.Tactics.Procedures.LinearQE` decides them. The procedures never compute
with real numbers: they only manipulate integer coefficients.
-/

@[expose] public section

namespace FODecide.LinearQE

open FirstOrder FirstOrder.Language Structure FODecide.Theories

/-! ### `(K, 0, 1, +, ≤)` -/

/-- The linear form of a term of `orderedAddLang`. -/
def linOA {n : ℕ} : orderedAddLang.Term (Empty ⊕ Fin n) → Lin
  | .var (.inl e) => e.elim
  | .var (.inr i) => Lin.var (n - 1 - i)
  | .func AddFunc.zero _ => Lin.const 0
  | .func AddFunc.one _ => Lin.const 1
  | .func AddFunc.add ts => (linOA (ts 0)).add (linOA (ts 1))

/-- The atom `≤`. -/
def atomOA {l : ℕ} : orderedAddLang.Relations l → (Fin l → Lin) → QF
  | LERel.le, ls => QF.mkLe ((ls 0).sub (ls 1))

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem linOA_eval {K : Type*} [CommRing K] [LE K] {n : ℕ}
    (t : orderedAddLang.Term (Empty ⊕ Fin n)) (xs : Fin n → K) :
    (linOA t).eval (envOf xs) = tval xs t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact eval_var_envOf xs i
  | func f ts ih =>
    cases f with
    | zero => simp [linOA]; rfl
    | one => simp [linOA]; rfl
    | add =>
      simp only [linOA, Lin.eval_add, ih]
      rfl

theorem atomOA_iff {l : ℕ} (R : orderedAddLang.Relations l) (ls : Fin l → Lin) (ρ : ℕ → K) :
    (atomOA R ls).eval ρ ↔ RelMap R fun i => (ls i).eval ρ := by
  cases R
  simp only [atomOA, QF.eval_mkLe, Lin.eval_sub, sub_nonpos]
  rfl

/-- The decision procedure for `Th(K, 0, 1, +, ≤)` over an ordered field `K`. -/
def orderedAddDP (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    DecisionProcedure orderedAddLang K :=
  DecisionProcedure.ofLinear linOA atomOA linOA_eval atomOA_iff

theorem orderedAddDP_isComplete : (orderedAddDP K).IsComplete :=
  DecisionProcedure.ofLinear_isComplete linOA atomOA linOA_eval atomOA_iff

/-! ### `(K, 0, +, -)` -/

/-- The linear form of a term of `addGroupLang`. -/
def linAG {n : ℕ} : addGroupLang.Term (Empty ⊕ Fin n) → Lin
  | .var (.inl e) => e.elim
  | .var (.inr i) => Lin.var (n - 1 - i)
  | .func AddGroupFunc.zero _ => Lin.const 0
  | .func AddGroupFunc.add ts => (linAG (ts 0)).add (linAG (ts 1))
  | .func AddGroupFunc.neg ts => (linAG (ts 0)).smul (-1)

/-- There are no relation symbols. -/
def atomAG {l : ℕ} (R : addGroupLang.Relations l) (_ : Fin l → Lin) : QF := Empty.elim R

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem linAG_eval {K : Type*} [CommRing K] {n : ℕ} (t : addGroupLang.Term (Empty ⊕ Fin n))
    (xs : Fin n → K) :
    (linAG t).eval (envOf xs) = tval xs t := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact eval_var_envOf xs i
  | func f ts ih =>
    cases f with
    | zero => simp [linAG]; rfl
    | add =>
      simp only [linAG, Lin.eval_add, ih]
      rfl
    | neg =>
      simp only [linAG, Lin.eval_smul, ih]
      push_cast
      rw [neg_one_mul]
      rfl

omit [IsStrictOrderedRing K] in
theorem atomAG_iff {l : ℕ} (R : addGroupLang.Relations l) (ls : Fin l → Lin) (ρ : ℕ → K) :
    (atomAG R ls).eval ρ ↔ RelMap R fun i => (ls i).eval ρ :=
  Empty.elim R

/-- The decision procedure for `Th(K, 0, +, -)` over an ordered field `K` (all of which are
torsion-free divisible abelian groups, with the same theory). -/
def addGroupDP (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    DecisionProcedure addGroupLang K :=
  DecisionProcedure.ofLinear linAG atomAG linAG_eval atomAG_iff

theorem addGroupDP_isComplete : (addGroupDP K).IsComplete :=
  DecisionProcedure.ofLinear_isComplete linAG atomAG linAG_eval atomAG_iff

end FODecide.LinearQE
