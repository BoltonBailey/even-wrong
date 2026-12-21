/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import EvenWrong.Tactics.DecisionProcedure
public import Mathlib.Data.Nat.Cast.Defs
public meta import EvenWrong.Tactics.Attr
public meta import Lean.Elab.Tactic

/-!
# The `fo_decide` tactic

`fo_decide` proves a goal `P` by
1. *reifying* `P` into a sentence `φ : L.Sentence` together with a proof of
   `φ.Realize default default ↔ P`, and then
2. running a registered `FODecide.DecisionProcedure L M` on `φ`, checking
   `dp.run φ = some true` by kernel reduction.

Reification handles `∀`/`∃` over `M`, `¬`, `∧`, `∨`, `→`, `↔`, `True`, `False`, `=` and `≠` on
`M`, and the function and relation symbols described by `@[fo_interp]` lemmas. The goal must not
mention variables of type `M` from the local context (revert them first).

The proof of `φ.Realize default default ↔ P` is assembled bottom-up from the `FODecide.Reify.*`
lemmas below, one per connective, so it never needs `simp`. Variable occurrences are closed by
`rfl` and checked by the kernel, which has to reduce a chain of `Fin.snoc`s.

Use `fo_decide using dp` to choose the procedure; plain `fo_decide` tries every procedure tagged
`@[fo_decision_procedure]`.
-/

@[expose] public section

namespace FODecide.Reify

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {xs : Fin n → M}

/-! ### Terms -/

theorem term_var (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ} (xs : Fin n → M)
    (i : Fin n) {a : M} (h : xs i = a) :
    (Term.var (Sum.inr i) : L.Term (Empty ⊕ Fin n)).realize
      (Sum.elim (default : Empty → M) xs) = a :=
  h

theorem term_func {k : ℕ} {f : L.Functions k} {ts : Fin k → L.Term (Empty ⊕ Fin n)}
    {as : Fin k → M} {a : M}
    (hts : ∀ i, (ts i).realize (Sum.elim (default : Empty → M) xs) = as i)
    (hf : Structure.funMap f as = a) :
    (Term.func f ts).realize (Sum.elim (default : Empty → M) xs) = a := by
  rw [Term.realize, ← hf]
  exact congrArg _ (funext hts)

theorem term_trans {t : L.Term (Empty ⊕ Fin n)} {a b : M}
    (h₁ : t.realize (Sum.elim (default : Empty → M) xs) = a) (h₂ : a = b) :
    t.realize (Sum.elim (default : Empty → M) xs) = b :=
  h₁.trans h₂

theorem natCast_one_eq {M : Type w} [AddMonoidWithOne M] : (1 : M) = ((1 : ℕ) : M) :=
  Nat.cast_one.symm

theorem natCast_add_eq {M : Type w} [AddMonoidWithOne M] {a b : M} {m k : ℕ}
    (ha : a = (m : M)) (hb : b = (k : M)) : a + b = ((m + k : ℕ) : M) := by
  rw [ha, hb, Nat.cast_add]

theorem natCast_ofNat_eq {M : Type w} [AddMonoidWithOne M] {a : M} {n : ℕ} [n.AtLeastTwo]
    (h : a = (n : M)) : a = OfNat.ofNat n :=
  h.trans Nat.cast_ofNat

theorem vec_nil (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ} (xs : Fin n → M) :
    ∀ i : Fin 0, ((![] : Fin 0 → L.Term (Empty ⊕ Fin n)) i).realize
      (Sum.elim (default : Empty → M) xs) = (![] : Fin 0 → M) i :=
  fun i => i.elim0

theorem vec_cons {k : ℕ} {t : L.Term (Empty ⊕ Fin n)} {ts : Fin k → L.Term (Empty ⊕ Fin n)}
    {a : M} {as : Fin k → M}
    (h : t.realize (Sum.elim (default : Empty → M) xs) = a)
    (hs : ∀ i, (ts i).realize (Sum.elim (default : Empty → M) xs) = as i) :
    ∀ i, ((Matrix.vecCons t ts) i).realize (Sum.elim (default : Empty → M) xs) =
      Matrix.vecCons a as i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using h
  · simpa using hs j

/-! ### Formulas -/

theorem fm_false (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ} (xs : Fin n → M) :
    (⊥ : L.BoundedFormula Empty n).Realize (default : Empty → M) xs ↔ False :=
  BoundedFormula.realize_bot

theorem fm_true (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ} (xs : Fin n → M) :
    (⊤ : L.BoundedFormula Empty n).Realize (default : Empty → M) xs ↔ True :=
  BoundedFormula.realize_top

theorem fm_equal {t₁ t₂ : L.Term (Empty ⊕ Fin n)} {a b : M}
    (h₁ : t₁.realize (Sum.elim (default : Empty → M) xs) = a)
    (h₂ : t₂.realize (Sum.elim (default : Empty → M) xs) = b) :
    (t₁.bdEqual t₂).Realize (default : Empty → M) xs ↔ a = b := by
  rw [BoundedFormula.realize_bdEqual, h₁, h₂]

theorem fm_rel {k : ℕ} {R : L.Relations k} {ts : Fin k → L.Term (Empty ⊕ Fin n)}
    {as : Fin k → M} {P : Prop}
    (hts : ∀ i, (ts i).realize (Sum.elim (default : Empty → M) xs) = as i)
    (hR : Structure.RelMap R as ↔ P) :
    (R.boundedFormula ts).Realize (default : Empty → M) xs ↔ P := by
  rw [BoundedFormula.realize_rel, ← hR]
  exact Iff.of_eq (congrArg _ (funext hts))

theorem fm_not {φ : L.BoundedFormula Empty n} {P : Prop}
    (h : φ.Realize (default : Empty → M) xs ↔ P) :
    φ.not.Realize (default : Empty → M) xs ↔ ¬P :=
  BoundedFormula.realize_not.trans (not_congr h)

theorem fm_and {φ ψ : L.BoundedFormula Empty n} {P Q : Prop}
    (h₁ : φ.Realize (default : Empty → M) xs ↔ P) (h₂ : ψ.Realize (default : Empty → M) xs ↔ Q) :
    (φ ⊓ ψ).Realize (default : Empty → M) xs ↔ P ∧ Q :=
  BoundedFormula.realize_inf.trans (and_congr h₁ h₂)

theorem fm_or {φ ψ : L.BoundedFormula Empty n} {P Q : Prop}
    (h₁ : φ.Realize (default : Empty → M) xs ↔ P) (h₂ : ψ.Realize (default : Empty → M) xs ↔ Q) :
    (φ ⊔ ψ).Realize (default : Empty → M) xs ↔ P ∨ Q :=
  BoundedFormula.realize_sup.trans (or_congr h₁ h₂)

theorem fm_imp {φ ψ : L.BoundedFormula Empty n} {P Q : Prop}
    (h₁ : φ.Realize (default : Empty → M) xs ↔ P) (h₂ : ψ.Realize (default : Empty → M) xs ↔ Q) :
    (φ.imp ψ).Realize (default : Empty → M) xs ↔ (P → Q) :=
  BoundedFormula.realize_imp.trans (imp_congr h₁ h₂)

theorem fm_iff {φ ψ : L.BoundedFormula Empty n} {P Q : Prop}
    (h₁ : φ.Realize (default : Empty → M) xs ↔ P) (h₂ : ψ.Realize (default : Empty → M) xs ↔ Q) :
    (φ.iff ψ).Realize (default : Empty → M) xs ↔ (P ↔ Q) :=
  BoundedFormula.realize_iff.trans (iff_congr h₁ h₂)

theorem fm_all {φ : L.BoundedFormula Empty (n + 1)} {P : M → Prop}
    (h : ∀ a, φ.Realize (default : Empty → M) (Fin.snoc xs a) ↔ P a) :
    φ.all.Realize (default : Empty → M) xs ↔ ∀ a, P a :=
  BoundedFormula.realize_all.trans (forall_congr' h)

theorem fm_ex {φ : L.BoundedFormula Empty (n + 1)} {P : M → Prop}
    (h : ∀ a, φ.Realize (default : Empty → M) (Fin.snoc xs a) ↔ P a) :
    φ.ex.Realize (default : Empty → M) xs ↔ ∃ a, P a :=
  BoundedFormula.realize_ex.trans (exists_congr h)

/-- The final step of `fo_decide`. -/
theorem of_run {φ : L.Sentence} {P : Prop} {xs : Fin 0 → M} (dp : DecisionProcedure L M)
    (h : BoundedFormula.Realize φ (default : Empty → M) xs ↔ P)
    (hrun : dp.run φ = some true) : P := by
  obtain rfl : xs = default := Subsingleton.elim _ _
  exact h.1 (dp.realize_of_run_eq_true hrun)

end FODecide.Reify

end

public meta section

namespace FODecide.Meta

open Lean Meta Elab Tactic

/-- State threaded through reification. -/
structure Ctx where
  /-- The language. -/
  L : Expr
  /-- The structure. -/
  M : Expr
  /-- Bound variables, outermost first; variable `i` is `xs i`. -/
  vars : Array Expr
  /-- The values of the bound variables, an `Expr` of type `Fin vars.size → M`. -/
  xs : Expr
  /-- `@[fo_interp]` lemmas. -/
  interps : Array Name

/-- The elements of a vector literal `![a₁, …, aₖ]`. -/
partial def vecElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``Matrix.vecCons 4 then
    return #[e.getArg! 2] ++ (← vecElems (e.getArg! 3))
  else if e.isAppOfArity ``Matrix.vecEmpty 1 then
    return #[]
  else
    throwError "fo_decide: expected a vector literal `![…]` in an @[fo_interp] lemma, \
      got{indentExpr e}"

/-- Try to read `e` as the right-hand side of the `@[fo_interp]` lemma `c`, for a function
symbol (`rel = false`) or a relation symbol (`rel = true`) of `ctx.L` on `ctx.M`. On success,
return the lemma instantiated at the matched arguments, and those arguments. -/
def matchInterp (ctx : Ctx) (c : Name) (e : Expr) (rel : Bool) :
    MetaM (Option (Expr × Array Expr)) := withNewMCtxDepth do
  let lem ← mkConstWithFreshMVarLevels c
  let (args, _, body) ← forallMetaTelescopeReducing (← inferType lem)
  let some (lhs, rhs) := if rel then body.iff? else body.eq?.map fun (_, a, b) => (a, b)
    | return none
  let head := if rel then ``FirstOrder.Language.Structure.RelMap
    else ``FirstOrder.Language.Structure.funMap
  unless lhs.isAppOfArity head 6 do return none
  -- A bare variable on the right-hand side would match every expression.
  if rhs.isMVar then return none
  unless ← isDefEq (lhs.getArg! 0) ctx.L do return none
  unless ← isDefEq (lhs.getArg! 1) ctx.M do return none
  unless ← withReducible (isDefEq rhs e) do return none
  let pf ← instantiateMVars (mkAppN lem args)
  if pf.hasMVar then return none
  let elems ← vecElems (← instantiateMVars (lhs.getArg! 5))
  return some (pf, elems)

/-- `Fin.mk i _ : Fin n`. -/
def mkFinLit (n i : Nat) : MetaM Expr := do
  let h ← mkDecideProof (← mkLt (mkNatLit i) (mkNatLit n))
  return mkApp3 (mkConst ``Fin.mk) (mkNatLit n) (mkNatLit i) h

/-- Given proofs `hᵢ : tᵢ.realize env = aᵢ`, prove
`∀ i, (![t₁, …, tₖ] i).realize env = ![a₁, …, aₖ] i`. -/
def mkVecProof (ctx : Ctx) (hs : Array Expr) : MetaM Expr := do
  let nil ← mkAppOptM ``FODecide.Reify.vec_nil
    #[ctx.L, ctx.M, none, mkNatLit ctx.vars.size, ctx.xs]
  hs.foldrM (fun h acc => mkAppM ``FODecide.Reify.vec_cons #[h, acc]) nil

/-- Extract the natural number value from a numeral literal `OfNat.ofNat n` (or raw `Nat` lit). -/
def getNatLit? (e : Expr) : Option Nat :=
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else none

/-- Build a binary-doubling sum of `1`s of type `M` equal to `(n : M)` (`n ≥ 1`), returning
`(expandedExpr, proof : expandedExpr = ((n : ℕ) : M))`. -/
partial def expandNatAdd (M : Expr) (n : Nat) : MetaM (Expr × Expr) := do
  if n ≤ 1 then
    let e1 ← mkNumeral M 1
    let pf ← mkAppOptM ``FODecide.Reify.natCast_one_eq #[M, none]
    return (e1, pf)
  else
    let (eh, hh) ← expandNatAdd M (n / 2)
    let e2h ← mkAdd eh eh
    let h2h ← mkAppM ``FODecide.Reify.natCast_add_eq #[hh, hh]
    if n % 2 == 0 then
      return (e2h, h2h)
    else
      let (e1, h1) ← expandNatAdd M 1
      let e2h1 ← mkAdd e2h e1
      let h2h1 ← mkAppM ``FODecide.Reify.natCast_add_eq #[h2h, h1]
      return (e2h1, h2h1)

/-- Build `0 + 1 + … + 1` (`n` times) of type `M`. -/
def expandNatSucc (M : Expr) (n : Nat) : MetaM Expr := do
  let mut acc ← mkNumeral M 0
  let e1 ← mkNumeral M 1
  for _ in [:n] do
    acc ← mkAdd acc e1
  return acc

/-- Reify `e : M` as a term, returning a proof of `t.realize env = e`. -/
partial def reifyTerm (ctx : Ctx) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if let some i := ctx.vars.findIdx? (· == e) then
    let iE ← mkFinLit ctx.vars.size i
    let h ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq (mkApp ctx.xs iE) e)
    return ← mkAppOptM ``FODecide.Reify.term_var
      #[ctx.L, ctx.M, none, mkNatLit ctx.vars.size, ctx.xs, iE, e, h]
  if e.isFVar then
    throwError "fo_decide: the goal mentions the local variable{indentExpr e}\n\
      revert it so that the goal is a closed sentence"
  for c in ctx.interps do
    if let some (hf, args) ← matchInterp ctx c e false then
      let hs ← args.mapM (reifyTerm ctx)
      return ← mkAppM ``FODecide.Reify.term_func #[← mkVecProof ctx hs, hf]
  -- Fallback for numeral literals `n ≥ 2`: expand via `1` and `+` (or `0` and `· + 1`).
  if let some n := getNatLit? e then
    if n ≥ 2 then
      let s ← saveState
      try
        let (expanded, hcast) ← expandNatAdd ctx.M n
        let hEq ←
          if ← isDefEq expanded e then
            mkExpectedTypeHint (← mkEqRefl e) (← mkEq expanded e)
          else
            let hof ← mkAppM ``FODecide.Reify.natCast_ofNat_eq #[hcast]
            mkExpectedTypeHint hof (← mkEq expanded e)
        let pf ← reifyTerm ctx expanded
        return ← mkAppM ``FODecide.Reify.term_trans #[pf, hEq]
      catch _ =>
        s.restore
      -- Secondary fallback: unary successor `0 + 1 + … + 1` (e.g. `succLang` on `ℕ`).
      try
        let expanded ← expandNatSucc ctx.M n
        if ← isDefEq expanded e then
          let pf ← reifyTerm ctx expanded
          let hEq ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq expanded e)
          return ← mkAppM ``FODecide.Reify.term_trans #[pf, hEq]
      catch _ =>
        pure ()
  throwError "fo_decide: no @[fo_interp] function symbol matches the term{indentExpr e}"

/-- Rewrite the right-hand side of `pf : lhs ↔ Q` to the definitionally equal `P`. -/
def retarget (pf P : Expr) : MetaM Expr := do
  let some (lhs, _) := (← inferType pf).iff? | throwError "fo_decide: internal error"
  mkExpectedTypeHint pf (mkApp2 (mkConst ``Iff) lhs P)

/-- Apply `fm_true` or `fm_false` in the current context. -/
def mkFm0 (ctx : Ctx) (c : Name) : MetaM Expr :=
  mkAppOptM c #[ctx.L, ctx.M, none, mkNatLit ctx.vars.size, ctx.xs]

mutual

/-- Reify the body of a quantifier over `M`, returning `fun a ↦ (proof for the body at a)`. -/
partial def reifyBinder (ctx : Ctx) (name : Name) (body : Expr → Expr) : MetaM Expr := do
  withLocalDeclD name ctx.M fun x => do
    let n := ctx.vars.size
    let xs' ← mkAppOptM ``Fin.snoc
      #[mkNatLit n, Expr.lam `_ (mkApp (mkConst ``Fin) (mkNatLit (n + 1))) ctx.M .default,
        ctx.xs, x]
    let pf ← reifyProp { ctx with vars := ctx.vars.push x, xs := xs' } (body x)
    mkLambdaFVars #[x] pf

/-- Reify the proposition `P`, returning a proof of `φ.Realize default xs ↔ P`. -/
partial def reifyProp (ctx : Ctx) (P : Expr) : MetaM Expr := do
  let P := (← instantiateMVars P).consumeMData
  match_expr P with
  | True => mkFm0 ctx ``FODecide.Reify.fm_true
  | False => mkFm0 ctx ``FODecide.Reify.fm_false
  | Not p => mkAppM ``FODecide.Reify.fm_not #[← reifyProp ctx p]
  | And p q => mkAppM ``FODecide.Reify.fm_and #[← reifyProp ctx p, ← reifyProp ctx q]
  | Or p q => mkAppM ``FODecide.Reify.fm_or #[← reifyProp ctx p, ← reifyProp ctx q]
  | Iff p q => mkAppM ``FODecide.Reify.fm_iff #[← reifyProp ctx p, ← reifyProp ctx q]
  | Ne α a b =>
    if ← isDefEq α ctx.M then
      let pf ← mkAppM ``FODecide.Reify.fm_equal #[← reifyTerm ctx a, ← reifyTerm ctx b]
      retarget (← mkAppM ``FODecide.Reify.fm_not #[pf]) P
    else reifyAtom ctx P
  | Eq α a b =>
    if ← isDefEq α ctx.M then
      mkAppM ``FODecide.Reify.fm_equal #[← reifyTerm ctx a, ← reifyTerm ctx b]
    else reifyAtom ctx P
  | Exists α body =>
    if ← isDefEq α ctx.M then
      let h ← reifyBinder ctx `a fun x => (mkApp body x).headBeta
      mkAppM ``FODecide.Reify.fm_ex #[h]
    else reifyAtom ctx P
  | _ =>
    if let .forallE name ty body _ := P then
      if !body.hasLooseBVars && (← isProp ty) then
        return ← mkAppM ``FODecide.Reify.fm_imp #[← reifyProp ctx ty, ← reifyProp ctx body]
      if ← isDefEq ty ctx.M then
        let h ← reifyBinder ctx name fun x => body.instantiate1 x
        return ← mkAppM ``FODecide.Reify.fm_all #[h]
    reifyAtom ctx P

/-- Reify an atomic proposition using an `@[fo_interp]` relation symbol. -/
partial def reifyAtom (ctx : Ctx) (P : Expr) : MetaM Expr := do
  for c in ctx.interps do
    if let some (hR, args) ← matchInterp ctx c P true then
      let hs ← args.mapM (reifyTerm ctx)
      return ← mkAppM ``FODecide.Reify.fm_rel #[← mkVecProof ctx hs, hR]
  throwError "fo_decide: cannot read{indentExpr P}\nas a first-order formula over{indentExpr ctx.M}"

end

/-- Prove `goal` with the decision procedure `dp`. -/
def foDecideWith (dp : Expr) (goal : MVarId) : TacticM Unit := goal.withContext do
  let dpTy ← whnfR (← inferType dp)
  unless dpTy.isAppOfArity ``FODecide.DecisionProcedure 3 do
    throwError "fo_decide: expected a `DecisionProcedure`, got{indentExpr dp}\n\
      of type{indentExpr dpTy}"
  let L := dpTy.getArg! 0
  let M := dpTy.getArg! 1
  let xs ← mkAppOptM ``Inhabited.default
    #[← mkArrow (mkApp (mkConst ``Fin) (mkNatLit 0)) M, none]
  let interps ← labelled `fo_interp
  let pf ← reifyProp { L, M, vars := #[], xs, interps } (← goal.getType)
  let some (lhs, _) := (← inferType pf).iff? | throwError "fo_decide: internal error"
  let φ := lhs.appFn!.appFn!.appArg!
  let runEq ← mkEq (← mkAppM ``FODecide.DecisionProcedure.run #[dp, φ])
    (← mkAppM ``Option.some #[mkConst ``Bool.true])
  let hrun ← mkFreshExprSyntheticOpaqueMVar runEq
  let rest ← Tactic.run hrun.mvarId! do
    try evalTactic (← `(tactic| decide +kernel))
    catch _ =>
      throwError "fo_decide: the decision procedure did not return `some true` on the \
        sentence{indentExpr φ}\n\
        (the statement may be false, or the procedure may have given up)"
  unless rest.isEmpty do throwError "fo_decide: could not check `{runEq}`"
  goal.assign (← mkAppM ``FODecide.Reify.of_run #[dp, pf, hrun])

/-- `fo_decide` proves a closed first-order statement about a structure `M` by translating it into
a `FirstOrder.Language.Sentence` and running a verified decision procedure on it. `fo_decide using
dp` uses the procedure `dp`; plain `fo_decide` tries those tagged `@[fo_decision_procedure]`. -/
syntax (name := foDecide) "fo_decide" (" using " term)? : tactic

@[tactic foDecide] def evalFoDecide : Tactic := fun stx => do
  let goal ← getMainGoal
  match stx with
  | `(tactic| fo_decide using $dp) =>
    foDecideWith (← elabTerm dp none) goal
  | _ =>
    let mut errors : Array MessageData := #[]
    for c in ← labelled `fo_decision_procedure do
      let s ← saveState
      try
        foDecideWith (← mkConstWithFreshMVarLevels c) goal
        replaceMainGoal []
        return
      catch e =>
        errors := errors.push m!"{c}: {e.toMessageData}"
        s.restore
    if errors.isEmpty then
      throwError "fo_decide: no decision procedure is tagged @[fo_decision_procedure]"
    throwError "fo_decide: no registered decision procedure proved the goal:\n\
      {MessageData.joinSep errors.toList "\n"}"
  replaceMainGoal []

end FODecide.Meta
