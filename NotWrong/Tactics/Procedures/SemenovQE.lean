module

public import NotWrong.Tactics.Procedures.SemenovPresburger

/-!
# Semenov Arithmetic: Flattening and Block Quantifier Elimination

Implements a 100% computable, structurally recursive quantifier-elimination procedure for
`Th(ℕ, 0, 1, +, 2^x)` in `L_CP`:
1. `toNNF`: eliminates all negations from a quantifier-free `SemForm`.
2. `flattenForm`: flattens all occurrences of variable 0 inside `div`, `exp`, and `lam` into a
   finite disjunction of `FlatBlock`s (existential `ℕ`-variables, `X_b = 2 ^ X_a` pairs, and a
   parametric `LinSys`).
3. `elimBlock`: structurally recursive on `b.exps.length`, eliminating linear-only variables via
   `elimLinVar` and then eliminating the maximal exponential `X_{b_max} = 2 ^ X_{a_max}` using
   exponential dominance and ultimate periodicity of `2 ^ n % m`.
4. `qe` / `decideSem`: full quantifier elimination and decision procedure for closed `SemForm`.
-/

@[expose] public section

namespace FODecide.Semenov

/-- Push negations to atoms and eliminate them from a quantifier-free `SemForm`. -/
def toNNF (pos : Bool) : SemForm → SemForm
  | .tt => if pos then .tt else .ff
  | .ff => if pos then .ff else .tt
  | .le0 t => if pos then .le0 t else .lt0 t
  | .dvd m t =>
      if pos then .dvd m t
      else if m = 0 then .or (.gt0 t) (.lt0 t)
      else SemForm.orList ((List.range (m - 1)).map fun (r : Nat) =>
        .dvd m (.add t (.const (-((r + 1 : Nat) : Int)))))
  | .not φ => toNNF (!pos) φ
  | .and φ ψ => if pos then .and (toNNF true φ) (toNNF true ψ)
                else .or (toNNF false φ) (toNNF false ψ)
  | .or φ ψ => if pos then .or (toNNF true φ) (toNNF true ψ)
               else .and (toNNF false φ) (toNNF false ψ)
  | .ex φ => .ex φ

/-- A flattened existential block: `∃ xs : Nat → Nat`, `∀ (b, a) ∈ exps, xs b = 2 ^ xs a`,
and `sys.eval xs ρ`. -/
structure FlatBlock where
  nVars : Nat
  exps  : List (Nat × Nat)
  sys   : LinSys
  deriving DecidableEq, Repr

def FlatBlock.evalAt (xs : Nat → Nat) (ρ : Nat → Int) (blk : FlatBlock) : Prop :=
  (∀ p ∈ blk.exps, xs p.1 = 2 ^ xs p.2) ∧ blk.sys.eval xs ρ

def FlatBlock.sat (ρ : Nat → Int) (blk : FlatBlock) : Prop :=
  ∃ xs : Nat → Nat, blk.evalAt xs ρ

def FlatBlock.addIneq (blk : FlatBlock) (e : LinExpr) : FlatBlock :=
  { blk with sys := { blk.sys with ineqs := e :: blk.sys.ineqs } }

def FlatBlock.addEq (blk : FlatBlock) (a b : LinExpr) : FlatBlock :=
  { blk with sys := { blk.sys with ineqs := a.sub b :: b.sub a :: blk.sys.ineqs } }

def FlatBlock.addCong (blk : FlatBlock) (c : LinCong) : FlatBlock :=
  { blk with sys := { blk.sys with congs := c :: blk.sys.congs } }

/-- Flatten a `SemTerm` (evaluated under `envCons (xs 0) ρ`) into linear expressions over `xs`
and `ρ`, extending `blk` with fresh existential variables `≥ blk.nVars`. -/
def flattenTerm (blk : FlatBlock) (t : SemTerm) : List (LinExpr × FlatBlock) :=
  if !t.hasVar0 then
    [(LinExpr.ofParam t.unshift, blk)]
  else
    match t with
    | .var 0 => [(LinExpr.ofVar 0, blk)]
    | .var (v + 1) => [(LinExpr.ofParam (.var v), blk)]
    | .const c => [(LinExpr.ofConst c, blk)]
    | .add a b =>
        (flattenTerm blk a).flatMap fun (ea, blk1) =>
          (flattenTerm blk1 b).map fun (eb, blk2) =>
            (ea.add eb, blk2)
    | .smul c a =>
        (flattenTerm blk a).map fun (ea, blk1) => (ea.smul c, blk1)
    | .div d a =>
        if d = 0 then [(LinExpr.zero, blk)]
        else
          (flattenTerm blk a).flatMap fun (ea, blk1) =>
            let qVar := blk1.nVars
            let dInt : Int := (d : Int)
            -- Branch 1: `ea / d = qVar ≥ 0`, i.e., `d * qVar ≤ ea ≤ d * qVar + d - 1`
            let qPos := LinExpr.ofVar qVar
            let bPos : FlatBlock :=
              { nVars := qVar + 1
                exps := blk1.exps
                sys := { blk1.sys with
                  ineqs := ea.sub (qPos.smul dInt) ::
                           ((qPos.smul dInt).add (LinExpr.ofConst (dInt - 1))).sub ea ::
                           blk1.sys.ineqs } }
            -- Branch 2: `ea / d = -(qVar + 1) < 0`
            let qNeg := (LinExpr.ofVar qVar).neg.add (LinExpr.ofConst (-1))
            let bNeg : FlatBlock :=
              { nVars := qVar + 1
                exps := blk1.exps
                sys := { blk1.sys with
                  ineqs := ea.sub (qNeg.smul dInt) ::
                           ((qNeg.smul dInt).add (LinExpr.ofConst (dInt - 1))).sub ea ::
                           blk1.sys.ineqs } }
            [(qPos, bPos), (qNeg, bNeg)]
    | .exp a =>
        (flattenTerm blk a).flatMap fun (ea, blk1) =>
          -- Branch 1: `ea < 0`, so `exp ea = 0`
          let bNeg := blk1.addIneq (ea.neg.add (LinExpr.ofConst (-1)))
          -- Branch 2: `ea ≥ 0`, allocate `aVar = ea`, `bVar = 2 ^ aVar`
          let aVar := blk1.nVars
          let bVar := blk1.nVars + 1
          let bPos : FlatBlock :=
            { nVars := blk1.nVars + 2
              exps := (bVar, aVar) :: blk1.exps
              sys := { blk1.sys with
                ineqs := (LinExpr.ofVar aVar).sub ea ::
                         ea.sub (LinExpr.ofVar aVar) ::
                         blk1.sys.ineqs } }
          [(LinExpr.zero, bNeg), (LinExpr.ofVar bVar, bPos)]
    | .lam a =>
        (flattenTerm blk a).flatMap fun (ea, blk1) =>
          -- Branch 1: `ea ≤ 0`, so `lam ea = 0`
          let bLe0 := blk1.addIneq ea.neg
          -- Branch 2: `ea ≥ 1`, allocate `uVar = lam ea`, `wVar = 2 ^ uVar`, `wVar ≤ ea < 2 * wVar`
          let uVar := blk1.nVars
          let wVar := blk1.nVars + 1
          let bPos : FlatBlock :=
            { nVars := blk1.nVars + 2
              exps := (wVar, uVar) :: blk1.exps
              sys := { blk1.sys with
                ineqs := ea.sub (LinExpr.ofVar wVar) ::
                         (((LinExpr.ofVar wVar).smul 2).add (LinExpr.ofConst (-1))).sub ea ::
                         blk1.sys.ineqs } }
          [(LinExpr.zero, bLe0), (LinExpr.ofVar uVar, bPos)]

/-- Flatten a negation-free, quantifier-free `SemForm` into a list of `FlatBlock`s extending `blk`. -/
def flattenInto (blk : FlatBlock) : SemForm → List FlatBlock
  | .tt => [blk]
  | .ff => []
  | .le0 t => (flattenTerm blk t).map fun (e, blk') => blk'.addIneq e
  | .dvd m t => (flattenTerm blk t).map fun (e, blk') => blk'.addCong ⟨m, e⟩
  | .and φ ψ => (flattenInto blk φ).flatMap fun blk' => flattenInto blk' ψ
  | .or φ ψ => flattenInto blk φ ++ flattenInto blk ψ
  | .not _ | .ex _ => []

def flattenForm (φ : SemForm) : List FlatBlock :=
  flattenInto ⟨1, [], ⟨[], []⟩⟩ (toNNF true φ)

/-! ### Helper Operations on `LinSys` and `FlatBlock` -/

def maxList : List Nat → Nat
  | [] => 0
  | n :: ns => Nat.max n (maxList ns)

def LinSys.maxVar (s : LinSys) : Nat :=
  Nat.max
    (maxList (s.ineqs.map fun e => e.coeffs.length))
    (maxList (s.congs.map fun c => c.expr.coeffs.length))

def inExps (v : Nat) (exps : List (Nat × Nat)) : Bool :=
  exps.any fun p => p.1 == v || p.2 == v

/-- Eliminate a list of linear-only variables from a `LinSys` (producing a disjunction). -/
def elimLinVars : List Nat → List LinSys → List LinSys
  | [], syss => syss
  | v :: vs, syss => elimLinVars vs (syss.flatMap (elimLinVar v))

/-- Eliminate all linear-only variables (not occurring in `exps`) from `s`, simplifying first. -/
def elimAllLinOnly (exps : List (Nat × Nat)) (s : LinSys) : List LinSys :=
  match s.simplify? with
  | none => []
  | some s0 =>
      let vars := (List.range s0.maxVar).filter fun v => !inExps v exps
      elimLinVars vars [s0]

/-- Substitute `X_v := repl` across all inequalities and congruences of `s`. -/
def LinSys.substVar (s : LinSys) (v : Nat) (repl : LinExpr) : LinSys :=
  ⟨s.ineqs.map fun e => e.substVar v repl,
   s.congs.map fun c => ⟨c.mod, c.expr.substVar v repl⟩⟩

/-- Normalize `mod = 0` congruences in `s` into pairs of inequalities. -/
def LinSys.normalizeZeroMod (s : LinSys) : LinSys :=
  let zeroIneqs := s.congs.filterMap fun c => if c.mod = 0 then some c.expr else none
  ⟨s.ineqs ++ zeroIneqs ++ zeroIneqs.map LinExpr.neg,
   s.congs.filter fun c => c.mod ≠ 0⟩

/-- Sum of `|c|` over all coefficients in `cs` except index `skip`. -/
def sumAbsExcept (skip : Nat) : List Int → Nat → Nat
  | [], _ => 0
  | c :: cs, i => (if i = skip then 0 else c.natAbs) + sumAbsExcept skip cs (i + 1)

/-- Convert a variable-free `LinSys` (where all coefficients are 0) to a quantifier-free `SemForm`. -/
def LinSys.toSemForm (s : LinSys) : SemForm :=
  SemForm.andList
    ((s.ineqs.map fun e => SemForm.le0 e.param) ++
     (s.congs.map fun c => SemForm.dvd c.mod c.expr.param))

/-- Check if `exps` has a self-loop `(b, b)` (`X_b = 2 ^ X_b`, always unsatisfiable). -/
def hasSelfExp (exps : List (Nat × Nat)) : Bool :=
  exps.any fun p => p.1 == p.2

/-- Check if `exps` has two entries `(b, a1)` and `(b, a2)` with the same LHS `b`.
Since `2^·` is injective, `X_{a1} = X_{a2}` and we can drop `(b, a2)`. -/
def findDupBase : List (Nat × Nat) → Option (Nat × Nat × List (Nat × Nat))
  | [] => none
  | (b, a) :: rest =>
      match rest.find? (fun p => p.1 == b) with
      | some (_, a2) => some (a, a2, (b, a) :: rest.erase (b, a2))
      | none =>
          match findDupBase rest with
          | some (a1, a2, rest') => some (a1, a2, (b, a) :: rest')
          | none => none

/-- Check if `exps` has two entries `(b1, a)` and `(b2, a)` with the same exponent `a`.
If so, returns `some (b1, b2, rest)` where `rest` removes one occurrence of `(b2, a)`. -/
def findDupExp : List (Nat × Nat) → Option (Nat × Nat × List (Nat × Nat))
  | [] => none
  | (b, a) :: rest =>
      match rest.find? (fun p => p.2 == a) with
      | some (b2, _) => some (b, b2, (b, a) :: rest.erase (b2, a))
      | none =>
          match findDupExp rest with
          | some (b1, b2, rest') => some (b1, b2, (b, a) :: rest')
          | none => none

/-- Remove the first occurrence of `(b, a)` from `exps`, returning `(b, a)` paired with the rest. -/
def pickEach : List (Nat × Nat) → List ((Nat × Nat) × List (Nat × Nat))
  | [] => []
  | p :: ps => (p, ps) :: (pickEach ps).map fun (q, qs) => (q, p :: qs)

/-! ### Block Quantifier Elimination (Structural Recursion on `fuel = exps.length`) -/

/-- Eliminate `X_{bMax}` from a list of active inequalities (`e.coeff bMax ≠ 0`), given that
`X_{aMax} ≥ 2 * C + 4` and `X_{aMax} ≥ X_{a_i} + C + 1` for all other exponents, and `X_{bMax}`
does not appear in `freeIneqs` or `congs`. Calls `k` on each resulting sub-block (which has
`restExps`, strictly shorter than `exps`). -/
def elimActiveIneqs (bMax aMax : Nat) (k : LinSys → SemForm) :
    List LinExpr → List LinExpr → List LinCong → SemForm
  | [], freeIneqs, congs => k ⟨freeIneqs, congs⟩
  | e :: more, freeIneqs, congs =>
      let a := e.coeff bMax
      let T := e.param
      let C' := natLog2 (4 * a.natAbs + 4) + 3
      let subAt (s : SemTerm) : SemForm :=
        let sExpr := LinExpr.ofParam s
        let expExpr := LinExpr.ofParam (.exp s)
        let substAll := fun (ls : List LinExpr) => ls.map fun x => x.substVar bMax expExpr
        let newIneqs :=
          sExpr ::
          (LinExpr.ofVar aMax).sub sExpr ::
          sExpr.sub (LinExpr.ofVar aMax) ::
          (substAll (e :: more) ++ freeIneqs)
        k ⟨newIneqs, congs⟩
      -- Branch 1: `T = 0`
      let brZero :=
        if 0 < a then
          elimActiveIneqs bMax aMax k more
            (LinExpr.ofParam T :: LinExpr.ofParam T.neg :: freeIneqs) congs
        else .ff
      -- Branch 2: `T > 0` (i.e. `0 ≤ T - 1`)
      let tPosIneq := LinExpr.ofParam (.add T (.const (-1)))
      let Lpos := SemTerm.lam T
      let brPosHi :=
        if 0 < a then
          let geIneq := (LinExpr.ofVar aMax).sub (LinExpr.ofParam (.add Lpos (.const (C' : Int))))
          elimActiveIneqs bMax aMax k more (tPosIneq :: geIneq :: freeIneqs) congs
        else .ff
      let brPosLo :=
        let leIneq := (LinExpr.ofParam Lpos).sub
          ((LinExpr.ofVar aMax).add (LinExpr.ofConst (C' : Int)))
        elimActiveIneqs bMax aMax k more (tPosIneq :: leIneq :: freeIneqs) congs
      let brPosMid :=
        SemForm.orList ((List.range (2 * C' - 1)).map fun (idx : Nat) =>
          let δ : Int := (idx : Int) - ((C' - 1 : Nat) : Int)
          let s := SemTerm.add Lpos (.const δ)
          let sExpr := LinExpr.ofParam s
          let expExpr := LinExpr.ofParam (.exp s)
          let substAll := fun (ls : List LinExpr) => ls.map fun x => x.substVar bMax expExpr
          let newIneqs :=
            tPosIneq ::
            sExpr ::
            (LinExpr.ofVar aMax).sub sExpr ::
            sExpr.sub (LinExpr.ofVar aMax) ::
            (substAll (e :: more) ++ freeIneqs)
          k ⟨newIneqs, congs⟩)
      -- Branch 3: `T < 0` (i.e. `0 ≤ -T - 1`)
      let tNegIneq := LinExpr.ofParam (.add T.neg (.const (-1)))
      let Lneg := SemTerm.lam T.neg
      let brNegHi :=
        if 0 < a then
          let geIneq := (LinExpr.ofVar aMax).sub (LinExpr.ofParam (.add Lneg (.const (C' : Int))))
          elimActiveIneqs bMax aMax k more (tNegIneq :: geIneq :: freeIneqs) congs
        else .ff
      -- For `T < 0` and `X_{aMax} + C' ≤ Lneg`, `T` dominates and is `< 0`, so inequality fails!
      let brNegMid :=
        SemForm.orList ((List.range (2 * C' - 1)).map fun (idx : Nat) =>
          let δ : Int := (idx : Int) - ((C' - 1 : Nat) : Int)
          let s := SemTerm.add Lneg (.const δ)
          let sExpr := LinExpr.ofParam s
          let expExpr := LinExpr.ofParam (.exp s)
          let substAll := fun (ls : List LinExpr) => ls.map fun x => x.substVar bMax expExpr
          let newIneqs :=
            tNegIneq ::
            sExpr ::
            (LinExpr.ofVar aMax).sub sExpr ::
            sExpr.sub (LinExpr.ofVar aMax) ::
            (substAll (e :: more) ++ freeIneqs)
          k ⟨newIneqs, congs⟩)
      let _ := subAt
      SemForm.orList [brZero, brPosHi, brPosLo, brPosMid, brNegHi, brNegMid]

/-- Eliminate all existential variables in `(exps, sys)` by structural recursion on `fuel`
(with invariant `exps.length ≤ fuel`). -/
def elimBlock : Nat → List (Nat × Nat) → LinSys → SemForm
  | 0, _, s =>
      -- No `exps`: eliminate all linear variables and convert to quantifier-free `SemForm`.
      SemForm.orList ((elimAllLinOnly [] s).map LinSys.toSemForm)
  | fuel + 1, exps, s =>
      -- Step 1: Eliminate all linear-only variables not occurring in `exps`.
      let syss := elimAllLinOnly exps s
      SemForm.orList (syss.map fun s1 =>
        match exps with
        | [] => s1.toSemForm
        | _ =>
            if hasSelfExp exps then .ff
            else match findDupBase exps with
            | some (a1, a2, restExps) =>
                -- `X_b = 2^{X_{a1}}` and `X_b = 2^{X_{a2}}` implies `X_{a1} = X_{a2}`.
                let eqIneqs :=
                  [(LinExpr.ofVar a1).sub (LinExpr.ofVar a2),
                   (LinExpr.ofVar a2).sub (LinExpr.ofVar a1)]
                elimBlock fuel restExps ⟨eqIneqs ++ s1.ineqs, s1.congs⟩
            | none =>
            -- Step 2: Check for duplicate exponent `(b1, a)` and `(b2, a)`.
            match findDupExp exps with
            | some (b1, b2, restExps) =>
                -- `X_{b1} = 2^{X_a}` and `X_{b2} = 2^{X_a}` is equivalent to `X_{b1} = 2^{X_a}` and `X_{b1} = X_{b2}`.
                let eqIneqs :=
                  [(LinExpr.ofVar b1).sub (LinExpr.ofVar b2),
                   (LinExpr.ofVar b2).sub (LinExpr.ofVar b1)]
                elimBlock fuel restExps ⟨eqIneqs ++ s1.ineqs, s1.congs⟩
            | none =>
                -- Step 3: Normalize `mod = 0` congruences to inequalities.
                let s2 := s1.normalizeZeroMod
                -- Step 4: Branch on which `(bMax, aMax) ∈ exps` maximizes `X_{aMax}`.
                SemForm.orList ((pickEach exps).map fun ((bMax, aMax), restExps) =>
                  if restExps.any (fun p => p.2 == bMax) then .ff
                  else
                  -- Add `X_{aMax} ≥ X_a` for all `(_, a) ∈ restExps`.
                  let maxIneqs := restExps.map fun (_, a) =>
                    (LinExpr.ofVar aMax).sub (LinExpr.ofVar a)
                  let s3 : LinSys := ⟨maxIneqs ++ s2.ineqs, s2.congs⟩
                  -- Compute dominance gap `C` from all inequalities in `s3`.
                  let maxS := maxList (s3.ineqs.map fun e => sumAbsExcept bMax e.coeffs 0)
                  let C := natLog2 (4 * maxS + 1) + 3
                  -- Compute threshold `x0 = max (2 * C + 4) (max v2(m))`.
                  let maxV2 := maxList (s3.congs.map fun c => (splitTwo c.mod).1)
                  let x0 := Nat.max (2 * C + 4) maxV2
                  -- Branch A: `X_{aMax} = c < x0`.
                  let brSmall := SemForm.orList ((List.range x0).map fun (c : Nat) =>
                    let sSub := s3.substVar bMax (LinExpr.ofConst ((2 ^ c : Nat) : Int))
                    let eqIneqs :=
                      [(LinExpr.ofVar aMax).sub (LinExpr.ofConst (c : Int)),
                       (LinExpr.ofConst (c : Int)).sub (LinExpr.ofVar aMax)]
                    elimBlock fuel restExps ⟨eqIneqs ++ sSub.ineqs, sSub.congs⟩)
                  -- Branch B: `X_{aMax} - X_{a_i} = δ` for some `(b_i, a_i) ∈ restExps` and `δ ≤ C`.
                  let brClose := SemForm.orList (restExps.flatMap fun (bi, ai) =>
                    (List.range (C + 1)).map fun (δ : Nat) =>
                      let sSub := s3.substVar bMax ((LinExpr.ofVar bi).smul ((2 ^ δ : Nat) : Int))
                      let diffExpr := (LinExpr.ofVar aMax).sub (LinExpr.ofVar ai)
                      let eqIneqs :=
                        [diffExpr.sub (LinExpr.ofConst (δ : Int)),
                         (LinExpr.ofConst (δ : Int)).sub diffExpr]
                      elimBlock fuel restExps ⟨eqIneqs ++ sSub.ineqs, sSub.congs⟩)
                  -- Branch C: `X_{aMax} ≥ x0` and `X_{aMax} ≥ X_{a_i} + C + 1` for all `(_, a_i) ∈ restExps`.
                  let sepIneqs :=
                    (LinExpr.ofVar aMax).sub (LinExpr.ofConst (x0 : Int)) ::
                    restExps.map fun (_, ai) =>
                      ((LinExpr.ofVar aMax).sub (LinExpr.ofVar ai)).sub (LinExpr.ofConst ((C + 1 : Nat) : Int))
                  let s4 : LinSys := ⟨sepIneqs ++ s3.ineqs, s3.congs⟩
                  -- Clear `X_{bMax}` from all congruences via period `P = lcm of ord2Mod`.
                  let activeCongs := s4.congs.filter fun c => c.expr.coeff bMax ≠ 0
                  let P := lcmList (activeCongs.map fun c => ord2Mod (splitTwo c.mod).2)
                  let freeIneqs := s4.ineqs.filter fun e => e.coeff bMax = 0
                  let activeIneqs := s4.ineqs.filter fun e => e.coeff bMax ≠ 0
                  let brSep := SemForm.orList ((List.range P).map fun (r : Nat) =>
                    let modCong : LinCong := ⟨P, (LinExpr.ofVar aMax).sub (LinExpr.ofConst (r : Int))⟩
                    let clearedCongs := modCong :: s4.congs.map fun c =>
                      if c.expr.coeff bMax = 0 then c
                      else
                        let p := ord2Mod (splitTwo c.mod).2
                        let cls := twoPowModClass c.mod (r % p)
                        ⟨c.mod, c.expr.substVar bMax (LinExpr.ofConst (cls : Int))⟩
                    elimActiveIneqs bMax aMax (elimBlock fuel restExps) activeIneqs freeIneqs clearedCongs)
                  SemForm.orList [brSmall, brClose, brSep]))

/-- Eliminate a single existential quantifier `∃ x : Nat, φ` where `φ` is quantifier-free. -/
def elimEx (φ : SemForm) : SemForm :=
  SemForm.orList ((flattenForm φ).map fun blk => elimBlock blk.exps.length blk.exps blk.sys)

/-- Full quantifier elimination for `SemForm`. -/
def qe : SemForm → SemForm
  | .tt => .tt
  | .ff => .ff
  | .le0 t => .le0 t
  | .dvd m t => .dvd m t
  | .not φ => .not (qe φ)
  | .and φ ψ => .and (qe φ) (qe ψ)
  | .or φ ψ => .or (qe φ) (qe ψ)
  | .ex φ => elimEx (qe φ)

/-- Decision procedure for closed `SemForm` sentences. -/
def decideSem (φ : SemForm) : Bool :=
  (qe φ).evalBool (fun _ => 0)

end FODecide.Semenov
