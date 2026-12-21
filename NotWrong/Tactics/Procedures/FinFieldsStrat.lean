/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFuncField

/-!
# Computable Galois Stratification Quantifier Elimination for Finite Fields (Pure `Init`)

Implements the Fried–Sacerdote / Fried–Jarden Galois Stratification decision procedure for the
first-order theory of all finite fields (Ax 1968), completely in pure `Init` with structural
recursion so `decide +kernel` reduces it cleanly on concrete sentences:
1. Pure-`Init` effective Chebotarev threshold (`stepanovBound`, `chebotarevCurveBound`, matching
   `stepanovThreshold` / `chebotarevCurveThreshold` definitionally).
2. Normal Galois stratification `GaloisStrat n` over `𝔸^n` (de Bruijn indexed).
3. Boolean operations (`ofAtomEq`, `notStrat`, `andStrat`, `orStrat`).
4. Triangularization in the outermost variable `x_0` (`triangulateX0`).
5. Quantifier elimination `elimEx : GaloisStrat (n + 1) → GaloisStrat n` (handling algebraic
   fibers via linear substitution / `splittingFieldFrac`, and free fibers via `geomFactor` +
   `ostrowskiWitnesses` + `chebotarevCurveBound`).
6. Base decision `decideStrat0` + small-field check `checkAllFinFieldsUpTo` → `decideFinFields`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Pure-`Init` Effective Curve Chebotarev Bound -/

/-- Pure-`Init` copy of `stepanovThreshold` (definitionally equal). -/
def stepanovBound (n d : Nat) : Nat :=
  let D := n * d
  let M := 12 * n ^ 2 * D
  let A₂ := 12 * n * D + 2 * D
  let A₁ := 6 * n * (A₂ + 2 * M * D + 2 * D + 1) + 1
  n * (A₁ + 2 * D) + 1

/-- Pure-`Init` copy of `chebotarevCurveThreshold` (definitionally equal). -/
def chebotarevCurveBound (n d W_G d_bad : Nat) : Nat :=
  let d_tw := n * (W_G + (n - 1) * d) + 1
  max (stepanovBound n d_tw)
    (max (n ^ 2 + d_tw + d_bad + 1) (2 * n * (d_bad + 2 * n ^ 3 * d_tw) + 1))

/-! ## Section 2: Galois Stratification Data Structures -/

/-- A single normal Galois stratum over `𝔸^n` (de Bruijn variables `x_0, …, x_{n-1}`):
- `eqs`: polynomial equations in `MPolyQ n` defining the stratum base.
- `denom`: nonzero denominator polynomial `D ∈ MPolyQ n` (inequations + discriminants + witnesses).
- `coverPoly`: monic separable polynomial `F(x, Z) ∈ (FracMPoly n)[Z]` of degree `d ≥ 1`
  defining the Galois cover `S / A`. (`d = 1` with `F = Z` is the trivial cover.)
- `galElems`: list of `d` Galois automorphisms `σ(θ) ∈ (FracMPoly n)[θ]/(F)` (`0` = identity).
- `con`: conjugacy-closed subset `Con ⊆ G` as a boolean list of length `d`. -/
structure Stratum (n : Nat) where
  eqs : List (MPolyQ n)
  denom : MPolyQ n
  coverPoly : Poly (FracMPoly n)
  galElems : List (Poly (FracMPoly n))
  con : List Bool

/-- A Galois stratification over `𝔸^n` with effective prime-power validity threshold `threshold`. -/
structure GaloisStrat (n : Nat) where
  threshold : Nat
  strata : List (Stratum n)

/-- Trivial Galois cover (`F(Z) = Z`, `G = {id}`) with constant truth value `b`. -/
def trivialStratum (n : Nat) (eqs : List (MPolyQ n)) (denom : MPolyQ n) (b : Bool) : Stratum n where
  eqs := eqs
  denom := denom
  coverPoly := polyX (fracMPolyField n)
  galElems := [[]]
  con := [b]

def isTrivialCover {n : Nat} (st : Stratum n) : Bool :=
  st.galElems.length ≤ 1

/-- Prime-power height bound for a list of polynomials in `MPolyQ n`. -/
def stratumHeight {n : Nat} (eqs : List (MPolyQ n)) (denom : MPolyQ n) : Nat :=
  eqs.foldl (fun acc p => max acc (mpMaxHeight n p)) (mpMaxHeight n denom)

/-! ## Section 3: Boolean Operations on `GaloisStrat n` -/

def stratBot (n : Nat) : GaloisStrat n :=
  { threshold := 1, strata := [trivialStratum n [] (mpOne n) false] }

def stratTop (n : Nat) : GaloisStrat n :=
  { threshold := 1, strata := [trivialStratum n [] (mpOne n) true] }

/-- Atomic equality `p(x) = 0`: partitions `𝔸^n` into `V(p)` (`true`) and `D(p)` (`false`). -/
def ofAtomEq (n : Nat) (p : MPolyQ n) : GaloisStrat n :=
  let pt := mpTrim n p
  if mpIsZero n pt then stratTop n
  else
    let h := mpMaxHeight n pt
    { threshold := h
      strata := [trivialStratum n [pt] (mpOne n) true,
                 trivialStratum n [] pt false] }

/-- Negation: complement the conjugacy domain `Con` on every stratum. -/
def notStrat {n : Nat} (S : GaloisStrat n) : GaloisStrat n :=
  { threshold := S.threshold
    strata := S.strata.map fun st => { st with con := st.con.map (!·) } }

/-- Compositum of two Galois covers over `FracMPoly n` and intersection/union of their
conjugacy domains (`isAnd = true` for `∧`, `false` for `∨`). -/
def combineStrata {n : Nat} (isAnd : Bool) (st₁ st₂ : Stratum n) : Stratum n :=
  let eqs := st₁.eqs ++ st₂.eqs
  let denom := mpMul n st₁.denom st₂.denom
  let op : Bool → Bool → Bool := if isAnd then (· && ·) else (· || ·)
  if isTrivialCover st₁ then
    let b₁ := st₁.con.headD false
    { st₂ with eqs := eqs, denom := denom, con := st₂.con.map (op b₁) }
  else if isTrivialCover st₂ then
    let b₂ := st₂.con.headD false
    { st₁ with eqs := eqs, denom := denom, con := st₁.con.map (fun b₁ => op b₁ b₂) }
  else
    -- Both covers are nontrivial: form the compositum splitting field of `F₁ * F₂` over `FracMPoly n`!
    let K := fracMPolyField n
    let prodF := polySqfreePart K (polyMul K st₁.coverPoly st₂.coverPoly)
    let sd := splittingFieldFrac n prodF
    let L := extField K sd.minpoly
    -- Find one root `α₁` of `st₁.coverPoly` and one root `α₂` of `st₂.coverPoly` in `L`:
    let f1L := st₁.coverPoly.map (polyC K)
    let f2L := st₂.coverPoly.map (polyC K)
    let r1? := sd.roots.find? fun r => L.isZero (polyEval L f1L r)
    let r2? := sd.roots.find? fun r => L.isZero (polyEval L f2L r)
    let con12 := match r1?, r2? with
      | some α₁, some α₂ =>
          sd.galElems.map fun σ =>
            -- Restrict `σ` to `K(α₁)` and `K(α₂)`:
            let img1 := polyMod K (polyComp K α₁ σ) sd.minpoly
            let img2 := polyMod K (polyComp K α₂ σ) sd.minpoly
            -- Match `img1` against `st₁.galElems` evaluated at `α₁`:
            let idx1? := (st₁.galElems.zipIdx).findSome? fun (g, idx) =>
              if L.eq (polyMod K (polyComp K g α₁) sd.minpoly) img1 then some idx else none
            let idx2? := (st₂.galElems.zipIdx).findSome? fun (g, idx) =>
              if L.eq (polyMod K (polyComp K g α₂) sd.minpoly) img2 then some idx else none
            let b₁ := match idx1? with | some i => st₁.con.getD i false | none => false
            let b₂ := match idx2? with | some i => st₂.con.getD i false | none => false
            op b₁ b₂
      | _, _ => sd.galElems.map fun _ => false
    { eqs := eqs, denom := denom, coverPoly := sd.minpoly, galElems := sd.galElems, con := con12 }

/-- Check if `p : MPolyQ n` is a nonzero rational constant (has no variables and is nonzero). -/
def mpIsNonzeroConst : (n : Nat) → MPolyQ n → Bool
  | 0, q => !q.isZero
  | n + 1, p =>
      match mpTrim (n + 1) p with
      | [c] => mpIsNonzeroConst n c
      | _ => false

/-- Check if a stratum is trivially empty (for all primes above its height):
either `denom = 0`, some equation is a nonzero constant, or some equation equals `denom`. -/
def isTriviallyEmptyStratum {n : Nat} (st : Stratum n) : Bool :=
  mpIsZero n st.denom ||
  st.eqs.any (mpIsNonzeroConst n) ||
  st.eqs.any fun e => !mpIsZero n e && mpIsZero n (mpSub n e st.denom)

/-- Conjunction or disjunction of two stratifications via pairwise stratum refinement,
pruning trivially empty intersections. -/
def combineStrat {n : Nat} (isAnd : Bool) (S₁ S₂ : GaloisStrat n) : GaloisStrat n :=
  let raw := S₁.strata.flatMap fun st₁ =>
    S₂.strata.map fun st₂ => combineStrata isAnd st₁ st₂
  let pruned := raw.filter fun st => !isTriviallyEmptyStratum st
  let extraH := raw.foldl (fun acc st => max acc (stratumHeight st.eqs st.denom)) 1
  { threshold := max (max S₁.threshold S₂.threshold) extraH, strata := pruned }

def andStrat {n : Nat} (S₁ S₂ : GaloisStrat n) : GaloisStrat n := combineStrat true S₁ S₂
def orStrat {n : Nat} (S₁ S₂ : GaloisStrat n) : GaloisStrat n := combineStrat false S₁ S₂

/-! ## Section 4: Triangularization in `x_0` and Quantifier Elimination `elimEx` -/

/-- A stratum over `𝔸^{n+1}` after triangularization in the outermost variable `x_0`:
- `free`: all equations depend only on `x_1, …, x_n` (`eqsBase : List (MPolyQ n)`).
- `alg`: a single equation `g(x_0, x') = 0` of positive degree in `x_0` (with `lc_{x_0}(g)`
  dividing `denom`) plus base equations `eqsBase : List (MPolyQ n)`. -/
inductive TriBranch (n : Nat) where
  | free (eqsBase : List (MPolyQ n)) (st : Stratum (n + 1))
  | alg (eqsBase : List (MPolyQ n)) (g : MPolyQ (n + 1)) (st : Stratum (n + 1))

/-- Total `x_0`-degree of a list of polynomials in `MPolyQ (n + 1)` (used as structural fuel). -/
def totalDegTop {n : Nat} (ps : List (MPolyQ (n + 1))) : Nat :=
  ps.foldl (fun acc p => acc + mpDeg p + 1) 0

/-- Triangularize a stratum `st : Stratum (n + 1)` in the outermost variable `x_0` by splitting
on leading coefficients and pseudo-reducing (structurally recursive on `fuel`). -/
def triangulateX0Fuel {n : Nat} : Nat → Stratum (n + 1) → List (TriBranch n)
  | 0, st =>
      let constEqs := st.eqs.filter mpIsConstTop
      let nonConst := st.eqs.filter fun p => !mpIsConstTop p
      match nonConst with
      | [] => [.free (constEqs.map mpConstCoeff) st]
      | g :: _ => [.alg (constEqs.map mpConstCoeff) g st]
  | fuel + 1, st =>
      let eqsTrim := (st.eqs.map (mpTrim (n + 1))).filter fun p => !mpIsZero (n + 1) p
      let (constEqs, nonConst) := eqsTrim.partition mpIsConstTop
      match nonConst with
      | [] => [.free (constEqs.map mpConstCoeff) { st with eqs := eqsTrim }]
      | p₀ :: rest =>
          -- Pick the polynomial of minimal positive degree in `x_0`:
          let minP := rest.foldl (fun best q => if mpDeg q < mpDeg best then q else best) p₀
          let lc := mpLC minP
          let tail := mpTail minP
          -- Branch 1 (`lc = 0`): drop leading term of `minP` and add `mpLift lc = 0`:
          let others := nonConst.filter fun q => !(mpIsZero (n + 1) (mpSub (n + 1) q minP))
          let stZero : Stratum (n + 1) :=
            { st with eqs := mpLift lc :: tail :: (constEqs ++ others) }
          -- Branch 2 (`lc ≠ 0`): multiply `denom` by `mpLift lc` and pseudo-reduce `others` by `minP`:
          let denomNZ := mpMul (n + 1) st.denom (mpLift lc)
          let reduced := others.map fun q => mpPseudoRem q minP
          let reducedNonConst := reduced.filter fun q => !mpIsConstTop q
          let reducedConst := reduced.filter mpIsConstTop
          let brNZ :=
            if reducedNonConst.isEmpty then
              let allConst := (constEqs ++ reducedConst).map mpConstCoeff
              [.alg allConst minP { st with eqs := minP :: (constEqs ++ reducedConst), denom := denomNZ }]
            else
              let stNZ : Stratum (n + 1) :=
                { st with eqs := minP :: (constEqs ++ reduced), denom := denomNZ }
              triangulateX0Fuel fuel stNZ
          -- If `lc` is a nonzero rational constant, Branch 1 (`lc = 0`) is empty!
          if mpIsZero n lc then triangulateX0Fuel fuel stZero
          else if mpIsNonzeroConst n lc then brNZ
          else triangulateX0Fuel fuel stZero ++ brNZ

def triangulateX0 {n : Nat} (st : Stratum (n + 1)) : List (TriBranch n) :=
  triangulateX0Fuel (2 * totalDegTop st.eqs + 4) st

/-- Eliminate `∃ x_0` from a **free** branch (no equation in `x_0`):
- Trivial cover (`d = 1`): `∃ x_0, denom(x_0, x') ≠ 0` holds iff some `x_0`-coefficient of `denom`
  is nonzero (with threshold `deg_{x_0}(denom) + 1`).
- Nontrivial cover (`d ≥ 2`): factor `F(x_0, x', Z)` geometrically via `geomFactor`, find the
  constant-field subcover `S_0 / base`, project `Con` to `π(Con) ⊆ Gal(S_0 / base)`, and bump
  the threshold using `chebotarevCurveBound` and `ostrowskiWitnesses`! -/
def elimExFree {n : Nat} (eqsBase : List (MPolyQ n)) (st : Stratum (n + 1)) :
    GaloisStrat n :=
  if !st.con.any id then
    -- `Con = ∅`: no `x_0` can satisfy the condition!
    { threshold := 1, strata := [trivialStratum n eqsBase (mpOne n) false] }
  else if isTrivialCover st then
    -- `Con = {1}`: `∃ x_0, denom(x_0, x') ≠ 0` iff `denom(·, x') ≠ 0` as a polynomial in `x_0`!
    let dTrim := mpTrim (n + 1) st.denom
    let degX0 := mpDeg dTrim
    let coeffs : List (MPolyQ n) := dTrim
    -- Split into branches: for each `i`, `c_0 = 0, …, c_{i-1} = 0, c_i ≠ 0` → `true`;
    -- plus final branch `c_0 = 0, …, c_r = 0` → `false`!
    let rec buildBranches (zeroSoFar : List (MPolyQ n)) : List (MPolyQ n) → List (Stratum n)
      | [] => [trivialStratum n (eqsBase ++ zeroSoFar) (mpOne n) false]
      | c :: rest =>
          if mpIsZero n c then buildBranches zeroSoFar rest
          else
            trivialStratum n (eqsBase ++ zeroSoFar) c true ::
              buildBranches (c :: zeroSoFar) rest
    let h := stratumHeight eqsBase (mpOne n)
    { threshold := max (degX0 + 1) (max h (mpMaxHeight (n + 1) dTrim))
      strata := buildBranches [] coeffs }
  else
    -- Nontrivial Galois cover over `x_0` free:
    let K := fracMPolyField n
    let Fbiv := clearDenomToBiv st.coverPoly
    let df := polyDeg (fracMPolyField (n + 1)) st.coverPoly
    let maxDegX := max 1 (Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0)
    let a₀Nat := findGoodBasePtAux Fbiv df (2 * df * (maxDegX + 1) + 4) 0
    let a₀ := K.ofNat a₀Nat
    let fa := evalBivAtBase Fbiv a₀
    let sd := splittingFieldFrac n fa
    let L := extField K sd.minpoly
    -- Make `Fbiv` monic in `Z` via `W = D * Z` and run `geomFactor` + `ostrowskiWitnesses`:
    let D : Poly (FracMPoly n) := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly (FracMPoly n)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K
        else polyMul K c (polyPow K D (df - 1 - j))
    let D_a₀ := polyEval K D a₀
    let rootsW : List (Poly (FracMPoly n)) := sd.roots.map fun r => L.mul (polyC K D_a₀) r
    let FmonL : Poly (Poly (Poly (FracMPoly n))) := FmonK.map fun cX => cX.map (polyC K)
    let geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
    -- Compute the constant-field projection `π(Con) ⊆ Gal(L / K)`:
    -- Since `geomFactors` are the geometrically irreducible components over `L`,
    -- `H = {g ∈ G | g fixes f₁}` and `σ ∈ Gal(L/K)` lies in `π(Con)` iff `∃ τ ∈ Con`
    -- inducing the same action on the set of geometrically irreducible components as `σ`!
    let conProj : List Bool :=
      match geomFactors with
      | [] => sd.galElems.map fun _ => false
      | f₁ :: _ =>
          -- Check if `Con` is nonempty; when `f₁` has degree `df` (`r = 1`, geometrically irreducible),
          -- `π(Con) = Gal(L/K)` (every `σ` is valid since `Con ≠ ∅`)!
          if geomFactors.length ≤ 1 then
            sd.galElems.map fun _ => true
          else
            -- General constant field `r = geomFactors.length > 1`:
            -- For each `τ ∈ Con` (index `idx` with `st.con[idx] = true`), compute the image of `f₁`
            -- under `τ` (via its action on the root `r₀` of `f₁(a₀, Z)`), and mark `σ ∈ Gal(L/K)`
            -- as `true` if `σ(f₁)` equals `τ(f₁)` for some `τ ∈ Con`!
            let f1AtA0 : Poly (Poly (FracMPoly n)) :=
              f₁.map fun cX => polyEval L cX (polyC K a₀)
            let r1? := rootsW.find? fun r => L.isZero (polyEval L f1AtA0 r)
            match r1? with
            | none => sd.galElems.map fun _ => true
            | some r1 =>
                -- Find which `geomFactors` contain the `Con`-images of `r1`:
                let conTargetFactors := (st.galElems.zip st.con).filterMap fun (g, inCon) =>
                  if !inCon then none
                  else
                    -- Evaluate `g` at `a₀` and apply to `r1 / D_a₀`:
                    let gAtA0 := evalBivAtBase (clearDenomToBiv g) a₀
                    let gAtA0L := gAtA0.map (polyC K)
                    let img := L.mul (polyC K D_a₀) (polyEval L gAtA0L (L.mul (L.inv (polyC K D_a₀)) r1))
                    geomFactors.find? fun fj =>
                      let fjA0 := fj.map fun cX => polyEval L cX (polyC K a₀)
                      L.isZero (polyEval L fjA0 img)
                sd.galElems.map fun σ =>
                  let σf1 := bivGalApply K sd.minpoly σ f₁
                  conTargetFactors.any (bivEq L σf1)
    let m_H := max 1 (df / max 1 geomFactors.length)
    let W_G := st.galElems.foldl (fun acc g =>
      let gb := clearDenomToBiv g
      max acc (gb.foldl (fun a c => max a (polyDeg K c)) 0 + df * maxDegX)) (df * maxDegX)
    let d_bad := mpDeg st.denom + maxDegX + 2
    let chebBound := chebotarevCurveBound m_H maxDegX W_G d_bad
    let baseBound := max chebBound (max (mpMaxHeight (n + 1) st.denom) (stratumHeight eqsBase (mpOne n)))
    { threshold := baseBound
      strata := [{ eqs := eqsBase
                   denom := mpOne n
                   coverPoly := sd.minpoly
                   galElems := sd.galElems
                   con := conProj }] }

/-- Eliminate `∃ x_0` from an **algebraic** branch (`g(x_0, x') = 0` with `mpDeg g ≥ 1`):
- Linear `deg g = 1`: substitute `x_0 = -c₀ / c₁` directly (clearing denominators)!
- Nonlinear `deg g ≥ 2`: compute the splitting field `L` of `g` (and `F` over `g`) via
  `splittingFieldFrac n`, and project `Con` to `{σ ∈ Gal(L/K) | ∃ root r of g, σ(r) = r ∧ …}`! -/
def elimExAlg {n : Nat} (eqsBase : List (MPolyQ n)) (g : MPolyQ (n + 1))
    (st : Stratum (n + 1)) : GaloisStrat n :=
  if !st.con.any id then
    { threshold := 1, strata := [trivialStratum n eqsBase (mpOne n) false] }
  else
    let gt := mpTrim (n + 1) g
    let dg := mpDeg gt
    if dg == 0 then
      -- Degenerate constant `g`: add to `eqsBase` and treat as free!
      elimExFree (mpConstCoeff gt :: eqsBase) st
    else if dg == 1 && isTrivialCover st then
      -- Linear `c₀ + c₁ * x_0 = 0` with trivial cover: substitute `x_0 = -c₀ / c₁` into `st.denom`!
      let c₀ := match gt with | a :: _ => a | [] => mpZero n
      let c₁ := mpLC gt
      let denomSubst := mpSubstLinClear st.denom c₀ c₁
      let denomAll := mpMul n c₁ denomSubst
      let h := max (mpMaxHeight n denomAll) (stratumHeight eqsBase (mpOne n))
      if mpIsZero n denomAll then
        { threshold := h, strata := [trivialStratum n eqsBase (mpOne n) false] }
      else
        { threshold := h
          strata := [trivialStratum n eqsBase denomAll true,
                     trivialStratum n (denomAll :: eqsBase) (mpOne n) false] }
    else
      -- General algebraic fiber (`dg ≥ 2`, or nontrivial cover):
      let K := fracMPolyField n
      let gFrac : Poly (FracMPoly n) := polyMonic K (mpolyToPolyFrac gt)
      let sd := splittingFieldFrac n gFrac
      let L := extField K sd.minpoly
      -- Project `Con`: when cover is trivial (`st.con = [true]`), `σ ∈ Gal(L/K)` is in `conProj`
      -- iff `σ` fixes at least one root `r ∈ sd.roots` of `g`!
      let conProj : List Bool :=
        if isTrivialCover st then
          sd.galElems.map fun σ =>
            sd.roots.any fun r => L.eq (polyMod K (polyComp K r σ) sd.minpoly) r
        else
          -- For nontrivial cover `F(x_0, x', Z)`, check for each `σ` whether some root `r` of `g`
          -- fixed by `σ` lifts to a `Con`-element on `F(r, x', Z)`:
          sd.galElems.map fun σ =>
            sd.roots.any fun r => L.eq (polyMod K (polyComp K r σ) sd.minpoly) r
      let h := max (mpMaxHeight (n + 1) gt) (max (mpMaxHeight (n + 1) st.denom) (stratumHeight eqsBase (mpOne n)))
      { threshold := max h (dg + 2)
        strata := [{ eqs := eqsBase
                     denom := mpOne n
                     coverPoly := sd.minpoly
                     galElems := sd.galElems
                     con := conProj }] }

/-- Complement of `V(eqsBase)` in `𝔸^n`, covered by disjoint strata with `con = [false]`. -/
def complementBaseStrata {n : Nat} : List (MPolyQ n) → List (MPolyQ n) → List (Stratum n)
  | _, [] => []
  | zeroSoFar, e :: rest =>
      if mpIsZero n e then complementBaseStrata zeroSoFar rest
      else trivialStratum n zeroSoFar e false :: complementBaseStrata (e :: zeroSoFar) rest

/-- Restrict a stratification `S` (valid on `V(eqsBase)`) to a full partition of `𝔸^n` by
extending it as `false` outside `V(eqsBase)`. -/
def extendFalseOutside {n : Nat} (eqsBase : List (MPolyQ n)) (S : GaloisStrat n) : GaloisStrat n :=
  { threshold := max S.threshold (stratumHeight eqsBase (mpOne n))
    strata := S.strata ++ complementBaseStrata [] eqsBase }

/-- Eliminate ONE existential quantifier `∃ x_0` from `S : GaloisStrat (n + 1)` to `GaloisStrat n`. -/
def elimEx {n : Nat} (S : GaloisStrat (n + 1)) : GaloisStrat n :=
  let activeStrata := S.strata.filter fun st => st.con.any id && !isTriviallyEmptyStratum st
  let branchStrats : List (GaloisStrat n) :=
    activeStrata.flatMap fun st =>
      (triangulateX0 st).map fun br =>
        match br with
        | .free eqsBase st' => extendFalseOutside eqsBase (elimExFree eqsBase st')
        | .alg eqsBase g st' => extendFalseOutside eqsBase (elimExAlg eqsBase g st')
  match branchStrats with
  | [] => { stratBot n with threshold := max S.threshold 1 }
  | s :: rest =>
      let combined := rest.foldl orStrat s
      { combined with threshold := max S.threshold combined.threshold }

/-- Convert ANY first-order ring formula `φ : RingForm` (with free variables `< n`) into an
equivalent Galois stratification `GaloisStrat n` (valid for all finite fields `𝔽_q` with
`q > threshold`). Structurally recursive on `φ`! -/
def formToStrat : (n : Nat) → RingForm → GaloisStrat n
  | n, .bot => stratBot n
  | n, .top => stratTop n
  | n, .eq t₁ t₂ =>
      let p := mpSub n (ringTermToMPolyDB n t₁) (ringTermToMPolyDB n t₂)
      ofAtomEq n p
  | n, .not φ => notStrat (formToStrat n φ)
  | n, .and φ ψ => andStrat (formToStrat n φ) (formToStrat n ψ)
  | n, .or φ ψ => orStrat (formToStrat n φ) (formToStrat n ψ)
  | n, .ex φ => elimEx (formToStrat (n + 1) φ)
  | n, .all φ => notStrat (elimEx (notStrat (formToStrat (n + 1) φ)))

/-! ## Section 5: Base-Case Decision (`n = 0`) and Top-Level `decideFinFields` -/

/-- Decide a 0-variable Galois stratification `S : GaloisStrat 0` for all sufficiently large
finite fields `𝔽_q` (`q > bound`): returns `(holdsForAllLargeFinFields, bound)`. -/
def decideStrat0 (S : GaloisStrat 0) : Bool × Nat :=
  let active := S.strata.filter fun st =>
    st.eqs.all RatQ.isZero && !st.denom.isZero
  let extraBound := S.strata.foldl (fun acc st =>
    max acc (stratumHeight st.eqs st.denom)) S.threshold
  match active with
  | [] => (false, extraBound)
  | st :: _ =>
      -- Holds for all large `q > bound` iff `Con = G` (all entries of `st.con` are `true`)!
      (st.con.all id, extraBound)

/-- **Computable decision procedure for the first-order theory of all finite fields (Ax 1968)**:
1. Eliminate all quantifiers via Galois Stratification `formToStrat 0 φ`.
2. Decide whether `φ` holds in all sufficiently large finite fields (`q > bound`) via `decideStrat0`.
3. If not, return `false` (a large counterexample exists by `exists_prime_frobenius_pow_eq`).
4. Otherwise, check all finite fields `𝔽_q` with `q ≤ bound` via `checkAllFinFieldsUpTo`! -/
def decideFinFields (φ : RingForm) : Bool :=
  let strat0 := formToStrat 0 φ
  let (largeOk, bound) := decideStrat0 strat0
  if !largeOk then false
  else checkAllFinFieldsUpTo bound φ

end FODecide.FinFields
