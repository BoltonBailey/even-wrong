/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsFuncField

/-!
# Generic Tower of Rational Function & Algebraic Extensions (Pure `Init`)

Provides a generic `RatFuncPoly α` (pairs `(num, den) : Poly α × Poly α`) over any `CompField α`,
together with:
1. `ratFuncField K : CompField (RatFuncPoly α)` representing `K(X)`.
2. `factorPolyRatFunc K factorK : Poly (RatFuncPoly α) → List (Poly (RatFuncPoly α))` — the
   generic Hensel + Galois-orbit factorizer over `K(X)` given `factorK` over `K`.
3. `BaseTower n` — an `n`-step triangular tower of transcendental (`free`) and irreducible
   algebraic (`alg g`) extensions of a base field `K₀` (either `ℚ` or `𝔽_p`), with uniform
   `CompField`, factorizer, and splitting-field operations by structural recursion on the tower.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Generic Rational Function Field `RatFuncPoly α` = `K(X)` -/

/-- Element of the rational function field `K(X)` over a computable field `K` (`α`),
represented as a pair `(num, den)` of polynomials in `K[X]` with `den ≠ 0`. -/
structure RatFuncPoly (α : Type) where
  num : Poly α
  den : Poly α

section RatFuncOverK

variable {α : Type} (K : CompField α)

def rfZero : RatFuncPoly α := ⟨[], polyOne K⟩
def rfOne : RatFuncPoly α := ⟨polyOne K, polyOne K⟩
def rfOfPoly (p : Poly α) : RatFuncPoly α := ⟨polyTrim K p, polyOne K⟩
def rfC (a : α) : RatFuncPoly α := ⟨polyC K a, polyOne K⟩
def rfX : RatFuncPoly α := ⟨polyX K, polyOne K⟩

/-- Computable field dictionary for `K(X)` over any `CompField α`. -/
def ratFuncField : CompField (RatFuncPoly α) where
  zero := rfZero K
  one := rfOne K
  add a b :=
    if polyIsZero K a.num then b
    else if polyIsZero K b.num then a
    else ⟨polyAdd K (polyMul K a.num b.den) (polyMul K b.num a.den), polyMul K a.den b.den⟩
  sub a b :=
    if polyIsZero K b.num then a
    else ⟨polySub K (polyMul K a.num b.den) (polyMul K b.num a.den), polyMul K a.den b.den⟩
  neg a := ⟨polyNeg K a.num, a.den⟩
  mul a b :=
    if polyIsZero K a.num || polyIsZero K b.num then rfZero K
    else ⟨polyMul K a.num b.num, polyMul K a.den b.den⟩
  inv a :=
    if polyIsZero K a.num then rfZero K
    else ⟨a.den, a.num⟩
  isZero a := polyIsZero K a.num
  eq a b := polyIsZero K (polySub K (polyMul K a.num b.den) (polyMul K b.num a.den))

/-- Clear `X`-denominators of `F ∈ K(X)[Z]` to get a bivariate polynomial in `K[X][Z]`. -/
def rfClearDenom (F : Poly (RatFuncPoly α)) : Poly (Poly α) :=
  let rec go (pref : Poly α) : List (RatFuncPoly α) → List (Poly α)
    | [] => []
    | c :: rest =>
        let suff := rest.foldl (fun acc g => polyMul K acc g.den) (polyOne K)
        polyMul K c.num (polyMul K pref suff) :: go (polyMul K pref c.den) rest
  go (polyOne K) F

/-- Evaluate `F ∈ K[X][Z]` at `X = a₀ : α` to get `F(a₀, Z) ∈ K[Z]`. -/
def rfEvalBase (F : Poly (Poly α)) (a₀ : α) : Poly α :=
  polyTrim K (F.map fun c => polyEval K c a₀)

/-- Find the first `k ∈ {0, 1, …, fuel - 1}` such that `F(k, Z) ∈ K[Z]` has degree `df`
and is squarefree in `Z` (for characteristic-0 `K`). -/
def rfFindGoodBasePtAux (F : Poly (Poly α)) (df : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
      let fa := rfEvalBase K F (K.ofNat k)
      if polyDeg K fa == df && isSqfreeGen K fa then k
      else rfFindGoodBasePtAux F df fuel (k + 1)

/-- Generic factorization over `K(X)` (for characteristic-0 `K`) given a factorizer `factorK` for `K[Y]`:
clears `X`-denominators, finds a separable point `a₀ = K.ofNat k`, splits `F(a₀, Z)` over `K`,
runs `geomFactor` over the splitting field `L`, groups `Gal(L/K)`-orbits, and substitutes `W = D * Z` back. -/
def factorPolyRatFunc (factorK : Poly α → List (Poly α))
    (f : Poly (RatFuncPoly α)) : List (Poly (RatFuncPoly α)) :=
  let F := ratFuncField K
  let sf := polySqfreePart F f
  let df := polyDeg F sf
  if df == 0 then []
  else if df == 1 then [sf]
  else
    let Fbiv := rfClearDenom K sf
    let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
    let a₀Nat := rfFindGoodBasePtAux K Fbiv df (2 * df * (maxDegX + 1) + 4) 0
    let a₀ := K.ofNat a₀Nat
    let fa := rfEvalBase K Fbiv a₀
    let sd := splittingFieldGen K factorK fa
    let L := extField K sd.minpoly
    let D : Poly α := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly α) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K
        else polyMul K c (polyPow K D (df - 1 - j))
    let D_a₀ := polyEval K D a₀
    let rootsW : List (Poly α) := sd.roots.map fun r => L.mul (polyC K D_a₀) r
    let FmonL : Poly (Poly (Poly α)) := FmonK.map fun cX => cX.map (polyC K)
    let geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
    let orbitFactors := groupGalOrbitsAux K sd.minpoly sd.galElems (geomFactors.length + 1) geomFactors
    let D_rf : RatFuncPoly α := rfOfPoly K D
    orbitFactors.map fun gK =>
      let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
        F.mul (rfOfPoly K cX) (F.pow D_rf j)
      polyMonic F raw

end RatFuncOverK

/-! ## Section 2: Triangular Base Towers `BaseTower` over any `CompField α₀` -/

/-- Shape of an `n`-step triangular tower: each step is either `free` (transcendental `K(X)`)
or `alg` (algebraic `K[X]/(g)`). -/
inductive TowerShape : Nat → Type
  | base : TowerShape 0
  | free {n : Nat} (s : TowerShape n) : TowerShape (n + 1)
  | alg {n : Nat} (s : TowerShape n) : TowerShape (n + 1)

/-- The computable carrier type of the function field `K(B)` for a tower of shape `s`
over base carrier `α₀`. -/
def TowerShape.Elem (α₀ : Type) : {n : Nat} → TowerShape n → Type
  | _, .base => α₀
  | _, .free s => RatFuncPoly (s.Elem α₀)
  | _, .alg s => Poly (s.Elem α₀)

/-- Number of free (transcendental) variables in a `TowerShape n` (its Krull dimension). -/
def TowerShape.dim : {n : Nat} → TowerShape n → Nat
  | _, .base => 0
  | _, .free s => s.dim + 1
  | _, .alg s => s.dim

/-- A triangular base tower of height `n` and shape `s` over base carrier `α₀`:
each `.alg` step stores the monic irreducible minimal polynomial `g` over the lower tower. -/
inductive BaseTower (α₀ : Type) : {n : Nat} → TowerShape n → Type
  | base : BaseTower α₀ .base
  | free {n : Nat} {s : TowerShape n} (B : BaseTower α₀ s) : BaseTower α₀ (.free s)
  | alg {n : Nat} {s : TowerShape n} (B : BaseTower α₀ s) (g : Poly (s.Elem α₀))
      (frobPow : Nat := 0) :
      BaseTower α₀ (.alg s)

/-- Computable `CompField` for the function field `K(B)` of a `BaseTower α₀ s`. -/
def BaseTower.field {α₀ : Type} (K₀ : CompField α₀) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → CompField (s.Elem α₀)
  | _, _, .base => K₀
  | _, _, .free B => ratFuncField (B.field K₀)
  | _, _, .alg B g _ => extField (B.field K₀) g

/-- Computable squarefree-part factorizer for `K(B)[Y]` (characteristic 0) by structural
recursion on `B`. -/
def BaseTower.factor {α₀ : Type} (K₀ : CompField α₀) (factorK₀ : Poly α₀ → List (Poly α₀)) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → Poly (s.Elem α₀) → List (Poly (s.Elem α₀))
  | _, _, .base => factorK₀
  | _, _, .free B => factorPolyRatFunc (B.field K₀) (B.factor K₀ factorK₀)
  | _, _, .alg B g _ => fun f =>
      let E := extField (B.field K₀) g
      let sf := polySqfreePart E f
      if polyDeg E sf == 0 then []
      else factorPolyExtGen (B.field K₀) (B.factor K₀ factorK₀) g sf

/-- Computable splitting field & Galois group over `K(B)` (characteristic 0). -/
def BaseTower.split {α₀ : Type} (K₀ : CompField α₀) (factorK₀ : Poly α₀ → List (Poly α₀))
    {n : Nat} {s : TowerShape n} (B : BaseTower α₀ s) (f : Poly (s.Elem α₀)) :
    SplitDataGen (s.Elem α₀) :=
  splittingFieldGen (B.field K₀) (B.factor K₀ factorK₀) f

/-- Lift an element of `K(B)` into `K(B.free)` or `K(B.alg g)`. -/
def BaseTower.liftFree {α₀ : Type} (K₀ : CompField α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) (a : s.Elem α₀) : (TowerShape.free s).Elem α₀ :=
  rfC (B.field K₀) a

def BaseTower.liftAlg {α₀ : Type} (K₀ : CompField α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) (a : s.Elem α₀) : (TowerShape.alg s).Elem α₀ :=
  polyC (B.field K₀) a

/-- De Bruijn coordinate `x_i ∈ K(B)` (`i < n`). -/
def BaseTower.var {α₀ : Type} (K₀ : CompField α₀) :
    {n : Nat} → {s : TowerShape n} → BaseTower α₀ s → Nat → s.Elem α₀
  | _, _, .base, _ => K₀.zero
  | _, _, .free B, 0 => rfX (B.field K₀)
  | _, _, .free B, i + 1 => B.liftFree K₀ (B.var K₀ i)
  | _, _, .alg B g _, 0 => polyMod (B.field K₀) (polyX (B.field K₀)) g
  | _, _, .alg B _ _, i + 1 => B.liftAlg K₀ (B.var K₀ i)

/-- Evaluate a `RingTerm` (with free variables `< n`) in `K(B)`. -/
def BaseTower.evalTerm {α₀ : Type} (K₀ : CompField α₀) {n : Nat} {s : TowerShape n}
    (B : BaseTower α₀ s) : RingTerm → s.Elem α₀
  | .var i => B.var K₀ i
  | .zero => (B.field K₀).zero
  | .one => (B.field K₀).one
  | .add t₁ t₂ => (B.field K₀).add (B.evalTerm K₀ t₁) (B.evalTerm K₀ t₂)
  | .mul t₁ t₂ => (B.field K₀).mul (B.evalTerm K₀ t₁) (B.evalTerm K₀ t₂)
  | .neg t => (B.field K₀).neg (B.evalTerm K₀ t)

/-- Convenience specializations over `ℚ`. -/
abbrev BaseTowerQ {n : Nat} (s : TowerShape n) := BaseTower RatQ s

def BaseTowerQ.field {n : Nat} {s : TowerShape n} (B : BaseTowerQ s) : CompField (s.Elem RatQ) :=
  BaseTower.field ratField B

def BaseTowerQ.factor {n : Nat} {s : TowerShape n} (B : BaseTowerQ s) :
    Poly (s.Elem RatQ) → List (Poly (s.Elem RatQ)) :=
  BaseTower.factor ratField factorPolyQ B

def BaseTowerQ.split {n : Nat} {s : TowerShape n} (B : BaseTowerQ s) (f : Poly (s.Elem RatQ)) :
    SplitDataGen (s.Elem RatQ) :=
  BaseTower.split ratField factorPolyQ B f

end FODecide.FinFields
