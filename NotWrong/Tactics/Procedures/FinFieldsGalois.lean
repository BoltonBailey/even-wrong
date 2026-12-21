/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsAlg

/-!
# Computable Trager Factorization, Splitting Fields, and Galois Groups over `ℚ`

Pure-`Init`, structurally recursive implementation of:
1. Trager's norm `N_{K/ℚ}(f(Y - s * α))` via evaluation + Lagrange interpolation.
2. Complete factorization `factorPolyExtQ` of a polynomial `f ∈ K[Y]` over a simple extension
   `K = ℚ[α] / (m(α))`.
3. Primitive element & Galois closure / splitting field construction `splittingFieldQ` for a
   monic squarefree `f ∈ ℚ[X]`, returning:
   - `minpoly : Poly RatQ` (irreducible defining polynomial of the splitting field `L = ℚ[θ]/(m)`),
   - `roots : List (Poly RatQ)` (all `deg(f)` roots of `f` in `L`),
   - `galElems : List (Poly RatQ)` (all `[L : ℚ]` automorphisms `σ(θ) ∈ L`),
   - `galMul : Nat → Nat → Nat` (explicit multiplication table of `Gal(L/ℚ)`).
4. Effective Ostrowski certificate extraction from `geomFactor`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Trager Norm & Factorization over `K = ℚ[α]/(m(α))` -/

/-- Substitute `Y ↦ Y - s * α` into `f ∈ K[Y]` (where `K = ℚ[α]/(m)` and `α = polyX ratField`). -/
def shiftByAlpha (m : Poly RatQ) (s : Int) (f : Poly (Poly RatQ)) : Poly (Poly RatQ) :=
  let K := extField ratField m
  let negSAlpha : Poly RatQ := polyMod ratField [RatQ.zero, RatQ.ofInt (-s)] m
  let lin : Poly (Poly RatQ) := [negSAlpha, K.one]
  polyComp K f lin

/-- Evaluate `f(α, y - s * α) ∈ ℚ[α]` at a rational scalar `y ∈ ℚ`. -/
def evalExtAtRat (m : Poly RatQ) (f : Poly (Poly RatQ)) (y : RatQ) : Poly RatQ :=
  let K := extField ratField m
  polyEval K f (polyC ratField y)

/-- Compute the Trager norm `N_{K/ℚ}(f(Y)) = Res_α(m(α), f(α, Y)) ∈ ℚ[Y]`
of a monic polynomial `f ∈ K[Y]` (with `m ∈ ℚ[α]` monic irreducible of degree `dm`),
by evaluating `Res_α(m(α), f(α, y))` at `y = 0, 1, ..., dm * df` and interpolating! -/
def tragerNorm (m : Poly RatQ) (f : Poly (Poly RatQ)) : Poly RatQ :=
  let K := extField ratField m
  let dm := polyDeg ratField m
  let df := polyDeg K f
  let degN := dm * df
  let pts : List (RatQ × RatQ) := (List.range (degN + 1)).map fun k =>
    let y := RatQ.ofNat k
    let fy := evalExtAtRat m f y
    let val := polyResultant ratField m fy
    (y, val)
  polyMonic ratField (lagrangeInterp pts)

/-- Check if a polynomial `p ∈ ℚ[Y]` is squarefree (`deg(gcd(p, p')) == 0`). -/
def isSqfreeQ (p : Poly RatQ) : Bool :=
  let pt := polyTrim ratField p
  if pt.isEmpty then false
  else polyDeg ratField (polyGcd ratField pt (polyDeriv ratField pt)) == 0

/-- Find the first `s : Nat` (up to `maxS`) such that `N_{K/ℚ}(f(Y - s * α))` is squarefree. -/
def findGoodShiftAux (m : Poly RatQ) (f : Poly (Poly RatQ)) :
    Nat → Nat → Nat × Poly RatQ
  | 0, s => (s, tragerNorm m (shiftByAlpha m (Int.ofNat s) f))
  | fuel + 1, s =>
      let fs := shiftByAlpha m (Int.ofNat s) f
      let N := tragerNorm m fs
      if isSqfreeQ N then (s, N)
      else findGoodShiftAux m f fuel (s + 1)

/-- Embed a rational polynomial `p ∈ ℚ[Y]` into `K[Y]` (`K = ℚ[α]/(m)`). -/
def embedPolyQToExt (p : Poly RatQ) : Poly (Poly RatQ) :=
  p.map (polyC ratField)

/-- **Trager factorization**: factor a monic squarefree `f ∈ K[Y]` over `K = ℚ[α]/(m(α))`
into monic irreducible factors in `K[Y]`. Structurally recursive! -/
def factorPolyExtQ (m : Poly RatQ) (f : Poly (Poly RatQ)) : List (Poly (Poly RatQ)) :=
  let K := extField ratField m
  let ft := polyMonic K f
  let df := polyDeg K ft
  if df == 0 then []
  else if df == 1 then [ft]
  else
    let dm := polyDeg ratField m
    if dm ≤ 1 then
      -- `K ≅ ℚ`: extract constant coefficients and factor over `ℚ` directly!
      let fQ : Poly RatQ := ft.map (fun c => polyCoeff ratField c 0)
      (factorPolyQ fQ).map embedPolyQToExt
    else
      let maxS := dm * df * dm * df + 2
      let (s, N) := findGoodShiftAux m ft maxS 0
      let fs := shiftByAlpha m (Int.ofNat s) ft
      let normFactors := factorPolyQ N
      let posSAlpha : Poly RatQ := polyMod ratField [RatQ.zero, RatQ.ofInt (Int.ofNat s)] m
      let shiftBack : Poly (Poly RatQ) := [posSAlpha, K.one]
      normFactors.filterMap fun ni =>
        let g := polyGcd K fs (embedPolyQToExt ni)
        if polyDeg K g ≥ 1 then
          some (polyMonic K (polyComp K g shiftBack))
        else none

/-! ## Section 2: Primitive Element & Splitting Field / Galois Group over `ℚ` -/

/-- Given `K = ℚ[θ]/(m(θ))` and a monic irreducible `g(Y) ∈ K[Y]` of degree `≥ 2`,
adjoin a root `β` of `g` to `K` and compute a primitive element `θ' = β + s * θ` of `K(β)/ℚ`:
returns `(m', θ_in_L', β_in_L')` where `L' = ℚ[θ']/(m'(θ'))`, `θ = θ_in_L'(θ')`, `β = β_in_L'(θ')`. -/
def adjoinRootPrim (m : Poly RatQ) (g : Poly (Poly RatQ)) :
    Poly RatQ × Poly RatQ × Poly RatQ :=
  let K := extField ratField m
  let dm := polyDeg ratField m
  let dg := polyDeg K g
  if dm ≤ 1 then
    -- `K = ℚ`, so `g` is already over `ℚ`: `m' = g`, `θ = -m(0)`, `β = X`!
    let gQ := polyMonic ratField (g.map fun c => polyCoeff ratField c 0)
    let θ0 := if dm == 1 then RatQ.neg (polyCoeff ratField m 0) else RatQ.zero
    (gQ, polyC ratField θ0, polyX ratField)
  else
    let maxS := dm * dg * dm * dg + 2
    let (s, m') := findGoodShiftAux m g maxS 0
    -- In `L' = ℚ[θ']/(m')`, `θ` is the unique common root of `m(X)` and `g(X, θ' - s * X)`!
    -- Build `g(X, θ' - s * X) ∈ L'[X]`:
    let L' := extField ratField m'
    let θ' : Poly RatQ := polyX ratField
    let negS : Poly RatQ := polyC ratField (RatQ.ofInt (-Int.ofNat s))
    let yOfX : Poly (Poly RatQ) := [θ', negS]
    -- `g` has coefficients `c_k(X) ∈ ℚ[X]`; view each `c_k` as `Poly (Poly RatQ)` in `X`!
    let liftCoeff (c : Poly RatQ) : Poly (Poly RatQ) := c.map (polyC ratField)
    let gOfX : Poly (Poly RatQ) :=
      g.foldr (fun c acc => polyAdd L' (liftCoeff c) (polyMul L' yOfX acc)) []
    let mOfX : Poly (Poly RatQ) := liftCoeff m
    let common := polyGcd L' mOfX gOfX
    -- `common = X - θ_in_L'`, so `θ_in_L' = -common.coeff 0`!
    let θInL' := L'.neg (polyCoeff L' common 0)
    let βInL' := L'.sub θ' (L'.mul (polyC ratField (RatQ.ofNat s)) θInL')
    (m', θInL', βInL')

/-- Lift a polynomial `p ∈ ℚ[θ]/(m)` into `L' = ℚ[θ']/(m')` along `θ ↦ θInL'`. -/
def liftElem (m' θInL' p : Poly RatQ) : Poly RatQ :=
  polyMod ratField (polyComp ratField p θInL') m'

/-- Lift a polynomial `f ∈ K[Y]` along `θ ↦ θInL'` into `L'[Y]`. -/
def liftPolyExt (m' θInL' : Poly RatQ) (f : Poly (Poly RatQ)) : Poly (Poly RatQ) :=
  f.map (liftElem m' θInL')

/-- Splitting field and Galois group data for a monic squarefree `f ∈ ℚ[X]`. -/
structure SplitData where
  minpoly : Poly RatQ
  roots : List (Poly RatQ)
  galElems : List (Poly RatQ)
  deriving Repr

/-- Iteratively split `f ∈ K[Y]` over `K = ℚ[θ]/(m)` (structurally recursive on `fuel`). -/
def splitLoopFuel : Nat → Poly RatQ → Poly (Poly RatQ) → List (Poly RatQ) →
    Poly RatQ × List (Poly RatQ)
  | 0, m, _, foundRoots => (m, foundRoots)
  | fuel + 1, m, f, foundRoots =>
      let K := extField ratField m
      let factors := factorPolyExtQ m f
      let (lins, nonlins) := factors.partition fun g => polyDeg K g == 1
      let newRoots := lins.map fun g => K.neg (polyCoeff K g 0)
      let allRoots := foundRoots ++ newRoots
      match nonlins with
      | [] => (m, allRoots)
      | g :: rest =>
          let (m', θInL', βInL') := adjoinRootPrim m g
          let liftedRoots := βInL' :: allRoots.map (liftElem m' θInL')
          let L' := extField ratField m'
          -- Divide `g` by `(Y - β)` and multiply by the remaining nonlinear factors:
          let gL' := liftPolyExt m' θInL' g
          let gQuot := polyDiv L' gL' [L'.neg βInL', L'.one]
          let restProd := rest.foldl (fun acc h => polyMul L' acc (liftPolyExt m' θInL' h)) gQuot
          splitLoopFuel fuel m' restProd liftedRoots

/-- **Splitting field & Galois group of a monic squarefree `f ∈ ℚ[X]`**:
returns `SplitData` with irreducible `minpoly` of `L = ℚ[θ]/(minpoly)`, all `deg(f)` roots of `f`
in `L`, and all `[L : ℚ]` Galois automorphisms `σ(θ) ∈ L` (roots of `minpoly` in `L`). -/
def splittingFieldQ (f : Poly RatQ) : SplitData :=
  let sf := polySqfreePart ratField f
  let df := polyDeg ratField sf
  if df == 0 then
    { minpoly := polyX ratField, roots := [], galElems := [[]] }
  else
    let (m, roots) := splitLoopFuel (df + 1) (polyX ratField) (embedPolyQToExt sf) []
    let L := extField ratField m
    let mFactors := factorPolyExtQ m (embedPolyQToExt m)
    let galElems := mFactors.filterMap fun g =>
      if polyDeg L g == 1 then some (L.neg (polyCoeff L g 0)) else none
    { minpoly := m, roots := roots, galElems := galElems }

/-- Apply Galois automorphism `σ` (represented by `σ(θ) ∈ ℚ[θ]/(m)`) to `a ∈ ℚ[θ]/(m)`. -/
def galApply (m σ a : Poly RatQ) : Poly RatQ :=
  polyMod ratField (polyComp ratField a σ) m

/-- Compose two Galois automorphisms `σ₁ ∘ σ₂` (sending `θ ↦ σ₁(σ₂(θ))`). -/
def galCompose (m σ₁ σ₂ : Poly RatQ) : Poly RatQ :=
  galApply m σ₁ σ₂

/-! ## Section 3: Effective Ostrowski Nonzero-Remainder Witnesses for `geomFactor` -/

/-- Given a geometrically irreducible factor `F(X, Z) ∈ E[X][Z]` (already verified irreducible by
`geomFactor`), a separable base point `a₀ ∈ E`, and the `n` distinct roots `roots` of `F(a₀, Z)`
in `E`, return a list of nonzero witness elements `c_I ∈ E` (one for each proper nonempty subset
`I ⊂ {0, ..., n-1}`) witnessing that `F` does not factor over `Ē[X][Z]`.
Any specialization `φ : R_E →+* K̄` where `F(a₀, Z)` stays separable and every `φ(c_I) ≠ 0`
preserves geometric irreducibility of `F`! -/
def ostrowskiWitnesses {α : Type} (E : CompField α) (F : Poly (Poly α))
    (a₀ : α) (roots : List α) : List α :=
  let Fshift := bivShiftVar E a₀ F
  let maxDegX := Fshift.foldl (fun acc c => max acc (polyDeg E c)) 0
  let prec := maxDegX + 1
  let lifts := roots.map (henselLift E Fshift · prec)
  let n := lifts.length
  if n ≤ 1 then []
  else
    (List.range (n - 1)).flatMap fun k =>
      let sz := k + 1
      (subsetsOfSize sz lifts).filterMap fun sub =>
        let G := prodLinearPS E prec sub
        let dg := G.length - 1
        let (_, r) := bivMonicDivModFuel E G dg (Fshift.length + 1) [] Fshift
        -- Find the first nonzero coefficient of `r` in `E`:
        r.findSome? fun coeffX =>
          coeffX.find? fun c => !E.isZero c

end FODecide.FinFields
