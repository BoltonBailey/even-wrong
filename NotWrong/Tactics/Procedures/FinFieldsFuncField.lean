/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsGalois

/-!
# Computable Function-Field Factorization and Splitting Fields (Pure `Init`)

Extends `FinFieldsAlg.lean` and `FinFieldsGalois.lean` from `ℚ` to rational function fields
`ℚ(x₁, …, x_n)` by structural recursion on `n : Nat`:
1. De Bruijn indexed multivariate variable helpers (`mpVarDB`, `ringTermToMPolyDB`,
   `mpConstHeight`, `mpDerivTop`, `mpPseudoGcdTop`, `mpEvalTopAtRat`).
2. Computable field `fracMPolyField n : CompField (FracMPoly n)` representing `ℚ(x₁, …, x_n)`.
3. Generic Trager norm & factorization (`tragerNormGen`, `factorPolyExtGen`, `adjoinRootPrimGen`)
   over any simple extension `K[α]/(m(α))` given a factorizer for `K[Y]`.
4. Recursive factorization `factorPolyFrac n` and splitting field / Galois group construction
   `splittingFieldFrac n` over `ℚ(x₁, …, x_n)`, using `geomFactor` (Hensel lifting + subset
   recombination) at each inductive step `n → n + 1`.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: De Bruijn `MPolyQ` Helpers -/

/-- De Bruijn indexed variable `x_idx` in `MPolyQ n`:
`0` is the outermost variable (eliminated first in `elimEx`), `i + 1` is lifted from `MPolyQ n`. -/
def mpVarDB : (n : Nat) → Nat → MPolyQ n
  | 0, _ => RatQ.zero
  | n + 1, 0 => [mpZero n, mpOne n]
  | n + 1, i + 1 => mpLift (mpVarDB n i)

/-- Convert a de Bruijn indexed `RingTerm` (with free variables `< n`) into `MPolyQ n`. -/
def ringTermToMPolyDB (n : Nat) : RingTerm → MPolyQ n
  | .var i => mpVarDB n i
  | .zero => mpZero n
  | .one => mpOne n
  | .add t₁ t₂ => mpAdd n (ringTermToMPolyDB n t₁) (ringTermToMPolyDB n t₂)
  | .mul t₁ t₂ => mpMul n (ringTermToMPolyDB n t₁) (ringTermToMPolyDB n t₂)
  | .neg t => mpNeg n (ringTermToMPolyDB n t)

/-- Check if `p : MPolyQ (n + 1)` is constant in the outermost variable `x_0`. -/
def mpIsConstTop {n : Nat} (p : MPolyQ (n + 1)) : Bool :=
  (mpTrim (n + 1) p).length ≤ 1

/-- Extract the constant term (in `MPolyQ n`) of `p : MPolyQ (n + 1)`. -/
def mpConstCoeff {n : Nat} (p : MPolyQ (n + 1)) : MPolyQ n :=
  match mpTrim (n + 1) p with
  | [] => mpZero n
  | c :: _ => c

/-- Maximum numerator/denominator size appearing in `p : MPolyQ n` (for prime bounds). -/
def mpMaxHeight : (n : Nat) → MPolyQ n → Nat
  | 0, q => max q.num.natAbs q.den
  | n + 1, p => p.foldl (fun acc c => max acc (mpMaxHeight n c)) 1

/-- Formal derivative of `p : MPolyQ (n + 1)` with respect to the outermost variable `x_0`. -/
def mpDerivTop {n : Nat} (p : MPolyQ (n + 1)) : MPolyQ (n + 1) :=
  let rec go (idx : Nat) : List (MPolyQ n) → List (MPolyQ n)
    | [] => []
    | c :: rest => mpMul n (mpOfInt n (Int.ofNat idx)) c :: go (idx + 1) rest
  match p with
  | [] => []
  | _ :: rest => mpTrim (n + 1) (go 1 rest)

/-- Evaluate the outermost variable `x_0` of `p : MPolyQ (n + 1)` at a rational scalar `r : RatQ`. -/
def mpEvalTopAtRat {n : Nat} (p : MPolyQ (n + 1)) (r : RatQ) : MPolyQ n :=
  let rc := mpOfRat n r
  p.foldr (fun c acc => mpAdd n c (mpMul n rc acc)) (mpZero n)

/-- Evaluate `x_0 := -c₀ / c₁` in `p : MPolyQ (n + 1)`, clearing denominators by multiplying
by `c₁ ^ (deg p)`. Returns `c₁ ^ (deg p) * p(-c₀ / c₁) ∈ MPolyQ n`. -/
def mpSubstLinClear {n : Nat} (p : MPolyQ (n + 1)) (c₀ c₁ : MPolyQ n) : MPolyQ n :=
  let pt := mpTrim (n + 1) p
  let negC₀ := mpNeg n c₀
  let rec go : List (MPolyQ n) → MPolyQ n × MPolyQ n
    | [] => (mpZero n, mpOne n)
    | [a] => (a, mpOne n)
    | a :: rest =>
        let (val, powC1) := go rest
        let powC1' := mpMul n c₁ powC1
        (mpAdd n (mpMul n a powC1') (mpMul n negC₀ val), powC1')
  (go pt).1

/-- Pseudo-GCD in the outermost variable `x_0` (structurally recursive on `b.length + 1`). -/
def mpPseudoGcdTopFuel {n : Nat} : Nat → MPolyQ (n + 1) → MPolyQ (n + 1) → MPolyQ (n + 1)
  | 0, a, _ => mpTrim (n + 1) a
  | fuel + 1, a, b =>
      let bt := mpTrim (n + 1) b
      if bt.isEmpty then mpTrim (n + 1) a
      else mpPseudoGcdTopFuel fuel bt (mpPseudoRem a bt)

def mpPseudoGcdTop {n : Nat} (a b : MPolyQ (n + 1)) : MPolyQ (n + 1) :=
  let bt := mpTrim (n + 1) b
  mpPseudoGcdTopFuel (bt.length + 1) (mpTrim (n + 1) a) bt

/-! ## Section 2: Rational Function Field `FracMPoly n` = `ℚ(x₁, …, x_n)` -/

/-- Element of the rational function field `ℚ(x₁, …, x_n)` as a pair `(num, den)` with `den ≠ 0`. -/
structure FracMPoly (n : Nat) where
  num : MPolyQ n
  den : MPolyQ n

def fracZero (n : Nat) : FracMPoly n := ⟨mpZero n, mpOne n⟩
def fracOne (n : Nat) : FracMPoly n := ⟨mpOne n, mpOne n⟩
def fracOfMPoly {n : Nat} (p : MPolyQ n) : FracMPoly n := ⟨mpTrim n p, mpOne n⟩
def fracOfRat (n : Nat) (q : RatQ) : FracMPoly n := ⟨mpOfRat n q, mpOne n⟩

/-- Computable field dictionary for `FracMPoly n = ℚ(x₁, …, x_n)`. -/
def fracMPolyField (n : Nat) : CompField (FracMPoly n) where
  zero := fracZero n
  one := fracOne n
  add a b :=
    if mpIsZero n a.num then b
    else if mpIsZero n b.num then a
    else ⟨mpAdd n (mpMul n a.num b.den) (mpMul n b.num a.den), mpMul n a.den b.den⟩
  sub a b :=
    if mpIsZero n b.num then a
    else ⟨mpSub n (mpMul n a.num b.den) (mpMul n b.num a.den), mpMul n a.den b.den⟩
  neg a := ⟨mpNeg n a.num, a.den⟩
  mul a b :=
    if mpIsZero n a.num || mpIsZero n b.num then fracZero n
    else ⟨mpMul n a.num b.num, mpMul n a.den b.den⟩
  inv a :=
    if mpIsZero n a.num then fracZero n
    else ⟨a.den, a.num⟩
  isZero a := mpIsZero n a.num
  eq a b := mpIsZero n (mpSub n (mpMul n a.num b.den) (mpMul n b.num a.den))

/-! ## Section 3: Generic Trager Factorization & Primitive Element over Any `CompField K` -/

section GenericTrager

variable {α : Type} (K : CompField α)

/-- Lagrange interpolation over any computable field `K` (of characteristic 0). -/
def lagrangeInterpGen (pts : List (α × α)) : Poly α :=
  let n := pts.length
  (List.range n).foldl (fun acc i =>
    match pts.drop i with
    | (xi, yi) :: _ =>
        let basis := (List.range n).foldl (fun prod j =>
          if j == i then prod
          else match pts.drop j with
            | (xj, _) :: _ =>
                let denom := K.inv (K.sub xi xj)
                polyMul K prod [K.mul (K.neg xj) denom, denom]
            | [] => prod) (polyOne K)
        polyAdd K acc (polyScale K yi basis)
    | [] => acc) []

/-- Substitute `Y ↦ Y - s * α` into `f ∈ (K[α]/(m))[Y]`. -/
def shiftByAlphaGen (m : Poly α) (s : Nat) (f : Poly (Poly α)) : Poly (Poly α) :=
  let E := extField K m
  let negSAlpha : Poly α := polyMod K [K.zero, K.neg (K.ofNat s)] m
  polyComp E f [negSAlpha, E.one]

/-- Compute Trager norm `N_{E/K}(f(Y)) = Res_α(m(α), f(α, Y)) ∈ K[Y]` via evaluation at
`0, 1, …, deg(m) * deg(f)` and Lagrange interpolation. -/
def tragerNormGen (m : Poly α) (f : Poly (Poly α)) : Poly α :=
  let E := extField K m
  let dm := polyDeg K m
  let df := polyDeg E f
  let degN := dm * df
  let pts : List (α × α) := (List.range (degN + 1)).map fun k =>
    let y := K.ofNat k
    let fy := polyEval E f (polyC K y)
    (y, polyResultant K m fy)
  polyMonic K (lagrangeInterpGen K pts)

def isSqfreeGen (p : Poly α) : Bool :=
  let pt := polyTrim K p
  if pt.isEmpty then false
  else polyDeg K (polyGcd K pt (polyDeriv K pt)) == 0

def findGoodShiftGenAux (m : Poly α) (f : Poly (Poly α)) :
    Nat → Nat → Nat × Poly α
  | 0, s => (s, tragerNormGen K m (shiftByAlphaGen K m s f))
  | fuel + 1, s =>
      let fs := shiftByAlphaGen K m s f
      let N := tragerNormGen K m fs
      if isSqfreeGen K N then (s, N)
      else findGoodShiftGenAux m f fuel (s + 1)

/-- Generic Trager factorization over `E = K[α]/(m)` given a factorizer `factorK` for `K[Y]`. -/
def factorPolyExtGen (factorK : Poly α → List (Poly α))
    (m : Poly α) (f : Poly (Poly α)) : List (Poly (Poly α)) :=
  let E := extField K m
  let ft := polyMonic E f
  let df := polyDeg E ft
  if df == 0 then []
  else if df == 1 then [ft]
  else
    let dm := polyDeg K m
    if dm ≤ 1 then
      let fK : Poly α := ft.map (fun c => polyCoeff K c 0)
      (factorK fK).map (fun p => p.map (polyC K))
    else
      let maxS := dm * df * dm * df + 2
      let (s, N) := findGoodShiftGenAux K m ft maxS 0
      let fs := shiftByAlphaGen K m s ft
      let normFactors := factorK N
      let posSAlpha : Poly α := polyMod K [K.zero, K.ofNat s] m
      let shiftBack : Poly (Poly α) := [posSAlpha, E.one]
      normFactors.filterMap fun ni =>
        let g := polyGcd E fs (ni.map (polyC K))
        if polyDeg E g ≥ 1 then
          some (polyMonic E (polyComp E g shiftBack))
        else none

/-- Generic primitive element adjunction: adjoin a root of irreducible `g ∈ (K[θ]/(m))[Y]`
to `K[θ]/(m)`, returning `(m', θ_in_L', β_in_L')`. -/
def adjoinRootPrimGen (m : Poly α) (g : Poly (Poly α)) :
    Poly α × Poly α × Poly α :=
  let E := extField K m
  let dm := polyDeg K m
  let dg := polyDeg E g
  if dm ≤ 1 then
    let gK := polyMonic K (g.map fun c => polyCoeff K c 0)
    let θ0 := if dm == 1 then K.neg (polyCoeff K m 0) else K.zero
    (gK, polyC K θ0, polyX K)
  else
    let maxS := dm * dg * dm * dg + 2
    let (s, m') := findGoodShiftGenAux K m g maxS 0
    let L' := extField K m'
    let θ' : Poly α := polyX K
    let negS : Poly α := polyC K (K.neg (K.ofNat s))
    let yOfX : Poly (Poly α) := [θ', negS]
    let liftCoeff (c : Poly α) : Poly (Poly α) := c.map (polyC K)
    let gOfX : Poly (Poly α) :=
      g.foldr (fun c acc => polyAdd L' (liftCoeff c) (polyMul L' yOfX acc)) []
    let mOfX : Poly (Poly α) := liftCoeff m
    let common := polyGcd L' mOfX gOfX
    let θInL' := L'.neg (polyCoeff L' common 0)
    let βInL' := L'.sub θ' (L'.mul (polyC K (K.ofNat s)) θInL')
    (m', θInL', βInL')

/-- Generic splitting field data over a computable field `K`. -/
structure SplitDataGen (α : Type) where
  minpoly : Poly α
  roots : List (Poly α)
  galElems : List (Poly α)

def splitLoopGenFuel (factorK : Poly α → List (Poly α)) :
    Nat → Poly α → Poly (Poly α) → List (Poly α) → Poly α × List (Poly α)
  | 0, m, _, foundRoots => (m, foundRoots)
  | fuel + 1, m, f, foundRoots =>
      let E := extField K m
      let factors := factorPolyExtGen K factorK m f
      let (lins, nonlins) := factors.partition fun g => polyDeg E g == 1
      let newRoots := lins.map fun g => E.neg (polyCoeff E g 0)
      let allRoots := foundRoots ++ newRoots
      match nonlins with
      | [] => (m, allRoots)
      | g :: rest =>
          let (m', θInL', βInL') := adjoinRootPrimGen K m g
          let liftE (p : Poly α) : Poly α := polyMod K (polyComp K p θInL') m'
          let liftP (h : Poly (Poly α)) : Poly (Poly α) := h.map liftE
          let liftedRoots := βInL' :: allRoots.map liftE
          let L' := extField K m'
          let gL' := liftP g
          let gQuot := polyDiv L' gL' [L'.neg βInL', L'.one]
          let restProd := rest.foldl (fun acc h => polyMul L' acc (liftP h)) gQuot
          splitLoopGenFuel factorK fuel m' restProd liftedRoots

/-- Generic splitting field & Galois group of a squarefree `f ∈ K[Y]` given `factorK`. -/
def splittingFieldGen (factorK : Poly α → List (Poly α)) (f : Poly α) : SplitDataGen α :=
  let sf := polySqfreePart K f
  let df := polyDeg K sf
  if df == 0 then
    { minpoly := polyX K, roots := [], galElems := [[]] }
  else
    let (m, roots) := splitLoopGenFuel K factorK (df + 1) (polyX K) (sf.map (polyC K)) []
    let L := extField K m
    let mFactors := factorPolyExtGen K factorK m (m.map (polyC K))
    let galElems := mFactors.filterMap fun g =>
      if polyDeg L g == 1 then some (L.neg (polyCoeff L g 0)) else none
    { minpoly := m, roots := roots, galElems := galElems }

end GenericTrager

/-! ## Section 4: Recursive Factorization & Splitting Fields over `ℚ(x₁, …, x_n)` -/

/-- Convert `p : MPolyQ (n + 1)` to a univariate polynomial in `x_0` over `FracMPoly n`. -/
def mpolyToPolyFrac {n : Nat} (p : MPolyQ (n + 1)) : Poly (FracMPoly n) :=
  p.map fracOfMPoly

/-- Convert `p : Poly (FracMPoly n)` back to `MPolyQ (n + 1)` by clearing all denominators! -/
def polyFracToMPoly {n : Nat} (p : Poly (FracMPoly n)) : MPolyQ (n + 1) :=
  let commonDen : MPolyQ n := p.foldl (fun acc f => mpMul n acc f.den) (mpOne n)
  let F := fracMPolyField n
  -- Multiply each `f_i = num_i / den_i` by `commonDen`: compute `num_i * ∏_{j ≠ i} den_j`:
  let rec buildCoeffs (prefixProd : MPolyQ n) : List (FracMPoly n) → List (MPolyQ n)
    | [] => []
    | f :: rest =>
        let suffixProd := rest.foldl (fun acc g => mpMul n acc g.den) (mpOne n)
        mpMul n f.num (mpMul n prefixProd suffixProd) ::
          buildCoeffs (mpMul n prefixProd f.den) rest
  let _ := (commonDen, F)
  mpTrim (n + 1) (buildCoeffs (mpOne n) p)

/-- Convert `p : Poly (FracMPoly n)` (a polynomial in `x_0` over `ℚ(x₁, …, x_n)`) into
`FracMPoly (n + 1)` = `ℚ(x_0, x_1, …, x_n)` by dividing `polyFracToMPoly p` by the lifted
common denominator `∏_j p_j.den`. -/
def polyFracToFrac {n : Nat} (p : Poly (FracMPoly n)) : FracMPoly (n + 1) :=
  let commonDen : MPolyQ n := p.foldl (fun acc f => mpMul n acc f.den) (mpOne n)
  ⟨polyFracToMPoly p, mpLift commonDen⟩

/-- Clear `x_0`-denominators of a polynomial `F ∈ (FracMPoly (n + 1))[Z]` to get a bivariate
polynomial in `(FracMPoly n)[x_0][Z]`, multiplying by the product of all denominators. -/
def clearDenomToBiv {n : Nat} (F : Poly (FracMPoly (n + 1))) : Poly (Poly (FracMPoly n)) :=
  let rec buildBiv (pref : MPolyQ (n + 1)) : List (FracMPoly (n + 1)) →
      List (Poly (FracMPoly n))
    | [] => []
    | c :: rest =>
        let suff := rest.foldl (fun acc g => mpMul (n + 1) acc g.den) (mpOne (n + 1))
        let numPoly := mpMul (n + 1) c.num (mpMul (n + 1) pref suff)
        mpolyToPolyFrac numPoly :: buildBiv (mpMul (n + 1) pref c.den) rest
  buildBiv (mpOne (n + 1)) F

/-- Evaluate `F ∈ (FracMPoly n)[x_0][Z]` at `x_0 = a₀ : FracMPoly n` to get `F(a₀, Z) ∈ (FracMPoly n)[Z]`. -/
def evalBivAtBase {n : Nat} (F : Poly (Poly (FracMPoly n))) (a₀ : FracMPoly n) :
    Poly (FracMPoly n) :=
  let K := fracMPolyField n
  polyTrim K (F.map fun c => polyEval K c a₀)

/-- Find the first integer `a₀ ∈ {0, 1, …, maxA}` such that `F(a₀, Z)` has the same `Z`-degree
as `F` and is squarefree in `Z`. -/
def findGoodBasePtAux {n : Nat} (F : Poly (Poly (FracMPoly n))) (df : Nat) :
    Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
      let K := fracMPolyField n
      let fa := evalBivAtBase F (K.ofNat k)
      if polyDeg K fa == df && isSqfreeGen K fa then k
      else findGoodBasePtAux F df fuel (k + 1)

/-- Multiply two bivariate polynomials in `E[X][Z]`. -/
def bivMul {α : Type} (E : CompField α) (p q : Poly (Poly α)) : Poly (Poly α) :=
  let rec addBiv : Poly (Poly α) → Poly (Poly α) → Poly (Poly α)
    | [], y => y
    | x, [] => x
    | a :: x, b :: y => polyAdd E a b :: addBiv x y
  let rec go : Poly (Poly α) → Poly (Poly α) → Poly (Poly α)
    | [], _ => []
    | a :: rest, q' => addBiv (q'.map (polyMul E a)) ([] :: go rest q')
  go p q

/-- Apply a Galois automorphism `σ ∈ Gal(L / K)` to a bivariate polynomial in `L[X][Z]`. -/
def bivGalApply {α : Type} (K : CompField α) (m σ : Poly α)
    (F : Poly (Poly (Poly α))) : Poly (Poly (Poly α)) :=
  F.map fun cX => cX.map fun c => polyMod K (polyComp K c σ) m

/-- Check equality of two bivariate polynomials in `E[X][Z]`. -/
def bivEq {α : Type} (E : CompField α) (p q : Poly (Poly α)) : Bool :=
  let rec go : Poly (Poly α) → Poly (Poly α) → Bool
    | [], [] => true
    | [], b :: y => polyIsZero E b && go [] y
    | a :: x, [] => polyIsZero E a && go x []
    | a :: x, b :: y => polyEq E a b && go x y
  go p q

/-- Group geometrically irreducible factors `fs` in `L[X][Z]` into `Gal(L / K)`-orbits,
multiplying each orbit together to obtain the irreducible factors in `K[X][Z]`! -/
def groupGalOrbitsAux {α : Type} (K : CompField α) (m : Poly α) (galElems : List (Poly α)) :
    Nat → List (Poly (Poly (Poly α))) → List (Poly (Poly α))
  | 0, _ => []
  | _, [] => []
  | fuel + 1, f :: rest =>
      let L := extField K m
      -- Compute distinct conjugates of `f` under `galElems`:
      let conjs := galElems.foldl (fun acc σ =>
        let fσ := bivGalApply K m σ f
        if acc.any (bivEq L fσ) then acc else fσ :: acc) []
      -- Multiply all conjugates together; since it is `Gal(L/K)`-invariant, every coefficient lies in `K`!
      let orbitProdL := conjs.foldl (bivMul L) [polyOne L]
      let orbitProdK : Poly (Poly α) := orbitProdL.map fun cX =>
        polyTrim K (cX.map fun c => polyCoeff K c 0)
      let remaining := rest.filter fun g => !conjs.any (bivEq L g)
      orbitProdK :: groupGalOrbitsAux K m galElems fuel remaining

/-- **Recursive factorization over `ℚ(x₁, …, x_n)`** (structurally recursive on `n : Nat`!):
- `n = 0`: `factorPolyQ` over `ℚ`.
- `n + 1`: clear denominators in `x_0`, find a separable point `a₀ ∈ ℚ`, compute the splitting
  field `L` of `F(a₀, Z)` over `ℚ(x₁, …, x_n)` by recursion on `n`, run `geomFactor` in `L[x_0][Z]`,
  and multiply `Gal(L / ℚ(x₁, …, x_n))`-orbits! -/
def factorPolyFrac : (n : Nat) → Poly (FracMPoly n) → List (Poly (FracMPoly n))
  | 0, f =>
      let fQ : Poly RatQ := f.map fun c => RatQ.div c.num c.den
      (factorPolyQ fQ).map fun g => g.map (fracOfRat 0)
  | n + 1, f =>
      let F := fracMPolyField (n + 1)
      let sf := polySqfreePart F f
      let df := polyDeg F sf
      if df == 0 then []
      else if df == 1 then [sf]
      else
        let Fbiv := clearDenomToBiv sf
        let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg (fracMPolyField n) c)) 0
        let a₀Nat := findGoodBasePtAux Fbiv df (2 * df * (maxDegX + 1) + 4) 0
        let K := fracMPolyField n
        let a₀ := K.ofNat a₀Nat
        let fa := evalBivAtBase Fbiv a₀
        let sd := splittingFieldGen K (factorPolyFrac n) fa
        let L := extField K sd.minpoly
        -- Lift `Fbiv` to `L[x_0][Z]` and make it monic in `Z`? (Already monic up to `lc` in `K[x_0]`;
        -- note `geomFactor` works on monic `Z`-polynomials, so divide by `lc` after shifting `Z ↦ Z / lc`
        -- or simply divide if `Fbiv` is already monic in `Z`—here `sf` is monic in `Z`, so after
        -- `clearDenomToBiv`, `lc_Z(Fbiv) = D(x_0) ∈ K[x_0]`! Make monic via `D^(df-1) * Fbiv(x_0, Z/D)`!)
        let D : Poly (FracMPoly n) := Fbiv.getLastD (polyOne K)
        -- Build monic `Fmon(x_0, W) = D^(df-1) * Fbiv(x_0, W / D) = ∑_{j=0}^{df} c_j * D^(df - 1 - j) * W^j`:
        let FmonK : Poly (Poly (FracMPoly n)) :=
          (Fbiv.zipIdx).map fun (c, j) =>
            if j == df then polyOne K
            else polyMul K c (polyPow K D (df - 1 - j))
        let D_a₀ := polyEval K D a₀
        let rootsW : List (Poly (FracMPoly n)) :=
          sd.roots.map fun r => L.mul (polyC K D_a₀) r
        let FmonL : Poly (Poly (Poly (FracMPoly n))) :=
          FmonK.map fun cX => cX.map (polyC K)
        let geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
        let orbitFactors := groupGalOrbitsAux K sd.minpoly sd.galElems (geomFactors.length + 1) geomFactors
        -- Substitute back `W = D * Z` and convert each factor back to `Poly (FracMPoly (n + 1))`!
        let D_frac := polyFracToFrac D
        orbitFactors.map fun gK =>
          let raw : Poly (FracMPoly (n + 1)) := (gK.zipIdx).map fun (cX, j) =>
            F.mul (polyFracToFrac cX) (F.pow D_frac j)
          polyMonic F raw

/-- **Recursive splitting field & Galois group over `ℚ(x₁, …, x_n)`**. -/
def splittingFieldFrac (n : Nat) (f : Poly (FracMPoly n)) : SplitDataGen (FracMPoly n) :=
  splittingFieldGen (fracMPolyField n) (factorPolyFrac n) f

end FODecide.FinFields
