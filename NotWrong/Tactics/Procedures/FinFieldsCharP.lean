/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerStrat

/-!
# Characteristic-`p` Tower Engine & Combined Finite-Field Decision Procedure (Pure `Init`)

Provides:
1. `fpField p : CompField Nat` for `𝔽_p = ZMod p`.
2. Generic finite-field univariate factoring (`factorPolyFin`) and Frobenius splitting field
   (`splitPolyFin`) over any finite `CompField α` with explicit element list `elems : List α`.
3. `engineFp p : TowerEngine Nat` for fixed characteristic `p` (handling both finite towers
   `dim = 0` via `factorPolyFin`/`splitPolyFin` and function-field towers `dim ≥ 1` via
   `towerInfElem` + `geomFactor` + `groupGalOrbitsAux`).
4. `decideFinFieldsTower : RingForm → Bool`, combining `engineQ` (char `p > P₀`),
   `engineFp p` (each prime `p ≤ P₀`), and `checkFinField` (small prime powers `q ≤ bound`).
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Computable Field `𝔽_p` (`fpField p`) -/

/-- Computable `CompField Nat` for `𝔽_p` (assuming `p` is prime). -/
def fpField (p : Nat) : CompField Nat where
  zero := 0
  one := 1 % p
  add a b := (a + b) % p
  sub a b := (a + (p - b % p)) % p
  neg a := (p - a % p) % p
  mul a b := (a * b) % p
  inv a := fpInv p a
  isZero a := a % p == 0
  eq a b := a % p == b % p

/-! ## Section 2: Univariate Factoring & Frobenius Splitting Field over Finite Fields -/

/-- All polynomials of length `≤ k` over a finite field `(K, elems)`. -/
def allPolysOver {α : Type} (K : CompField α) (elems : List α) : Nat → List (Poly α)
  | 0 => [[]]
  | k + 1 =>
      let rest := allPolysOver K elems k
      elems.flatMap fun c =>
        rest.map fun g => polyTrim K (c :: g)

/-- All monic polynomials of exact degree `k` over a finite field `(K, elems)`. -/
def allMonicOver {α : Type} (K : CompField α) (elems : List α) (k : Nat) : List (Poly α) :=
  (allPolysOver K elems k).map fun g =>
    let pad := g ++ List.replicate (k - g.length) K.zero
    pad ++ [K.one]

/-- Divide out all occurrences of a factor `g` from `f` (with structural fuel). -/
def divOutFactor {α : Type} (K : CompField α) (g : Poly α) : Nat → Poly α → Poly α
  | 0, f => f
  | fuel + 1, f =>
      if polyDeg K f < polyDeg K g then f
      else if polyIsZero K (polyMod K f g) then
        divOutFactor K g fuel (polyDiv K f g)
      else f

/-- Trial-divide `f` by a list of candidate monic divisors `cands`, collecting distinct
irreducible factors in ascending degree order. -/
def trialDivList {α : Type} (K : CompField α) :
    List (Poly α) → Poly α → List (Poly α) → Poly α × List (Poly α)
  | [], f, acc => (f, acc)
  | g :: gs, f, acc =>
      if polyDeg K f < polyDeg K g then (f, acc)
      else if polyIsZero K (polyMod K f g) then
        let f' := divOutFactor K g (polyDeg K f + 1) f
        trialDivList K gs f' (g :: acc)
      else
        trialDivList K gs f acc

/-- Trial-divide `f` by all monic polynomials of degree `d, d+1, …, maxD`. -/
def trialDivDegs {α : Type} (K : CompField α) (elems : List α) :
    Nat → Nat → Poly α → List (Poly α) → List (Poly α)
  | 0, _, f, acc =>
      if polyDeg K f ≥ 1 then polyMonic K f :: acc else acc
  | fuel + 1, d, f, acc =>
      if 2 * d > polyDeg K f then
        if polyDeg K f ≥ 1 then polyMonic K f :: acc else acc
      else
        let (f', acc') := trialDivList K (allMonicOver K elems d) f acc
        trialDivDegs K elems fuel (d + 1) f' acc'

/-- Compute the list of distinct monic irreducible factors of `f` over a finite field `(K, elems)`. -/
def factorPolyFin {α : Type} (K : CompField α) (elems : List α) (f : Poly α) : List (Poly α) :=
  let fm := polyMonic K f
  let df := polyDeg K fm
  if df == 0 then []
  else if df == 1 then [fm]
  else trialDivDegs K elems (df / 2 + 1) 1 fm []

/-- Check if a monic polynomial `g` of degree `≥ 1` is irreducible over `(K, elems)`. -/
def isIrredOver {α : Type} (K : CompField α) (elems : List α) (g : Poly α) : Bool :=
  let gm := polyMonic K g
  let d := polyDeg K gm
  if d == 0 then false
  else
    let facs := factorPolyFin K elems gm
    facs.length == 1 && polyDeg K (facs.headD []) == d

/-- Find the first monic irreducible polynomial of degree `d` over `(K, elems)`. -/
def findIrredOver {α : Type} (K : CompField α) (elems : List α) (d : Nat) : Poly α :=
  ((allMonicOver K elems d).find? (isIrredOver K elems)).getD (polyX K)

/-- `gcd` and `lcm` on `Nat` (structurally recursive via `Nat.gcd`). -/
def natLcm (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a * b) / Nat.gcd a b

/-- Modular polynomial exponentiation `a ^ e mod m` over `K[X]` (binary exponentiation with fuel). -/
def polyPowModFuel {α : Type} (K : CompField α) (m : Poly α) :
    Nat → Poly α → Nat → Poly α → Poly α
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then polyMod K (polyMul K acc base) m else acc
        polyPowModFuel K m fuel (polyMod K (polyMul K base base) m) (exp / 2) acc'

def polyPowMod {α : Type} (K : CompField α) (m a : Poly α) (e : Nat) : Poly α :=
  polyPowModFuel K m (e + 1) (polyMod K a m) e (polyOne K)

/-- Build the `d` Frobenius automorphisms `[X, X^q, X^{q^2}, …, X^{q^{d-1}}]` mod `m`. -/
def frobGalElems {α : Type} (K : CompField α) (m : Poly α) (q : Nat) :
    Nat → Poly α → List (Poly α)
  | 0, _ => []
  | k + 1, cur => cur :: frobGalElems K m q k (polyPowMod K m cur q)

/-- Splitting field & Galois group of `f ∈ K[Y]` over a finite field `(K, elems)` of size `q`:
`L = K[X]/(m)` where `deg m = lcm { deg g | g ∈ factorPolyFin K elems f }`,
roots found by scanning `allPolysOver K elems D`, and `galElems` generated by `q`-Frobenius! -/
def splitPolyFin {α : Type} (K : CompField α) (elems : List α) (f : Poly α) : SplitDataGen α :=
  let facs := factorPolyFin K elems f
  let D := facs.foldl (fun acc g => natLcm acc (polyDeg K g)) 1
  let m := findIrredOver K elems D
  let L := extField K m
  let fL := f.map (polyC K)
  let allL := allPolysOver K elems D
  let roots := allL.filter fun r => L.isZero (polyEval L fL r)
  let q := elems.length
  let gals := frobGalElems K m q D (polyMod K (polyX K) m)
  { minpoly := m, roots := roots, galElems := gals }

/-! ## Section 3: Tower Element Lists (`dim = 0`) & Infinite Sequences (`dim ≥ 1`) -/

/-- For a 0-dimensional tower `B : BaseTower Nat s` over `𝔽_p`, enumerate all elements of `K(B)`. -/
def towerElemsFp (p : Nat) : {n : Nat} → {s : TowerShape n} → BaseTower Nat s → List (s.Elem Nat)
  | _, .base, .base => List.range p
  | _, .free _, .free _ => [] -- unused when `dim = 0`
  | _, .alg _, .alg B' g _ =>
      let K' := B'.field (fpField p)
      let d := polyDeg K' g
      allPolysOver K' (towerElemsFp p B') d

/-- For a tower `B : BaseTower Nat s` with `s.dim ≥ 1`, produce an injective sequence `k ↦ T^k`
of infinitely many distinct elements of `K(B)`, where `T` is the outermost free variable. -/
def towerInfElem (p : Nat) : {n : Nat} → {s : TowerShape n} → BaseTower Nat s → Nat → s.Elem Nat
  | _, .base, .base, k => k % p
  | _, .free _, .free B', k =>
      let K' := B'.field (fpField p)
      rfOfPoly K' (polyPow K' (polyX K') k)
  | _, .alg _, .alg B' _ _, k =>
      B'.liftAlg (fpField p) (towerInfElem p B' k)

/-! ## Section 4: Characteristic-`p` Function-Field Factorizer & Splitting Field -/

/-- Find the first base point `a₀` in `pts : List α` such that `F(a₀, Z)` has degree `df`
and is separable (`gcd(F(a₀, Z), F'(a₀, Z)) = 1`). -/
def rfFindGoodBasePtList {α : Type} (K : CompField α) (F : Poly (Poly α)) (df : Nat) :
    List α → α
  | [] => K.zero
  | a :: rest =>
      let fa := rfEvalBase K F a
      if polyDeg K fa == df && isSqfreeGen K fa then a
      else rfFindGoodBasePtList K F df rest

/-- Find minimal extension degree `e ≥ 1` such that `q ^ e ≥ target` (structural fuel `target + 1`). -/
def findExtDegFuel (q target : Nat) : Nat → Nat → Nat → Nat
  | 0, e, _ => e
  | fuel + 1, e, cur =>
      if cur ≥ target then e
      else findExtDegFuel q target fuel (e + 1) (cur * max q 2)

/-- Characteristic-`p` separable part of a polynomial over `K` (when `gcd(f, f')` has degree `> 0`,
divide out `gcd(f, f')`; if `f' = 0`, return `f` monic). -/
def polySepPartCharP {α : Type} (K : CompField α) (f : Poly α) : Poly α :=
  let fm := polyMonic K f
  let df := polyDeriv K fm
  if polyIsZero K df then fm
  else polyMonic K (polyDiv K fm (polyGcd K fm df))

/-- Substitute `Y ↦ Y - s * α` into `f ∈ (K[α]/(m))[Y]` for any `s : α`. -/
def shiftByAlphaElem {α : Type} (K : CompField α) (m : Poly α) (s : α) (f : Poly (Poly α)) :
    Poly (Poly α) :=
  let E := extField K m
  let negSAlpha : Poly α := polyMod K [K.zero, K.neg s] m
  polyComp E f [negSAlpha, E.one]

/-- Compute Trager norm `N_{E/K}(f(Y)) = Res_α(m(α), f(α, Y)) ∈ K[Y]` via evaluation at
a supplied list of distinct points `evalPts : List α` (of length `≥ deg(m) * deg(f) + 1`). -/
def tragerNormWithPts {α : Type} (K : CompField α) (m : Poly α) (evalPts : List α)
    (f : Poly (Poly α)) : Poly α :=
  let E := extField K m
  let degN := polyDeg K m * polyDeg E f
  let pts : List (α × α) := (evalPts.take (degN + 1)).map fun y =>
    let fy := polyEval E f (polyC K y)
    (y, polyResultant K m fy)
  polyMonic K (lagrangeInterpGen K pts)

/-- Characteristic-`p` Trager shift finder using a supplied list of candidate shifts `shifts : List α`. -/
def findGoodShiftList {α : Type} (K : CompField α) (m : Poly α) (evalPts : List α)
    (f : Poly (Poly α)) : List α → α × Poly α
  | [] => (K.zero, polyOne K)
  | s :: rest =>
      let nrm := tragerNormWithPts K m evalPts (shiftByAlphaElem K m s f)
      if isSqfreeGen K nrm then (s, nrm)
      else findGoodShiftList K m evalPts f rest

/-- Characteristic-`p` Trager factorizer over `K[α]/(m)` given a factorizer `factorK` for `K[Y]`
and a list of distinct candidate shifts `shifts : List α` (of size `> deg(m) * deg(f)^2`). -/
def factorPolyExtList {α : Type} (K : CompField α) (factorK : Poly α → List (Poly α))
    (m : Poly α) (shifts : List α) (f : Poly (Poly α)) : List (Poly (Poly α)) :=
  let E := extField K m
  let fm := polySepPartCharP E f
  let df := polyDeg E fm
  if df == 0 then []
  else if df == 1 then [fm]
  else
    let (s, nrm) := findGoodShiftList K m shifts fm shifts
    let nrmFactors := factorK nrm
    nrmFactors.filterMap fun hK =>
      let hE : Poly (Poly α) := hK.map (polyC K)
      let fShifted := shiftByAlphaElem K m s fm
      let gShifted := polyGcd E fShifted hE
      if polyDeg E gShifted == 0 then none
      else some (polyMonic E (shiftByAlphaElem K m (K.neg s) gShifted))

/-- Primitive-element step over `K` using a supplied list of candidate shifts `shifts : List α`:
given irreducible `m ∈ K[X]` and irreducible separable `g ∈ (K[θ]/(m))[Y]`, finds `s ∈ shifts`
such that `N(g(Y - s θ))` is squarefree and returns `(m', θ_in_L', β_in_L')`. -/
def adjoinRootPrimList {α : Type} (K : CompField α) (m : Poly α)
    (g : Poly (Poly α)) (shifts : List α) : Poly α × Poly α × Poly α :=
  let dm := polyDeg K m
  if dm ≤ 1 then
    let θ0 := if dm == 1 then K.neg (polyCoeff K m 0) else K.zero
    let gK : Poly α := g.map fun c => polyEval K c θ0
    (gK, polyC K θ0, polyX K)
  else
    let (s, m') := findGoodShiftList K m shifts g shifts
    let L' := extField K m'
    let θ' : Poly α := polyX K
    let negS : Poly α := polyC K (K.neg s)
    let yOfX : Poly (Poly α) := [θ', negS]
    let liftCoeff (c : Poly α) : Poly (Poly α) := c.map (polyC K)
    let gOfX : Poly (Poly α) :=
      g.foldr (fun c acc => polyAdd L' (liftCoeff c) (polyMul L' yOfX acc)) []
    let mOfX : Poly (Poly α) := liftCoeff m
    let common := polyGcd L' mOfX gOfX
    let θInL' := L'.neg (polyCoeff L' common 0)
    let βInL' := L'.sub θ' (L'.mul (polyC K s) θInL')
    (m', θInL', βInL')

/-- Iteratively split a separable polynomial over `K[θ]/(m)` using `factorK` and a shift generator
`shiftsGen : Nat → List α` producing `N` distinct elements of `K`. -/
def splitLoopListFuel {α : Type} (K : CompField α) (factorK : Poly α → List (Poly α))
    (shiftsGen : Nat → List α) : Nat → Poly α → Poly (Poly α) → List (Poly α) →
    Poly α × List (Poly α)
  | 0, m, _, foundRoots => (m, foundRoots)
  | fuel + 1, m, f, foundRoots =>
      let E := extField K m
      let dm := polyDeg K m
      let df := polyDeg E f
      let shifts := shiftsGen (dm * dm * df * df + 4)
      let factors := factorPolyExtList K factorK m shifts f
      let (lins, nonlins) := factors.partition fun g => polyDeg E g == 1
      let newRoots := lins.map fun g => E.neg (polyCoeff E g 0)
      let allRoots := foundRoots ++ newRoots
      match nonlins with
      | [] => (m, allRoots)
      | g :: rest =>
          let dg := polyDeg E g
          let shiftsP := shiftsGen (dm * dg * dm * dg + 4)
          let (m', θInL', βInL') := adjoinRootPrimList K m g shiftsP
          let liftEl (p : Poly α) : Poly α := polyMod K (polyComp K p θInL') m'
          let liftP (h : Poly (Poly α)) : Poly (Poly α) := h.map liftEl
          let liftedRoots := βInL' :: allRoots.map liftEl
          let L' := extField K m'
          let gL' := liftP g
          let gQuot := polyDiv L' gL' [L'.neg βInL', L'.one]
          let restProd := rest.foldl (fun acc h => polyMul L' acc (liftP h)) gQuot
          splitLoopListFuel K factorK shiftsGen fuel m' restProd liftedRoots

/-- Splitting field & Galois group of a separable polynomial `f ∈ K[X]` over an infinite field `K`
given `factorK` and an injective shift generator `shiftsGen : Nat → List α`. -/
def splittingFieldList {α : Type} (K : CompField α) (factorK : Poly α → List (Poly α))
    (shiftsGen : Nat → List α) (f : Poly α) : SplitDataGen α :=
  let sf := polySepPartCharP K f
  let df := polyDeg K sf
  if df == 0 then
    { minpoly := polyX K, roots := [], galElems := [[]] }
  else
    let (m, roots) := splitLoopListFuel K factorK shiftsGen (df + 1) (polyX K) (sf.map (polyC K)) []
    let L := extField K m
    let dm := polyDeg K m
    let shiftsM := shiftsGen (dm * dm * dm * dm + 4)
    let mFactors := factorPolyExtList K factorK m shiftsM (m.map (polyC K))
    let galElems := mFactors.filterMap fun g =>
      if polyDeg L g == 1 then some (L.neg (polyCoeff L g 0)) else none
    { minpoly := m, roots := roots, galElems := galElems }

/-- Generic characteristic-`p` factorizer over `K(X)` given:
- `splitK`: splitting field over `K`
- `pts`: list of distinct base points in `K` (or in a finite extension when `dim = 0`)
Works whenever `pts.length > 2 * df * (maxDegX + 1) + 4`! -/
def factorPolyRatFuncWithPts {α : Type} (K : CompField α)
    (splitK : Poly α → SplitDataGen α) (pts : List α)
    (f : Poly (RatFuncPoly α)) : List (Poly (RatFuncPoly α)) :=
  let F := ratFuncField K
  let sf := polySepPartCharP F f
  let df := polyDeg F sf
  if df == 0 then []
  else if df == 1 then [sf]
  else
    let Fbiv := rfClearDenom K sf
    let a₀ := rfFindGoodBasePtList K Fbiv df pts
    let fa := rfEvalBase K Fbiv a₀
    let sd := splitK fa
    let L := extField K sd.minpoly
    let D := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly α) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    let D_a₀ := polyEval K D a₀
    let rootsW := sd.roots.map fun r => L.mul (polyC K D_a₀) r
    let FmonL := FmonK.map fun cX => cX.map (polyC K)
    let geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
    let orbitFactors := groupGalOrbitsAux K sd.minpoly sd.galElems (geomFactors.length + 1) geomFactors
    let D_rf := rfOfPoly K D
    orbitFactors.map fun gK =>
      let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
        F.mul (rfOfPoly K cX) (F.pow D_rf j)
      polyMonic F raw

/-- Factor `f ∈ K(X)[Z]` when `K` is a **finite** field `(K, elems)` of size `q`:
pass to a finite extension `K_ext = K[u]/(m_ext)` of size `q^e > 2*df*(maxDegX+1)+4`,
find a good base point `a₀ ∈ K_ext`, split `F(a₀, Z)` over `K_ext` to get `L = K[v]/(m_L)`
(a finite extension of `K`!), run `geomFactor` over `L`, and group `Gal(L/K)`-orbits via
`q`-Frobenius! -/
def factorPolyRatFuncOverFin {α : Type} (K : CompField α) (elems : List α)
    (f : Poly (RatFuncPoly α)) : List (Poly (RatFuncPoly α)) :=
  let F := ratFuncField K
  let sf := polySepPartCharP F f
  let df := polyDeg F sf
  if df == 0 then []
  else if df == 1 then [sf]
  else
    let Fbiv := rfClearDenom K sf
    let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
    let target := 2 * df * (maxDegX + 1) + 4
    let q := elems.length
    let e := findExtDegFuel q target (target + 1) 1 q
    let mExt := findIrredOver K elems e
    let KExt := extField K mExt
    let elemsExt := allPolysOver K elems e
    let FbivExt : Poly (Poly (Poly α)) := Fbiv.map fun cX => cX.map (polyC K)
    let a₀Ext := rfFindGoodBasePtList KExt FbivExt df elemsExt
    let faExt := rfEvalBase KExt FbivExt a₀Ext
    -- Splitting degree of `faExt` over `KExt`:
    let facsExt := factorPolyFin KExt elemsExt faExt
    let dSplit := facsExt.foldl (fun acc g => natLcm acc (polyDeg KExt g)) 1
    let D_tot := e * dSplit
    -- Build `L = K[v]/(mL)` of degree `D_tot` over `K` (contains `KExt` and splits `faExt`!):
    let mL := findIrredOver K elems D_tot
    let L := extField K mL
    let allL := allPolysOver K elems D_tot
    -- Embed `KExt ↪ L` by finding a root `u₀ ∈ L` of `mExt`:
    let mExtL := mExt.map (polyC K)
    let u₀ := (allL.find? fun r => L.isZero (polyEval L mExtL r)).getD []
    let a₀L := polyEval L (a₀Ext.map (polyC K)) u₀
    let D := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly α) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    let FmonL := FmonK.map fun cX => cX.map (polyC K)
    let FmonL_a0 := rfEvalBase L FmonL a₀L
    let rootsW := allL.filter fun r => L.isZero (polyEval L FmonL_a0 r)
    let gals := frobGalElems K mL q D_tot (polyMod K (polyX K) mL)
    let geomFactors := geomFactor L FmonL a₀L rootsW
    let orbitFactors := groupGalOrbitsAux K mL gals (geomFactors.length + 1) geomFactors
    let D_rf := rfOfPoly K D
    orbitFactors.map fun gK =>
      let raw : Poly (RatFuncPoly α) := (gK.zipIdx).map fun (cX, j) =>
        F.mul (rfOfPoly K cX) (F.pow D_rf j)
      polyMonic F raw

/-- Mutual factorizer & splitting field for `BaseTower Nat s` in characteristic `p`:
- When `s.dim = 0`, `K(B)` is a finite field → `factorPolyFin` & `splitPolyFin`.
- When `s.dim ≥ 1`, `K(B)` is an infinite function field → `factorPolyRatFuncOverFin` (if `B'.dim = 0`)
  or `factorPolyRatFuncWithPts` (if `B'.dim ≥ 1`), and `factorPolyExtList` at `.alg` steps. -/
def factorTowerFp (p : Nat) :
    {n : Nat} → {s : TowerShape n} → BaseTower Nat s → Poly (s.Elem Nat) → List (Poly (s.Elem Nat))
  | _, .base, .base => factorPolyFin (fpField p) (List.range p)
  | _, .free s', .free B' =>
      if s'.dim == 0 then
        factorPolyRatFuncOverFin (B'.field (fpField p)) (towerElemsFp p B')
      else
        fun f =>
          let K' := B'.field (fpField p)
          let F := ratFuncField K'
          let sf := polySepPartCharP F f
          let df := polyDeg F sf
          let Fbiv := rfClearDenom K' sf
          let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K' c)) 0
          let pts := (List.range (2 * df * (maxDegX + 1) + 4)).map (towerInfElem p B')
          let shiftsGen := fun N => (List.range N).map (towerInfElem p B')
          factorPolyRatFuncWithPts K'
            (fun g => splittingFieldList K' (factorTowerFp p B') shiftsGen g) pts f
  | _, .alg s', .alg B' g e =>
      if s'.dim == 0 then
        factorPolyFin (extField (B'.field (fpField p)) g) (towerElemsFp p (.alg B' g e))
      else
        fun f =>
          let K' := B'.field (fpField p)
          let E := extField K' g
          let df := polyDeg E f
          let dg := polyDeg K' g
          let shifts := (List.range (dg * dg * df * df + 4)).map (towerInfElem p B')
          factorPolyExtList K' (factorTowerFp p B') g shifts f

def splitTowerFp (p : Nat) {n : Nat} {s : TowerShape n} (B : BaseTower Nat s)
    (f : Poly (s.Elem Nat)) : SplitDataGen (s.Elem Nat) :=
  if s.dim == 0 then
    splitPolyFin (B.field (fpField p)) (towerElemsFp p B) f
  else
    let shiftsGen := fun N => (List.range N).map (towerInfElem p B)
    splittingFieldList (B.field (fpField p)) (factorTowerFp p B) shiftsGen f

/-- Geometric factorization over `K(B)(X)` in characteristic `p`. -/
def geomSplitFp (p : Nat) {n : Nat} {s : TowerShape n} (B : BaseTower Nat s)
    (coverPoly : Poly (RatFuncPoly (s.Elem Nat))) : GeomSplitData (s.Elem Nat) :=
  let K := B.field (fpField p)
  let RF := ratFuncField K
  let sf := polyTrim RF coverPoly
  let df := polyDeg RF sf
  let Fbiv := rfClearDenom K sf
  let maxDegX := Fbiv.foldl (fun acc c => max acc (polyDeg K c)) 0
  if s.dim == 0 then
    let elems := towerElemsFp p B
    let target := 2 * df * (maxDegX + 1) + 4
    let q := elems.length
    let e := findExtDegFuel q target (target + 1) 1 q
    let mExt := findIrredOver K elems e
    let KExt := extField K mExt
    let elemsExt := allPolysOver K elems e
    let FbivExt : Poly (Poly (Poly (s.Elem Nat))) := Fbiv.map fun cX => cX.map (polyC K)
    let a₀Ext := rfFindGoodBasePtList KExt FbivExt df elemsExt
    let faExt := rfEvalBase KExt FbivExt a₀Ext
    let facsExt := factorPolyFin KExt elemsExt faExt
    let dSplit := facsExt.foldl (fun acc g => natLcm acc (polyDeg KExt g)) 1
    let D_tot := e * dSplit
    let mL := findIrredOver K elems D_tot
    let L := extField K mL
    let allL := allPolysOver K elems D_tot
    let mExtL := mExt.map (polyC K)
    let u₀ := (allL.find? fun r => L.isZero (polyEval L mExtL r)).getD []
    let a₀L := polyEval L (a₀Ext.map (polyC K)) u₀
    let D := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly (s.Elem Nat)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    let FmonL := FmonK.map fun cX => cX.map (polyC K)
    let FmonL_a0 := rfEvalBase L FmonL a₀L
    let rootsW := allL.filter fun r => L.isZero (polyEval L FmonL_a0 r)
    let gals := frobGalElems K mL q D_tot (polyMod K (polyX K) mL)
    let geomFactors := geomFactor L FmonL a₀L rootsW
    let witnesses := match geomFactors.head? with
      | some G1 => ostrowskiWitnesses L G1 a₀L rootsW
      | none => []
    { basePt := a₀L
      minpoly := mL
      galElems := gals
      rootsW := rootsW
      geomFactors := geomFactors
      witnesses := witnesses }
  else
    let pts := (List.range (2 * df * (maxDegX + 1) + 4)).map (towerInfElem p B)
    let a₀ := rfFindGoodBasePtList K Fbiv df pts
    let fa := rfEvalBase K Fbiv a₀
    let sd := splitTowerFp p B fa
    let L := extField K sd.minpoly
    let D := Fbiv.getLastD (polyOne K)
    let FmonK : Poly (Poly (s.Elem Nat)) :=
      (Fbiv.zipIdx).map fun (c, j) =>
        if j == df then polyOne K else polyMul K c (polyPow K D (df - 1 - j))
    let D_a₀ := polyEval K D a₀
    let rootsW := sd.roots.map fun r => L.mul (polyC K D_a₀) r
    let FmonL := FmonK.map fun cX => cX.map (polyC K)
    let geomFactors := geomFactor L FmonL (polyC K a₀) rootsW
    let witnesses := match geomFactors.head? with
      | some G1 => ostrowskiWitnesses L G1 (polyC K a₀) rootsW
      | none => []
    { basePt := polyC K a₀
      minpoly := sd.minpoly
      galElems := sd.galElems
      rootsW := rootsW
      geomFactors := geomFactors
      witnesses := witnesses }

/-- Fixed-characteristic `TowerEngine Nat` over `𝔽_p`. -/
def engineFp (p : Nat) : TowerEngine Nat where
  K₀ := fpField p
  charP := p
  elemHeight _ := p
  factorTower B := factorTowerFp p B
  splitTower B := splitTowerFp p B
  geomSplit B := geomSplitFp p B

/-! ## Section 5: Combined Computable Decision Procedure `decideFinFieldsTower` -/

/-- Check `φ` in `𝔽_{p^k}` for all `k ≥ 1` with `p^k ≤ bound` (structural fuel `bound + 1`). -/
def checkPrimePowersUpToFuel (p bound : Nat) (φ : RingForm) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, k, pk =>
      if pk > bound then true
      else checkFinField p k φ && checkPrimePowersUpToFuel p bound φ fuel (k + 1) (pk * max p 2)

/-- Decide `∀ k ≥ 1, 𝔽_{p^k} ⊨ φ` for a fixed prime `p`. -/
def decideFinFieldsCharP (p : Nat) (φ : RingForm) : Bool :=
  let Sp := towerStratify (engineFp p) 0 φ
  towerDecideStrat0 Sp && checkPrimePowersUpToFuel p Sp.threshold φ (Sp.threshold + 1) 1 p

/-- **Complete Computable Decision Procedure for the Theory of Finite Fields** (Ax 1968):
1. Stratifies `φ` over `ℚ` (`engineQ`) → decides all `𝔽_{p^k}` with `p > P₀` and `p^k > P₀`.
2. For each prime `p ≤ P₀`, runs `decideFinFieldsCharP p φ` → decides all `𝔽_{p^k}` of char `p`.
3. Checks all finite fields `𝔽_q` with `q ≤ P₀` via `checkAllFinFieldsUpTo`. -/
def decideFinFieldsTower (φ : RingForm) : Bool :=
  let S0 := towerStratify engineQ 0 φ
  towerDecideStrat0 S0 &&
  ((List.range (S0.threshold + 1)).all fun p =>
    if isPrimeBool p then decideFinFieldsCharP p φ else true) &&
  checkAllFinFieldsUpTo S0.threshold φ

end FODecide.FinFields
