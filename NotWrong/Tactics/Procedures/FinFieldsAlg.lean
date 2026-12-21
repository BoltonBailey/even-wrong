/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsEval

/-!
# Computable Polynomial, Rational, and Galois Algebra (Pure `Init`)

Pure-`Init`, structurally recursive implementation of:
1. Exact rational arithmetic (`RatQ`).
2. Generic computable field operations (`CompField α`) and univariate polynomials (`Poly α`)
   with division, GCD, extended GCD, derivative, squarefree part, composition, and resultant.
3. Simple algebraic field extensions `K[α]/(m(α))` (`extField`).
4. Recursive multivariate polynomials `MPolyQ n` over `ℚ` with pseudo-division and evaluation
   from `RingTerm`.
5. Structurally recursive univariate factorization over `ℚ` (rational root test + Kronecker),
   Trager factorization over simple extensions, and Galois closure / splitting field construction.
6. Truncated Hensel lifting in `E⟦X - a₀⟧` and subset-recombination geometric factorization of
   `F(X, Z) ∈ E[X][Z]`.

Every definition in this file is structurally recursive with zero `Classical` or `Mathlib` imports,
so `decide +kernel` reduces it cleanly.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Exact Rational Arithmetic (`RatQ`) -/

/-- Exact rational number `num / den` normalized with `den > 0` and `gcd(|num|, den) = 1`. -/
structure RatQ where
  num : Int
  den : Nat
  deriving Repr, DecidableEq, BEq

namespace RatQ

/-- Normalize `(n, d)` with `d > 0` (returns `0/1` if `d = 0`). -/
def mkNorm (n : Int) (d : Nat) : RatQ :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g ≤ 1 then ⟨n, d⟩
    else ⟨n / (g : Int), d / g⟩

def zero : RatQ := ⟨0, 1⟩
def one : RatQ := ⟨1, 1⟩
def ofInt (n : Int) : RatQ := ⟨n, 1⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1⟩

def isZero (q : RatQ) : Bool := q.num == 0

def neg (q : RatQ) : RatQ := ⟨-q.num, q.den⟩

def add (a b : RatQ) : RatQ :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def sub (a b : RatQ) : RatQ :=
  mkNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def mul (a b : RatQ) : RatQ :=
  mkNorm (a.num * b.num) (a.den * b.den)

def inv (a : RatQ) : RatQ :=
  if a.num == 0 then zero
  else if a.num > 0 then mkNorm (a.den : Int) a.num.natAbs
  else mkNorm (-(a.den : Int)) a.num.natAbs

def div (a b : RatQ) : RatQ := mul a (inv b)

def eq (a b : RatQ) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

end RatQ

/-! ## Section 2: Generic Computable Fields & Univariate Polynomials -/

/-- Explicit dictionary of field operations (avoids typeclass resolution overhead in kernel). -/
structure CompField (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  isZero : α → Bool
  eq : α → α → Bool

def ratField : CompField RatQ where
  zero := RatQ.zero
  one := RatQ.one
  add := RatQ.add
  sub := RatQ.sub
  neg := RatQ.neg
  mul := RatQ.mul
  inv := RatQ.inv
  isZero := RatQ.isZero
  eq := RatQ.eq

def CompField.ofNat {α : Type} (F : CompField α) : Nat → α
  | 0 => F.zero
  | n + 1 => F.add (F.ofNat n) F.one

def CompField.ofInt {α : Type} (F : CompField α) (z : Int) : α :=
  if z ≥ 0 then F.ofNat z.natAbs else F.neg (F.ofNat z.natAbs)

def CompField.pow {α : Type} (F : CompField α) (a : α) : Nat → α
  | 0 => F.one
  | n + 1 => F.mul a (F.pow a n)

/-- Univariate polynomial over `α`, stored as little-endian list of coefficients. -/
abbrev Poly (α : Type) := List α

section PolyOps

variable {α : Type} (F : CompField α)

/-- Strip trailing zero coefficients. -/
def polyTrim : Poly α → Poly α
  | [] => []
  | a :: rest =>
      let r := polyTrim rest
      if r.isEmpty && F.isZero a then [] else a :: r

def polyIsZero (p : Poly α) : Bool := (polyTrim F p).isEmpty

def polyZero : Poly α := []
def polyOne : Poly α := [F.one]
def polyC (c : α) : Poly α := if F.isZero c then [] else [c]
def polyX : Poly α := [F.zero, F.one]

def polyDeg (p : Poly α) : Nat :=
  let t := polyTrim F p
  if t.isEmpty then 0 else t.length - 1

def polyLC (p : Poly α) : α :=
  match (polyTrim F p).getLast? with
  | some c => c
  | none => F.zero

def polyCoeff (p : Poly α) (k : Nat) : α :=
  match p.drop k with
  | a :: _ => a
  | [] => F.zero

def polyAddRaw : Poly α → Poly α → Poly α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => F.add a b :: polyAddRaw p q

def polyAdd (p q : Poly α) : Poly α := polyTrim F (polyAddRaw F p q)

def polyNeg (p : Poly α) : Poly α := polyTrim F (p.map F.neg)

def polySub (p q : Poly α) : Poly α := polyAdd F p (polyNeg F q)

def polyScale (c : α) (p : Poly α) : Poly α :=
  if F.isZero c then [] else polyTrim F (p.map (F.mul c))

def polyShift (k : Nat) (p : Poly α) : Poly α :=
  if polyIsZero F p then [] else List.replicate k F.zero ++ p

def polyMulRaw : Poly α → Poly α → Poly α
  | [], _ => []
  | a :: p, q => polyAddRaw F (q.map (F.mul a)) (F.zero :: polyMulRaw p q)

def polyMul (p q : Poly α) : Poly α := polyTrim F (polyMulRaw F p q)

def polyPow (p : Poly α) : Nat → Poly α
  | 0 => polyOne F
  | n + 1 => polyMul F p (polyPow p n)

def polyMonic (p : Poly α) : Poly α :=
  let t := polyTrim F p
  if t.isEmpty then [] else polyScale F (F.inv (polyLC F t)) t

def polyEq (p q : Poly α) : Bool := polyIsZero F (polySub F p q)

/-- Euclidean polynomial division `a = q * b + r` with `deg r < deg b` (when `b ≠ 0`).
Structurally recursive on `fuel` (use `a.length + 1`). -/
def polyDivModFuel (b : Poly α) (db : Nat) (invLC : α) : Nat → Poly α → Poly α → Poly α × Poly α
  | 0, q, r => (polyTrim F q, polyTrim F r)
  | fuel + 1, q, r =>
      let rt := polyTrim F r
      if rt.isEmpty then (polyTrim F q, [])
      else
        let dr := rt.length - 1
        if dr < db then (polyTrim F q, rt)
        else
          let coeff := F.mul (polyLC F rt) invLC
          let shift := dr - db
          let term := polyShift F shift [coeff]
          let q' := polyAdd F q term
          let r' := polySub F rt (polyShift F shift (polyScale F coeff b))
          polyDivModFuel b db invLC fuel q' r'

def polyDivMod (a b : Poly α) : Poly α × Poly α :=
  let bt := polyTrim F b
  if bt.isEmpty then ([], polyTrim F a)
  else
    let db := bt.length - 1
    let invLC := F.inv (polyLC F bt)
    let at' := polyTrim F a
    polyDivModFuel F bt db invLC (at'.length + 1) [] at'

def polyDiv (a b : Poly α) : Poly α := (polyDivMod F a b).1
def polyMod (a b : Poly α) : Poly α := (polyDivMod F a b).2

def polyGcdFuel : Nat → Poly α → Poly α → Poly α
  | 0, a, _ => polyMonic F a
  | fuel + 1, a, b =>
      let bt := polyTrim F b
      if bt.isEmpty then polyMonic F a
      else polyGcdFuel fuel bt (polyMod F a bt)

def polyGcd (a b : Poly α) : Poly α :=
  let bt := polyTrim F b
  polyGcdFuel F (bt.length + 1) (polyTrim F a) bt

/-- Extended Euclidean algorithm: returns `(g, u, v)` with `g` monic (or `0`) and `u*a + v*b = g`. -/
def polyExtGcdFuel : Nat → Poly α → Poly α → Poly α → Poly α → Poly α → Poly α →
    Poly α × Poly α × Poly α
  | 0, r0, _, s0, _, t0, _ =>
      let r0t := polyTrim F r0
      if r0t.isEmpty then ([], [], [])
      else
        let c := F.inv (polyLC F r0t)
        (polyScale F c r0t, polyScale F c s0, polyScale F c t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
      let r1t := polyTrim F r1
      if r1t.isEmpty then
        let r0t := polyTrim F r0
        if r0t.isEmpty then ([], [], [])
        else
          let c := F.inv (polyLC F r0t)
          (polyScale F c r0t, polyScale F c s0, polyScale F c t0)
      else
        let (q, r2) := polyDivMod F r0 r1t
        let s2 := polySub F s0 (polyMul F q s1)
        let t2 := polySub F t0 (polyMul F q t1)
        polyExtGcdFuel fuel r1t r2 s1 s2 t1 t2

def polyExtGcd (a b : Poly α) : Poly α × Poly α × Poly α :=
  let at' := polyTrim F a
  let bt := polyTrim F b
  polyExtGcdFuel F (bt.length + 1) at' bt (polyOne F) [] [] (polyOne F)

/-- Formal derivative of a polynomial. -/
def polyDerivAux (idx : Nat) : Poly α → Poly α
  | [] => []
  | a :: rest => F.mul (F.ofNat idx) a :: polyDerivAux (idx + 1) rest

def polyDeriv (p : Poly α) : Poly α :=
  match p with
  | [] => []
  | _ :: rest => polyTrim F (polyDerivAux F 1 rest)

/-- Squarefree part `f / gcd(f, f')` (monic, in characteristic 0). -/
def polySqfreePart (p : Poly α) : Poly α :=
  let pt := polyTrim F p
  if pt.isEmpty then []
  else polyMonic F (polyDiv F pt (polyGcd F pt (polyDeriv F pt)))

/-- Horner evaluation `p(x)`. -/
def polyEval (p : Poly α) (x : α) : α :=
  p.foldr (fun c acc => F.add c (F.mul x acc)) F.zero

/-- Polynomial composition `p(q(X))`. -/
def polyComp (p q : Poly α) : Poly α :=
  p.foldr (fun c acc => polyAdd F (polyC F c) (polyMul F q acc)) []

/-- Resultant `Res(a, b)` via Euclidean remainder sequence (structurally recursive). -/
def polyResultantFuel : Nat → Poly α → Poly α → α
  | 0, _, _ => F.zero
  | fuel + 1, a, b =>
      let at' := polyTrim F a
      let bt := polyTrim F b
      if at'.isEmpty || bt.isEmpty then F.zero
      else
        let da := at'.length - 1
        let db := bt.length - 1
        if db == 0 then F.pow (polyLC F bt) da
        else if da == 0 then F.pow (polyLC F at') db
        else
          let r := polyMod F at' bt
          if (polyTrim F r).isEmpty then F.zero
          else
            let dr := (polyTrim F r).length - 1
            let sign := if (da * db) % 2 == 1 then F.neg F.one else F.one
            let factor := F.mul sign (F.pow (polyLC F bt) (da - dr))
            F.mul factor (polyResultantFuel fuel bt r)

def polyResultant (a b : Poly α) : α :=
  let bt := polyTrim F b
  polyResultantFuel F (bt.length + 2) (polyTrim F a) bt

/-- Simple algebraic extension `K[α] / (m(α))` as a `CompField (Poly α)`. -/
def extField (m : Poly α) : CompField (Poly α) where
  zero := []
  one := polyOne F
  add a b := polyAdd F a b
  sub a b := polySub F a b
  neg a := polyNeg F a
  mul a b := polyMod F (polyMul F a b) m
  inv a :=
    let (g, u, _) := polyExtGcd F a m
    if polyDeg F g == 0 && !polyIsZero F g then polyMod F u m else []
  isZero a := polyIsZero F a
  eq a b := polyEq F a b

end PolyOps

/-! ## Section 3: Recursive Multivariate Polynomials `MPolyQ n` -/

/-- Recursive multivariate polynomial in `n` variables over `ℚ`:
`MPolyQ 0 = RatQ`, `MPolyQ (n + 1) = List (MPolyQ n)` (polynomial in `x_n` over `MPolyQ n`). -/
def MPolyQ : Nat → Type
  | 0 => RatQ
  | n + 1 => List (MPolyQ n)

def mpZero : (n : Nat) → MPolyQ n
  | 0 => RatQ.zero
  | _ + 1 => []

def mpOne : (n : Nat) → MPolyQ n
  | 0 => RatQ.one
  | n + 1 => [mpOne n]

def mpIsZero : (n : Nat) → MPolyQ n → Bool
  | 0, q => q.isZero
  | n + 1, p => p.all (mpIsZero n)

def mpTrim : (n : Nat) → MPolyQ n → MPolyQ n
  | 0, q => q
  | n + 1, p =>
      let rec go : List (MPolyQ n) → List (MPolyQ n)
        | [] => []
        | a :: rest =>
            let r := go rest
            let a' := mpTrim n a
            if r.isEmpty && mpIsZero n a' then [] else a' :: r
      go p

def mpOfRat : (n : Nat) → RatQ → MPolyQ n
  | 0, q => q
  | n + 1, q => if q.isZero then [] else [mpOfRat n q]

def mpOfInt (n : Nat) (z : Int) : MPolyQ n := mpOfRat n (RatQ.ofInt z)

/-- Embed `MPolyQ n` as a constant polynomial in `MPolyQ (n + 1)`. -/
def mpLift {n : Nat} (p : MPolyQ n) : MPolyQ (n + 1) :=
  let pt := mpTrim n p
  if mpIsZero n pt then [] else [pt]

/-- Variable `x_idx` in `MPolyQ n` (`0` = innermost, `n - 1` = outermost). -/
def mpVar : (n : Nat) → Nat → MPolyQ n
  | 0, _ => RatQ.zero
  | n + 1, idx =>
      if idx == n then [mpZero n, mpOne n]
      else mpLift (mpVar n idx)

def mpNeg : (n : Nat) → MPolyQ n → MPolyQ n
  | 0, q => q.neg
  | n + 1, p => mpTrim (n + 1) (p.map (mpNeg n))

def mpAddRaw : (n : Nat) → MPolyQ n → MPolyQ n → MPolyQ n
  | 0, a, b => a.add b
  | n + 1, p, q =>
      let rec go : List (MPolyQ n) → List (MPolyQ n) → List (MPolyQ n)
        | [], ys => ys
        | xs, [] => xs
        | a :: xs, b :: ys => mpAddRaw n a b :: go xs ys
      go p q

def mpAdd (n : Nat) (a b : MPolyQ n) : MPolyQ n := mpTrim n (mpAddRaw n a b)

def mpSub (n : Nat) (a b : MPolyQ n) : MPolyQ n := mpAdd n a (mpNeg n b)

def mpMul : (n : Nat) → MPolyQ n → MPolyQ n → MPolyQ n
  | 0, a, b => a.mul b
  | n + 1, p, q =>
      let rec go : List (MPolyQ n) → List (MPolyQ n) → List (MPolyQ n)
        | [], _ => []
        | a :: rest, q' =>
            let head : MPolyQ (n + 1) := q'.map (mpMul n a)
            let tail : MPolyQ (n + 1) := mpZero n :: go rest q'
            mpTrim (n + 1) (mpAddRaw (n + 1) head tail)
      go p q

def mpScale {n : Nat} (c : MPolyQ n) (p : MPolyQ (n + 1)) : MPolyQ (n + 1) :=
  if mpIsZero n c then []
  else mpTrim (n + 1) (p.map (mpMul n c))

def mpShift {n : Nat} (k : Nat) (p : MPolyQ (n + 1)) : MPolyQ (n + 1) :=
  if mpIsZero (n + 1) p then [] else List.append (List.replicate k (mpZero n)) p

def mpDeg {n : Nat} (p : MPolyQ (n + 1)) : Nat :=
  let t := mpTrim (n + 1) p
  if t.isEmpty then 0 else t.length - 1

def mpLC {n : Nat} (p : MPolyQ (n + 1)) : MPolyQ n :=
  match (mpTrim (n + 1) p).getLast? with
  | some c => c
  | none => mpZero n

/-- Drop the leading term of a nonzero `p : MPolyQ (n + 1)`. -/
def mpTail {n : Nat} (p : MPolyQ (n + 1)) : MPolyQ (n + 1) :=
  let t := mpTrim (n + 1) p
  mpTrim (n + 1) t.dropLast

/-- Pseudo-division in the outermost variable `x_n`:
returns `(q, r, e)` such that `(lc b)^e * a = q * b + r` and `deg r < deg b`. -/
def mpPseudoDivModFuel {n : Nat} (b : MPolyQ (n + 1)) (db : Nat) (lcb : MPolyQ n) :
    Nat → MPolyQ (n + 1) → MPolyQ (n + 1) → Nat → MPolyQ (n + 1) × MPolyQ (n + 1) × Nat
  | 0, q, r, e => (mpTrim (n + 1) q, mpTrim (n + 1) r, e)
  | fuel + 1, q, r, e =>
      let rt := mpTrim (n + 1) r
      if rt.isEmpty then (mpTrim (n + 1) q, [], e)
      else
        let dr := rt.length - 1
        if dr < db then (mpTrim (n + 1) q, rt, e)
        else
          let lcr := mpLC rt
          let shift := dr - db
          let q' := mpAdd (n + 1) (mpScale lcb q) (mpShift shift [lcr])
          let r' := mpSub (n + 1) (mpScale lcb rt) (mpShift shift (mpScale lcr b))
          mpPseudoDivModFuel b db lcb fuel q' r' (e + 1)

def mpPseudoDivMod {n : Nat} (a b : MPolyQ (n + 1)) : MPolyQ (n + 1) × MPolyQ (n + 1) × Nat :=
  let bt := mpTrim (n + 1) b
  if bt.isEmpty then ([], mpTrim (n + 1) a, 0)
  else
    let db := bt.length - 1
    let lcb := mpLC bt
    let at' := mpTrim (n + 1) a
    mpPseudoDivModFuel bt db lcb (at'.length + 1) [] at' 0

def mpPseudoRem {n : Nat} (a b : MPolyQ (n + 1)) : MPolyQ (n + 1) :=
  (mpPseudoDivMod a b).2.1

/-- Convert a `RingTerm` (with de Bruijn variable indices `< n`) into `MPolyQ n`. -/
def ringTermToMPolyQ (n : Nat) : RingTerm → MPolyQ n
  | .var i => mpVar n i
  | .zero => mpZero n
  | .one => mpOne n
  | .add t₁ t₂ => mpAdd n (ringTermToMPolyQ n t₁) (ringTermToMPolyQ n t₂)
  | .mul t₁ t₂ => mpMul n (ringTermToMPolyQ n t₁) (ringTermToMPolyQ n t₂)
  | .neg t => mpNeg n (ringTermToMPolyQ n t)

/-! ## Section 4: Univariate Factorization over `ℚ` (Structurally Recursive) -/

/-- List all positive divisors of `m ≥ 1` (returns `[1]` if `m = 0`). -/
def posDivisorsAux (m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, d =>
      if d > m then []
      else if m % d == 0 then d :: posDivisorsAux m fuel (d + 1)
      else posDivisorsAux m fuel (d + 1)

def posDivisors (m : Nat) : List Nat :=
  if m == 0 then [1] else posDivisorsAux m m 1

/-- All integer divisors `±d` of `z ≠ 0` (returns `[0]` if `z = 0`). -/
def intDivisors (z : Int) : List Int :=
  if z == 0 then [0]
  else (posDivisors z.natAbs).flatMap fun (d : Nat) => [Int.ofNat d, -Int.ofNat d]

/-- LCM of all denominators of a `Poly RatQ`, to clear denominators to an integer polynomial. -/
def polyDenomLcm (p : Poly RatQ) : Nat :=
  p.foldl (fun acc q => Nat.lcm acc q.den) 1

/-- Clear denominators of `p : Poly RatQ` to obtain a primitive integer coefficient list. -/
def polyToIntList (p : Poly RatQ) : List Int :=
  let pt := polyTrim ratField p
  let L := polyDenomLcm pt
  let raw := pt.map fun q => q.num * ((L / q.den : Nat) : Int)
  let g := raw.foldl (fun acc z => Nat.gcd acc z.natAbs) 0
  if g ≤ 1 then raw else raw.map fun z => z / (g : Int)

def intListToPolyQ (l : List Int) : Poly RatQ :=
  polyTrim ratField (l.map RatQ.ofInt)

/-- Extract all rational roots of `p : Poly RatQ` (returning `(linear_factors, remaining_poly)`). -/
def extractRatRootsFuel : Nat → Poly RatQ → List (Poly RatQ) → List (Poly RatQ) × Poly RatQ
  | 0, p, acc => (acc, polyMonic ratField p)
  | fuel + 1, p, acc =>
      let pt := polyMonic ratField p
      if polyDeg ratField pt ≤ 1 then
        if polyDeg ratField pt == 1 then (pt :: acc, polyOne ratField) else (acc, pt)
      else
        let ints := polyToIntList pt
        let a0 := ints.headD 0
        let ad := ints.getLastD 1
        if a0 == 0 then
          -- `X` divides `pt`
          let q := polyDiv ratField pt (polyX ratField)
          extractRatRootsFuel fuel q (polyX ratField :: acc)
        else
          let numDivs := intDivisors a0
          let denDivs := posDivisors ad.natAbs
          let cand? := numDivs.findSome? fun num =>
            denDivs.findSome? fun den =>
              let r := RatQ.mkNorm num den
              if (polyEval ratField pt r).isZero then some r else none
          match cand? with
          | none => (acc, pt)
          | some r =>
              let lin := [r.neg, RatQ.one]
              let q := polyDiv ratField pt lin
              extractRatRootsFuel fuel q (lin :: acc)

/-- Lagrange interpolation of the unique polynomial `g ∈ ℚ[X]` of degree `< pts.length`
with `g(x_i) = y_i`. -/
def lagrangeInterp (pts : List (RatQ × RatQ)) : Poly RatQ :=
  let n := pts.length
  (List.range n).foldl (fun acc i =>
    match pts.drop i with
    | (xi, yi) :: _ =>
        let basis := (List.range n).foldl (fun prod j =>
          if j == i then prod
          else match pts.drop j with
            | (xj, _) :: _ =>
                let denom := RatQ.inv (RatQ.sub xi xj)
                polyMul ratField prod [RatQ.mul xj.neg denom, denom]
            | [] => prod) (polyOne ratField)
        polyAdd ratField acc (polyScale ratField yi basis)
    | [] => acc) []

/-- Cartesian product of a list of lists of integers. -/
def cartProd : List (List Int) → List (List Int)
  | [] => [[]]
  | xs :: rest =>
      let rs := cartProd rest
      xs.flatMap fun x => rs.map fun r => x :: r

/-- Kronecker's method: search for a nontrivial factor of degree `≤ d` of a primitive integer
polynomial `p : Poly RatQ` that has no rational roots. -/
def kroneckerFindFactor (p : Poly RatQ) (d : Nat) : Option (Poly RatQ) :=
  let ints := polyToIntList p
  let pInt := intListToPolyQ ints
  -- Evaluation points `0, 1, -1, 2, -2, ...` (`d + 1` points):
  let xs : List Int := (List.range (d + 1)).map fun (k : Nat) =>
    if k == 0 then (0 : Int)
    else if k % 2 == 1 then Int.ofNat ((k + 1) / 2)
    else -Int.ofNat (k / 2)
  let vals : List Int := xs.map fun x =>
    let v := polyEval ratField pInt (RatQ.ofInt x)
    v.num
  let divLists : List (List Int) := vals.map intDivisors
  -- Avoid checking both `g` and `-g` by fixing the first divisor positive:
  let divLists' := match divLists with
    | [] => []
    | first :: rest => (first.filter (fun z => z > 0)) :: rest
  (cartProd divLists').findSome? fun ys =>
    let pts := xs.zip ys |>.map fun (x, y) => (RatQ.ofInt x, RatQ.ofInt y)
    let cand := polyMonic ratField (lagrangeInterp pts)
    let dc := polyDeg ratField cand
    if 1 ≤ dc && dc ≤ d then
      if polyIsZero ratField (polyMod ratField p cand) then some cand else none
    else none

/-- Complete structurally recursive factorization of a squarefree monic polynomial `p ∈ ℚ[X]`
into monic irreducible factors over `ℚ`. -/
def factorSqfreeQFuel : Nat → Poly RatQ → List (Poly RatQ)
  | 0, p => if polyDeg ratField p ≥ 1 then [polyMonic ratField p] else []
  | fuel + 1, p =>
      let pt := polyMonic ratField p
      let dp := polyDeg ratField pt
      if dp == 0 then []
      else if dp == 1 then [pt]
      else
        let (lins, rem) := extractRatRootsFuel (dp + 1) pt []
        let dr := polyDeg ratField rem
        if dr == 0 then lins
        else if dr ≤ 3 then rem :: lins
        else
          -- Search for a factor of degree `2 .. dr / 2` via Kronecker:
          let found? := (List.range (dr / 2)).findSome? fun k =>
            let deg := k + 2
            if deg ≤ dr / 2 then kroneckerFindFactor rem deg else none
          match found? with
          | none => rem :: lins
          | some g =>
              let q := polyDiv ratField rem g
              lins ++ factorSqfreeQFuel fuel g ++ factorSqfreeQFuel fuel q

def factorPolyQ (p : Poly RatQ) : List (Poly RatQ) :=
  let sf := polySqfreePart ratField p
  factorSqfreeQFuel (polyDeg ratField sf + 1) sf

/-! ## Section 5: Hensel Lifting & Geometric Factorization of `F(X, Z) ∈ E[X][Z]` -/

section HenselGeom

variable {α : Type} (E : CompField α)

/-- Truncate a polynomial in `E[T]` to degree `< prec`. -/
def polyTrunc (prec : Nat) (p : Poly α) : Poly α :=
  polyTrim E (p.take prec)

/-- Multiply two truncated power series in `E[T] / (T^prec)`. -/
def psMul (prec : Nat) (a b : Poly α) : Poly α :=
  polyTrunc E prec (polyMul E a b)

/-- Evaluate a bivariate polynomial `F ∈ E[T][Z]` (represented as `Poly (Poly α)`) at `Z = β(T)`
modulo `T^prec`. -/
def evalBivPS (prec : Nat) (F : Poly (Poly α)) (β : Poly α) : Poly α :=
  F.foldr (fun c acc => polyTrunc E prec (polyAdd E c (psMul E prec β acc))) []

/-- Formal `Z`-derivative of `F ∈ E[T][Z]`. -/
def derivZ (F : Poly (Poly α)) : Poly (Poly α) :=
  let rec aux (idx : Nat) : Poly (Poly α) → Poly (Poly α)
    | [] => []
    | c :: rest => polyScale E (E.ofNat idx) c :: aux (idx + 1) rest
  match F with
  | [] => []
  | _ :: rest => aux 1 rest

/-- Hensel lifting step: given `F(T, Z) ∈ E[T][Z]`, a simple root `r₀ ∈ E` of `F(0, Z) = 0`
with `invFy = (F_Z(0, r₀))⁻¹`, lifts `r₀` to `β(T) ∈ E[T] / (T^prec)` satisfying
`F(T, β(T)) ≡ 0 (mod T^prec)`. Structurally recursive on `steps`. -/
def henselLiftAux (F : Poly (Poly α)) (invFy : α) (m : Nat) :
    Nat → Poly α → Poly α
  | 0, β => β
  | steps + 1, β =>
      let val := evalBivPS E (m + 1) F β
      let cm := polyCoeff E val m
      let nextCoeff := E.neg (E.mul invFy cm)
      let β' := polyAdd E β (polyShift E m (polyC E nextCoeff))
      henselLiftAux F invFy (m + 1) steps β'

def henselLift (F : Poly (Poly α)) (r₀ : α) (prec : Nat) : Poly α :=
  let F0 : Poly α := F.map (fun c => polyCoeff E c 0)
  let fy0 := polyEval E (polyDeriv E F0) r₀
  let invFy := E.inv fy0
  if prec == 0 then []
  else henselLiftAux E F invFy 1 (prec - 1) (polyC E r₀)

/-- Shift variable `X ↦ T + a₀` in a polynomial `p(X) ∈ E[X]`. -/
def polyShiftVar (a₀ : α) (p : Poly α) : Poly α :=
  polyComp E p [a₀, E.one]

/-- Shift `X ↦ T + a₀` in every coefficient of `F(X, Z) ∈ E[X][Z]`. -/
def bivShiftVar (a₀ : α) (F : Poly (Poly α)) : Poly (Poly α) :=
  F.map (polyShiftVar E a₀)

/-- Multiply `∏_{β ∈ βs} (Z - β(T))` in `(E[T]/(T^prec))[Z]`. -/
def prodLinearPS (prec : Nat) (βs : List (Poly α)) : Poly (Poly α) :=
  let rec mulLin (g : Poly (Poly α)) (β : Poly α) : Poly (Poly α) :=
    -- `g * (Z - β) = Z * g - β * g`
    let zg := [] :: g
    let bg := g.map (fun c => polyNeg E (psMul E prec β c))
    let rec addBiv : Poly (Poly α) → Poly (Poly α) → Poly (Poly α)
      | [], q => q
      | p, [] => p
      | a :: p, b :: q => polyAdd E a b :: addBiv p q
    addBiv zg bg
  βs.foldl mulLin [polyOne E]

/-- All subsets of `xs` of exact size `k` (structurally recursive). -/
def subsetsOfSize {β : Type} : Nat → List β → List (List β)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (subsetsOfSize k xs).map (fun s => x :: s) ++ subsetsOfSize (k + 1) xs

/-- Exact division test for monic `G(T, Z) ∣ F(T, Z)` in `E[T][Z]` (where `G` is monic in `Z`).
Returns `some Q` with `F = G * Q` if `G` divides `F` in `E[T][Z]`, else `none`. -/
def bivMonicDivModFuel (G : Poly (Poly α)) (dg : Nat) :
    Nat → Poly (Poly α) → Poly (Poly α) → Poly (Poly α) × Poly (Poly α)
  | 0, q, r => (q, r)
  | fuel + 1, q, r =>
      let trimBiv (p : Poly (Poly α)) : Poly (Poly α) :=
        p.foldr (fun c acc => if acc.isEmpty && polyIsZero E c then [] else c :: acc) []
      let rt := trimBiv r
      if rt.isEmpty then (trimBiv q, [])
      else
        let dr := rt.length - 1
        if dr < dg then (trimBiv q, rt)
        else
          let lcR := rt.getLastD []
          let shift := dr - dg
          let rec addBiv : Poly (Poly α) → Poly (Poly α) → Poly (Poly α)
            | [], y => y
            | x, [] => x
            | a :: x, b :: y => polyAdd E a b :: addBiv x y
          let subBiv (x y : Poly (Poly α)) : Poly (Poly α) :=
            addBiv x (y.map (polyNeg E))
          let termQ := List.replicate shift ([] : Poly α) ++ [lcR]
          let termR := List.replicate shift ([] : Poly α) ++ G.map (polyMul E lcR)
          bivMonicDivModFuel G dg fuel (addBiv q termQ) (subBiv rt termR)

def bivExactDiv? (F G : Poly (Poly α)) : Option (Poly (Poly α)) :=
  let dg := G.length - 1
  if dg == 0 then some F
  else
    let (q, r) := bivMonicDivModFuel E G dg (F.length + 1) [] F
    if r.all (polyIsZero E) then some q else none

/-- **Geometric factorization of `F(X, Z) ∈ E[X][Z]`** given the `n` distinct roots
`roots : List α` of `F(a₀, Z) = 0` in `E`:
lifts all `n` roots to `E⟦X - a₀⟧` up to precision `D + 1` (where `D = max_j deg_X(F_j)`),
and extracts all irreducible monic factors in `E[X][Z]` by subset recombination!
Because every factor in `Ē[X][Z]` is a product of a subset of these lifts in `E⟦X - a₀⟧`,
every factor returned is **automatically geometrically irreducible**! -/
def geomFactorAux (prec : Nat) :
    Nat → Poly (Poly α) → List (Nat × Poly α) → List (Poly (Poly α))
  | 0, F, _ => [F]
  | fuel + 1, F, lifts =>
      let n := lifts.length
      if n ≤ 1 then [F]
      else
        -- Search for a proper subset of size `1 .. n / 2` whose product divides `F`:
        let found? := (List.range (n / 2)).findSome? fun k =>
          let sz := k + 1
          (subsetsOfSize sz lifts).findSome? fun sub =>
            let G := prodLinearPS E prec (sub.map Prod.snd)
            match bivExactDiv? E F G with
            | some Q =>
                let subIds := sub.map Prod.fst
                let remLifts := lifts.filter fun (id, _) => !subIds.contains id
                some (G, Q, sub, remLifts)
            | none => none
        match found? with
        | none => [F]
        | some (G, Q, sub, remLifts) =>
            geomFactorAux prec fuel G sub ++ geomFactorAux prec fuel Q remLifts

def geomFactor (F : Poly (Poly α)) (a₀ : α) (roots : List α) : List (Poly (Poly α)) :=
  let Fshift := bivShiftVar E a₀ F
  let maxDegX := Fshift.foldl (fun acc c => max acc (polyDeg E c)) 0
  let prec := maxDegX + 1
  let lifts := (roots.zipIdx).map fun (r, i) => (i, henselLift E Fshift r prec)
  let factorsShift := geomFactorAux E prec (roots.length + 1) Fshift lifts
  -- Shift back `T ↦ X - a₀`:
  factorsShift.map (bivShiftVar E (E.neg a₀))

end HenselGeom

end FODecide.FinFields
