/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

/-!
# Computable finite field arithmetic and formula evaluator

Pure-`Init`, structurally recursive implementation of finite field arithmetic `𝔽_p[X] / (f(X))`,
irreducibility testing over `𝔽_p`, enumeration of prime powers, and evaluation of first-order
ring formulas over any finite field `𝔽_{p^k}`.

Every function in this file is structurally recursive (no `WellFounded.fix`, no `Classical`,
no `Mathlib` imports) so that `decide +kernel` reduces it cleanly.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Ring syntax (de Bruijn indexed) -/

/-- First-order terms in the language of rings `(0, 1, +, *, -)`. -/
inductive RingTerm where
  | var (idx : Nat)
  | zero
  | one
  | add (t₁ t₂ : RingTerm)
  | mul (t₁ t₂ : RingTerm)
  | neg (t : RingTerm)
  deriving Repr, DecidableEq, BEq

/-- First-order formulas in the language of rings. -/
inductive RingForm where
  | bot
  | top
  | eq (t₁ t₂ : RingTerm)
  | not (φ : RingForm)
  | and (φ ψ : RingForm)
  | or (φ ψ : RingForm)
  | ex (φ : RingForm)
  | all (φ : RingForm)
  deriving Repr, DecidableEq, BEq

/-! ## Basic number-theoretic helpers (structurally recursive) -/

/-- Modular exponentiation `a ^ e % m` using explicit binary fuel. -/
def powModFuel (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        powModFuel m fuel ((base * base) % m) (exp / 2) acc'

/-- `a ^ e % m` for `m > 0`. Structurally recursive via `e + 1` fuel. -/
def powMod (a e m : Nat) : Nat :=
  if m ≤ 1 then 0 else powModFuel m (e + 1) (a % m) e 1

/-- Extended Euclidean algorithm on `Nat`? For prime `p`, `a^(p-2) % p` is `a⁻¹` by Fermat! -/
def fpInv (p a : Nat) : Nat :=
  if a % p == 0 then 0 else powMod a (p - 2) p

/-- Primality test by trial division (structurally recursive). -/
def hasDivisorFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
      if d * d > n then false
      else if n % d == 0 then true
      else hasDivisorFrom n fuel (d + 1)

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else !hasDivisorFrom n n 2

/-- Check if `n = p ^ k` for some prime `p` and `k ≥ 1`, returning `some (p, k)`. -/
def primePowerAux (n : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, p =>
      if p > n then none
      else if isPrimeBool p && n % p == 0 then
        -- Divide out all factors of `p`.
        let rec divOut : Nat → Nat → Nat → Option (Nat × Nat)
          | 0, _, _ => none
          | f + 1, m, k =>
              if m == 1 then some (p, k)
              else if m % p == 0 then divOut f (m / p) (k + 1)
              else none
        divOut n n 0
      else primePowerAux n fuel (p + 1)

def primePower? (n : Nat) : Option (Nat × Nat) :=
  if n < 2 then none else primePowerAux n n 2

/-! ## Univariate polynomials over `𝔽_p` -/

/-- A polynomial over `𝔽_p`, stored as little-endian coefficients in `0 .. p-1`. -/
abbrev FpPoly := List Nat

/-- Strip trailing zero coefficients. -/
def fpTrim : FpPoly → FpPoly
  | [] => []
  | a :: as =>
      let as' := fpTrim as
      if as'.isEmpty && a == 0 then [] else a :: as'

/-- Reduce all coefficients mod `p` and strip trailing zeros. -/
def fpNorm (p : Nat) (f : FpPoly) : FpPoly :=
  fpTrim (f.map (· % p))

/-- Degree of a normalized polynomial (0 for the zero polynomial). -/
def fpDeg (f : FpPoly) : Nat :=
  match f with
  | [] => 0
  | _ :: as => as.length

/-- Leading coefficient of a normalized polynomial (0 for `[]`). -/
def fpLead : FpPoly → Nat
  | [] => 0
  | [a] => a
  | _ :: as => fpLead as

/-- Addition of polynomials over `𝔽_p`. -/
def fpAddRaw (p : Nat) : FpPoly → FpPoly → FpPoly
  | [], g => g
  | f, [] => f
  | a :: as, b :: bs => ((a + b) % p) :: fpAddRaw p as bs

def fpAdd (p : Nat) (f g : FpPoly) : FpPoly :=
  fpTrim (fpAddRaw p f g)

/-- Negation of a polynomial over `𝔽_p`. -/
def fpNeg (p : Nat) (f : FpPoly) : FpPoly :=
  fpTrim (f.map fun a => (p - a % p) % p)

/-- Subtraction of polynomials over `𝔽_p`. -/
def fpSub (p : Nat) (f g : FpPoly) : FpPoly :=
  fpAdd p f (fpNeg p g)

/-- Scalar multiplication by `c ∈ 𝔽_p`. -/
def fpScale (p c : Nat) (f : FpPoly) : FpPoly :=
  if c % p == 0 then [] else fpTrim (f.map fun a => (c * a) % p)

/-- Multiplication by `X^k`. -/
def fpShift (k : Nat) (f : FpPoly) : FpPoly :=
  if f.isEmpty then [] else List.replicate k 0 ++ f

/-- Multiplication of polynomials over `𝔽_p`. -/
def fpMulAux (p : Nat) : FpPoly → FpPoly → FpPoly
  | [], _ => []
  | a :: as, g =>
      let head := fpScale p a g
      let tail := fpShift 1 (fpMulAux p as g)
      fpAdd p head tail

def fpMul (p : Nat) (f g : FpPoly) : FpPoly :=
  fpMulAux p f g

/-- Make a nonzero polynomial monic over `𝔽_p`. -/
def fpMonic (p : Nat) (f : FpPoly) : FpPoly :=
  let f' := fpNorm p f
  match f' with
  | [] => []
  | _ => fpScale p (fpInv p (fpLead f')) f'

/-- Remainder `a % b` over `𝔽_p` (assuming `b` is nonzero normalized).
Structurally recursive on `fuel = a.length`. -/
def fpModFuel (p : Nat) (b : FpPoly) : Nat → FpPoly → FpPoly
  | 0, a => a
  | fuel + 1, a =>
      if a.length < b.length then a
      else
        let shift := a.length - b.length
        let factor := (fpLead a * fpInv p (fpLead b)) % p
        let sub := fpShift shift (fpScale p factor b)
        fpModFuel p b fuel (fpSub p a sub)

def fpMod (p : Nat) (a b : FpPoly) : FpPoly :=
  let a' := fpNorm p a
  let b' := fpNorm p b
  if b'.isEmpty then a' else fpModFuel p b' a'.length a'

/-- Euclidean GCD over `𝔽_p`, returned monic. Structurally recursive on `fuel`. -/
def fpGcdFuel (p : Nat) : Nat → FpPoly → FpPoly → FpPoly
  | 0, a, _ => fpMonic p a
  | fuel + 1, a, b =>
      if b.isEmpty then fpMonic p a
      else fpGcdFuel p fuel b (fpMod p a b)

def fpGcd (p : Nat) (a b : FpPoly) : FpPoly :=
  let a' := fpNorm p a
  let b' := fpNorm p b
  fpGcdFuel p (a'.length + b'.length + 1) a' b'

/-- Modular polynomial exponentiation `a ^ e mod m` over `𝔽_p` (binary, structurally recursive). -/
def fpPowModFuel (p : Nat) (m : FpPoly) : Nat → FpPoly → Nat → FpPoly → FpPoly
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then fpMod p (fpMul p acc base) m else acc
        let base' := fpMod p (fpMul p base base) m
        fpPowModFuel p m fuel base' (exp / 2) acc'

def fpPowMod (p : Nat) (a : FpPoly) (e : Nat) (m : FpPoly) : FpPoly :=
  fpPowModFuel p m (e + 1) (fpMod p a m) e (fpMod p [1] m)

/-- Compute `X ^ (p ^ r) mod m` by iterating `g ↦ g ^ p mod m` `r` times. -/
def fpXpowPpowMod (p : Nat) (m : FpPoly) : Nat → FpPoly → FpPoly
  | 0, cur => cur
  | r + 1, cur => fpXpowPpowMod p m r (fpPowMod p cur p m)

/-- Test whether a monic polynomial `f` of degree `d ≥ 1` is irreducible over `𝔽_p`:
`f` is irreducible iff `f ∣ X^{p^d} - X`? No: even simpler, `f` is irreducible of degree `d` iff
for every `1 ≤ r ≤ d / 2`, `gcd(f, X^{p^r} - X) = 1`!
(Because any proper factor of `f` has some irreducible factor `g` of degree `r ≤ d / 2`,
and `g ∣ X^{p^r} - X` since every element of `𝔽_{p^r}` satisfies `x^{p^r} = x`!) -/
def checkNoSmallFactor (p : Nat) (f : FpPoly) : Nat → Nat → FpPoly → Bool
  | 0, _, _ => true
  | steps + 1, _, cur =>
      -- `cur` holds `X^(p^r) mod f`; advance to `X^(p^(r+1)) mod f`
      let next := fpPowMod p cur p f
      let diff := fpSub p next (fpMod p [0, 1] f)
      let g := fpGcd p f diff
      if g == [1] then checkNoSmallFactor p f steps 0 next
      else false

def isIrredFp (p : Nat) (f : FpPoly) : Bool :=
  let f' := fpNorm p f
  if f'.length < 2 then false
  else if fpLead f' != 1 then false
  else
    let d := fpDeg f'
    let xMod := fpMod p [0, 1] f'
    checkNoSmallFactor p f' (d / 2) 0 xMod

/-! ## Enumerating elements and irreducible polynomials of `𝔽_{p^k}` -/

/-- All polynomials of length `≤ k` over `𝔽_p` (i.e. all `p^k` elements of `𝔽_p[X]/(f)`),
represented as normalized `FpPoly`s. -/
def allPolysBelow (p : Nat) : Nat → List FpPoly
  | 0 => [[]]
  | k + 1 =>
      let rest := allPolysBelow p k
      (List.range p).flatMap fun c =>
        rest.map fun g => fpTrim (c :: g)

/-- All monic polynomials of exact degree `k` over `𝔽_p`. -/
def allMonicDeg (p k : Nat) : List FpPoly :=
  let lower := allPolysBelow p k
  lower.map fun g =>
    let pad := g ++ List.replicate (k - g.length) 0
    pad ++ [1]

/-- Find the first monic irreducible polynomial of degree `k` over `𝔽_p`. -/
def findIrredFp (p k : Nat) : Option FpPoly :=
  (allMonicDeg p k).find? (isIrredFp p)

/-! ## Evaluating `RingTerm` and `RingForm` in `𝔽_p[X] / (modPoly)` -/

/-- Evaluate a `RingTerm` in `𝔽_p[X] / (modPoly)`. -/
def evalRingTerm (p : Nat) (modPoly : FpPoly) (env : List FpPoly) : RingTerm → FpPoly
  | .var i => env.getD i []
  | .zero => []
  | .one => fpMod p [1] modPoly
  | .add t₁ t₂ => fpAdd p (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂)
  | .mul t₁ t₂ =>
      fpMod p (fpMul p (evalRingTerm p modPoly env t₁) (evalRingTerm p modPoly env t₂)) modPoly
  | .neg t => fpNeg p (evalRingTerm p modPoly env t)

/-- Evaluate a `RingForm` in `𝔽_p[X] / (modPoly)` using precomputed element list `elems`. -/
def evalRingForm (p : Nat) (modPoly : FpPoly) (elems : List FpPoly)
    (env : List FpPoly) : RingForm → Bool
  | .bot => false
  | .top => true
  | .eq t₁ t₂ => evalRingTerm p modPoly env t₁ == evalRingTerm p modPoly env t₂
  | .not φ => !evalRingForm p modPoly elems env φ
  | .and φ ψ => evalRingForm p modPoly elems env φ && evalRingForm p modPoly elems env ψ
  | .or φ ψ => evalRingForm p modPoly elems env φ || evalRingForm p modPoly elems env ψ
  | .ex φ => elems.any fun a => evalRingForm p modPoly elems (a :: env) φ
  | .all φ => elems.all fun a => evalRingForm p modPoly elems (a :: env) φ

/-- Evaluate a sentence `φ` in `𝔽_{p^k}` (assuming `p` is prime and `k ≥ 1`). -/
def checkFinField (p k : Nat) (φ : RingForm) : Bool :=
  match findIrredFp p k with
  | none => false
  | some modPoly =>
      let elems := allPolysBelow p k
      evalRingForm p modPoly elems [] φ

/-- Check whether `φ` holds in every finite field of cardinality `≤ bound`. -/
def checkAllFinFieldsUpTo (bound : Nat) (φ : RingForm) : Bool :=
  (List.range (bound + 1)).all fun q =>
    match primePower? q with
    | none => true
    | some (p, k) => checkFinField p k φ

end FODecide.FinFields
