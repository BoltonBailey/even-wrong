/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Hilbert's tenth problem over `ℚ`

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

Entry #25 of [Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems),
listed there without a Lean statement.

Hilbert's tenth problem asked for an algorithm deciding whether an integer multivariate polynomial
equation has a solution in `ℤ`. Matiyasevich, building on Davis, Putnam and Robinson (MRDP, 1970),
proved no such algorithm exists over `ℤ`. The rational analogue — whether there is an algorithm
deciding if an integer polynomial has a solution in `ℚ` — has been a major open problem in
number theory and computability.

We represent an integer multivariate polynomial as a `List (ℤ × List ℕ)` (a sum of monomials, each
given by its integer coefficient and exponent vector), which directly carries Mathlib's
`Primcodable` instance so `ComputablePred` and `REPred` apply without custom encoding boilerplate.
-/

@[expose] public section

namespace HilbertTenthQ

/-- A concrete representation of a multivariate polynomial over `ℤ`: a list of terms `(c, es)`,
where `c : ℤ` is the coefficient and `es[i]` is the exponent of variable `i`. -/
abbrev IntPoly := List (ℤ × List ℕ)

/-- Evaluate an `IntPoly` at a rational assignment `x : ℕ → ℚ`. -/
def evalRat (p : IntPoly) (x : ℕ → ℚ) : ℚ :=
  (p.map fun t => (t.1 : ℚ) * (t.2.zipIdx.map fun e => (x e.2) ^ e.1).prod).sum

/-- Evaluate an `IntPoly` at an integer assignment `x : ℕ → ℤ`. -/
def evalInt (p : IntPoly) (x : ℕ → ℤ) : ℤ :=
  (p.map fun t => t.1 * (t.2.zipIdx.map fun e => (x e.2) ^ e.1).prod).sum

/-- `p` has a rational root. -/
def HasRatRoot (p : IntPoly) : Prop :=
  ∃ x : ℕ → ℚ, evalRat p x = 0

/-- `p` has an integer root. -/
def HasIntRoot (p : IntPoly) : Prop :=
  ∃ x : ℕ → ℤ, evalInt p x = 0

/-! ## Challenges -/

/-- **Hilbert's tenth problem over `ℚ` (negative / expected answer):** there is no algorithm
deciding whether an integer polynomial has a rational root. -/
theorem hilbert10_rat_undecidable : ¬ComputablePred HasRatRoot := by
  sorry

/-- **Hilbert's tenth problem over `ℚ` (positive / "even wrong" companion):** there is a decision
procedure for rational roots of integer polynomials. -/
theorem hilbert10_rat_decidable : ComputablePred HasRatRoot := by
  sorry

/-- **MRDP theorem** (Matiyasevich–Robinson–Davis–Putnam, 1970): Hilbert's tenth problem over `ℤ`
is undecidable. This is known, and validates the polynomial representation and computability model.
-/
theorem mrdp : ¬ComputablePred HasIntRoot := by
  sorry

/-- `HasRatRoot` is computably enumerable (`REPred`): one can dovetail over all finite rational
tuples and check whether `evalRat p x = 0`. -/
theorem rePred_hasRatRoot : REPred HasRatRoot := by
  sorry

/-- Every integer root is in particular a rational root (sanity check linking `evalInt` and
`evalRat`). -/
theorem hasRatRoot_of_hasIntRoot {p : IntPoly} (h : HasIntRoot p) : HasRatRoot p := by
  sorry

/-- A nonzero univariate linear equation `a * x + b = 0` always has a rational root (sanity check
on `evalRat`). -/
theorem hasRatRoot_linear (a b : ℤ) (ha : a ≠ 0) : HasRatRoot [(a, [1]), (b, [])] := by
  sorry

end HilbertTenthQ
