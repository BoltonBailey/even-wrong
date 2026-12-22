/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Valiant's hypothesis (`VP ≠ VNP`)

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

Entry #78 of [Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems),
listed there without a Lean statement.

Valiant's hypothesis is the algebraic analogue of `P ≠ NP`: the permanent polynomial family
`perm_n(X) = ∑_{σ ∈ S_n} ∏_i X_{i, σ(i)}` cannot be computed by polynomial-size algebraic circuits
(whereas the determinant `det_n(X)` can). Because `perm_n` is `VNP`-complete over fields of
characteristic `≠ 2`, `VP ≠ VNP` over `ℚ` is equivalent to the super-polynomial algebraic circuit
complexity of the permanent.

We model algebraic circuits directly as straight-line programs over `MvPolynomial (Fin n × Fin n) ℚ`
so the statements are completely self-contained.
-/

@[expose] public section

namespace ValiantVPVNP

open MvPolynomial

/-- A single gate in an algebraic straight-line program with `n` input variables over `ℚ`, where
gate indices refer to previously computed gates (clamped modulo the current step count if out of
range). -/
inductive Gate (n : ℕ) where
  /-- Constant rational gate. -/
  | const (c : ℚ) : Gate n
  /-- Input variable gate. -/
  | var (i : Fin n) : Gate n
  /-- Addition of two earlier gates. -/
  | add (j k : ℕ) : Gate n
  /-- Multiplication of two earlier gates. -/
  | mul (j k : ℕ) : Gate n

/-- Evaluate a straight-line program (list of gates) to the list of polynomials computed at each
gate, in reverse chronological order (head is the output of the last gate). Out-of-range wire
indices evaluate to `0`. -/
noncomputable def evalTrace {n : ℕ} : List (Gate n) → List (MvPolynomial (Fin n) ℚ)
  | [] => []
  | g :: gs =>
      let prev := evalTrace gs
      let val : MvPolynomial (Fin n) ℚ :=
        match g with
        | .const c => C c
        | .var i => X i
        | .add j k => prev.getD j 0 + prev.getD k 0
        | .mul j k => prev.getD j 0 * prev.getD k 0
      val :: prev

/-- The polynomial computed by a straight-line program (the output of its final gate, or `0` for
the empty program). -/
noncomputable def evalCircuit {n : ℕ} (prog : List (Gate n)) : MvPolynomial (Fin n) ℚ :=
  (evalTrace prog).headD 0

/-- The algebraic circuit complexity of a polynomial `p`: the minimum number of gates in a
straight-line program computing `p`. -/
noncomputable def circuitComplexity {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : ℕ :=
  sInf {s : ℕ | ∃ prog : List (Gate n), prog.length = s ∧ evalCircuit prog = p}

/-- The `n × n` *permanent* polynomial over `ℚ`, viewed as a polynomial in `n * n` variables. -/
noncomputable def permanent (n : ℕ) : MvPolynomial (Fin (n * n)) ℚ :=
  ∑ σ : Equiv.Perm (Fin n),
    ∏ i : Fin n, X (⟨i.1 * n + (σ i).1, by
      have hi : i.1 < n := i.2
      have hs : (σ i).1 < n := (σ i).2
      nlinarith⟩ : Fin (n * n))

/-- The `n × n` *determinant* polynomial over `ℚ`, viewed as a polynomial in `n * n` variables. -/
noncomputable def determinant (n : ℕ) : MvPolynomial (Fin (n * n)) ℚ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℚ) • ∏ i : Fin n, X (⟨i.1 * n + (σ i).1, by
      have hi : i.1 < n := i.2
      have hs : (σ i).1 < n := (σ i).2
      nlinarith⟩ : Fin (n * n))

/-! ## Challenges -/

/-- **Valiant's hypothesis (`VP ≠ VNP` over `ℚ`).** The permanent family has no polynomial-size
algebraic circuits. -/
theorem vp_ne_vnp :
    ¬∃ (c C : ℕ), ∀ n : ℕ, circuitComplexity (permanent n) ≤ C * (n + 1) ^ c := by
  sorry

/-- The "even wrong" companion (`VP = VNP` over `ℚ`): the permanent has polynomial-size algebraic
circuits. -/
theorem vp_eq_vnp :
    ∃ (c C : ℕ), ∀ n : ℕ, circuitComplexity (permanent n) ≤ C * (n + 1) ^ c := by
  sorry

/-- **The determinant is in `VP`** (Berkowitz / Csanky / Samuelson): the determinant family has
polynomial-size algebraic circuits. This is known, and shows the contrast with the permanent. -/
theorem determinant_in_vp :
    ∃ (c C : ℕ), ∀ n : ℕ, circuitComplexity (determinant n) ≤ C * (n + 1) ^ c := by
  sorry

/-- **Ryser's formula** gives an `O(n² · 2^n)` algebraic circuit for the permanent (improving the
naive `n!`-term expansion). -/
theorem ryser_upper_bound :
    ∃ C : ℕ, ∀ n : ℕ, circuitComplexity (permanent n) ≤ C * (n + 1) ^ 2 * 2 ^ n := by
  sorry

/-- Every polynomial is computed by some straight-line program, so the `sInf` defining
`circuitComplexity` is never taken over the empty set. -/
theorem exists_circuit {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    ∃ prog : List (Gate n), evalCircuit prog = p := by
  sorry

/-- Sanity check: the `2 × 2` permanent `x₀ x₃ + x₁ x₂` has circuit complexity at most `7` (four
variable gates, two multiplications, one addition). -/
theorem circuitComplexity_permanent_two_le : circuitComplexity (permanent 2) ≤ 7 := by
  sorry

end ValiantVPVNP
