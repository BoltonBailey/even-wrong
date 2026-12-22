/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Asymptotic rate–distance tradeoff for binary codes and Shannon capacity of `C₇`

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

Entry #111 of [Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems),
listed there without a Lean statement.

Two central open problems in coding theory and zero-error information theory:

1. **Asymptotic rate–distance tradeoff for binary codes:** what is the largest asymptotic rate
   `R(δ) = limsup_{n → ∞} (log₂ A₂(n, ⌈δ n⌉)) / n` of a binary code with relative minimum Hamming
   distance `δ ∈ (0, 1/2)`? The Gilbert–Varshamov lower bound `1 - H₂(δ)` has stood since the 1950s
   against the McEliece–Rodemich–Rumsey–Welch (MRRW) linear-programming upper bound, and whether
   `R(δ) = 1 - H₂(δ)` or strictly exceeds it is open.
2. **Shannon capacity of `C₇`:** Lovász determined `Θ(C₅) = √5` via the Lovász theta function,
   which gives `Θ(C₇) ≤ 7 cos(π/7) / (1 + cos(π/7)) ≈ 3.3177`. The best lower bound is
   `367^{1/5} ≈ 3.2578` (Polak–Schrijver), and the exact value of `Θ(C₇)` is open.
-/

@[expose] public section

namespace CodingAndCapacity

open SimpleGraph Filter

/-! ## Shannon capacity of graphs -/

/-- The `k`-fold strong graph product `G^{⊠k}` on `Fin k → V`: distinct tuples are adjacent when in
every coordinate they are either equal or adjacent in `G`. -/
def strongPow {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj u v := u ≠ v ∧ ∀ i, u i = v i ∨ G.Adj (u i) (v i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm (G.symm.symm _ _)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The *independence number* `α(G)` of a finite graph: the largest cardinality of an independent
set (a set of pairwise non-adjacent vertices). -/
noncomputable def independenceNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ s : Finset V, s.card = m ∧ ∀ u ∈ s, ∀ v ∈ s, ¬G.Adj u v}

/-- The *Shannon capacity* `Θ(G) = sup_{k ≥ 1} α(G^{⊠k})^{1/k}`. By Fekete's supermultiplicativity
lemma this supremum equals the limit as `k → ∞`. -/
noncomputable def shannonCapacity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ+, (independenceNumber (strongPow G k) : ℝ) ^ (1 / (k : ℝ))

/-- The cycle graph `C_n` on `Fin n` (for `n ≥ 3`). -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The Lovász theta upper bound for the odd cycle `C_n`: `n cos(π/n) / (1 + cos(π/n))`. -/
noncomputable def lovaszThetaCycle (n : ℕ) : ℝ :=
  (n : ℝ) * Real.cos (Real.pi / n) / (1 + Real.cos (Real.pi / n))

/-! ## Binary codes and the rate–distance tradeoff -/

/-- `A₂(n, d)`: the maximum cardinality of a binary code of block length `n` with pairwise Hamming
distance at least `d`. -/
noncomputable def maxCodeSize (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (Fin n → Bool),
    C.card = m ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y}

/-- The binary entropy function `H₂(δ) = -δ log₂ δ - (1 - δ) log₂ (1 - δ)`. -/
noncomputable def binaryEntropy (δ : ℝ) : ℝ :=
  -(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))

/-- The asymptotic maximum rate `R(δ) = limsup_{n → ∞} (log₂ A₂(n, ⌈δ n⌉)) / n` of binary codes
with relative minimum distance `δ`. -/
noncomputable def asymptoticRate (δ : ℝ) : ℝ :=
  limsup (fun n : ℕ => Real.logb 2 (maxCodeSize n ⌈δ * n⌉₊) / (n : ℝ)) atTop

/-! ## Challenges — Shannon capacity -/

/-- **Lovász's theorem** (1979): the Shannon capacity of the `5`-cycle is `√5`. -/
theorem shannonCapacity_C5 : shannonCapacity (cycleGraph 5) = Real.sqrt 5 := by
  sorry

/-- **Does `Θ(C₇)` strictly fall below the Lovász theta bound?** One half of the open question on
the Shannon capacity of `C₇`. -/
theorem shannonCapacity_C7_lt_lovasz :
    shannonCapacity (cycleGraph 7) < lovaszThetaCycle 7 := by
  sorry

/-- **Does `Θ(C₇)` equal the Lovász theta bound?** The "even wrong" companion to
`CodingAndCapacity.shannonCapacity_C7_lt_lovasz`. -/
theorem shannonCapacity_C7_eq_lovasz :
    shannonCapacity (cycleGraph 7) = lovaszThetaCycle 7 := by
  sorry

/-- Lovász's upper bound for `C₇`: `Θ(C₇) ≤ 7 cos(π/7) / (1 + cos(π/7))`. This is known. -/
theorem shannonCapacity_C7_le_lovasz :
    shannonCapacity (cycleGraph 7) ≤ lovaszThetaCycle 7 := by
  sorry

/-- Elementary lower bound from the strong square `α(C₇^{⊠2}) = 10`: `√10 ≤ Θ(C₇)`. -/
theorem sqrt_ten_le_shannonCapacity_C7 :
    Real.sqrt 10 ≤ shannonCapacity (cycleGraph 7) := by
  sorry

/-- Polak–Schrijver lower bound (2019): `367^{1/5} ≤ Θ(C₇)`. -/
theorem polak_schrijver_C7 :
    (367 : ℝ) ^ (1 / 5 : ℝ) ≤ shannonCapacity (cycleGraph 7) := by
  sorry

/-! ## Challenges — Binary rate–distance tradeoff -/

/-- **Is the Gilbert–Varshamov bound asymptotically tight for all `δ ∈ (0, 1/2)`?** -/
theorem gv_is_tight :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → asymptoticRate δ = 1 - binaryEntropy δ := by
  sorry

/-- **Can binary codes beat the Gilbert–Varshamov bound at some relative distance `δ ∈ (0, 1/2)`?**
The "even wrong" companion to `CodingAndCapacity.gv_is_tight`. -/
theorem exists_beat_gv :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 1 - binaryEntropy δ < asymptoticRate δ := by
  sorry

/-- **Gilbert–Varshamov lower bound** (known): `1 - H₂(δ) ≤ R(δ)` for all `δ ∈ (0, 1/2)`. -/
theorem gilbert_varshamov (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    1 - binaryEntropy δ ≤ asymptoticRate δ := by
  sorry

/-- **Plotkin bound** (known): for relative distance `δ ≥ 1/2`, the asymptotic rate vanishes. -/
theorem plotkin_bound (δ : ℝ) (hδ : 1 / 2 ≤ δ) : asymptoticRate δ = 0 := by
  sorry

end CodingAndCapacity
