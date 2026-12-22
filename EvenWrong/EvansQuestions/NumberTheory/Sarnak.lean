/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Sarnak's conjecture

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

The Sarnak half of Entry #22 ("Chowla & Sarnak conjectures") of
[Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems) (Chowla's
conjecture itself is already in `formal-conjectures` as `ChowlaLiouvilleConjecture`).

Sarnak conjectured that the Möbius function `μ` is asymptotically orthogonal to every
*deterministic* sequence, meaning one produced by sampling a continuous observable along an orbit
of a topological dynamical system of zero entropy. Chowla's conjecture is known to imply Sarnak's
conjecture (Sarnak; Tao).
-/

@[expose] public section

namespace Sarnak

open Filter Topology

/-- The Liouville function `λ n = (-1) ^ Ω n`, where `Ω n` counts prime factors with multiplicity.
Included here to state the implication from Chowla's conjecture to Sarnak's conjecture. -/
def liouville (n : ℕ) : ℤ :=
  (-1) ^ ArithmeticFunction.cardFactors n

/-- The `k`-point correlation average of the Liouville function along the shifts `h`, up to `N`. -/
noncomputable def correlation {k : ℕ} (h : Fin k → ℕ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, ∏ i, (liouville (n + h i) : ℝ)) / N

/-- A sequence `a : ℕ → ℝ` is *deterministic* if it arises as `a n = f (T^[n] x)` for a continuous
observable `f` on a compact metric space carrying a zero-entropy continuous self-map `T`. -/
def IsDeterministic (a : ℕ → ℝ) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X → X) (f : X → ℝ) (x : X),
    Continuous T ∧ Continuous f ∧ Dynamics.coverEntropy T Set.univ = 0 ∧
      ∀ n, a n = f (T^[n] x)

/-! ## Challenges -/

/-- **Sarnak's conjecture.** The Möbius function is asymptotically orthogonal to every
deterministic sequence. -/
theorem sarnak (a : ℕ → ℝ) (ha : IsDeterministic a) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, (ArithmeticFunction.moebius n : ℝ) * a n) / N)
      atTop (𝓝 0) := by
  sorry

/-- Chowla implies Sarnak. This implication is a theorem (Sarnak; Tao), so it is the challenge on
this page most likely to be within reach: it reduces one open problem to the other rather than
resolving either. -/
theorem chowla_imp_sarnak
    (hchowla : ∀ (k : ℕ), 0 < k → ∀ h : Fin k → ℕ, Function.Injective h →
      Tendsto (correlation h) atTop (𝓝 0)) :
    ∀ a : ℕ → ℝ, IsDeterministic a →
      Tendsto (fun N => (∑ n ∈ Finset.range N, (ArithmeticFunction.moebius n : ℝ) * a n) / N)
        atTop (𝓝 0) := by
  sorry

/-- The Liouville and Möbius functions agree on squarefree numbers. -/
theorem liouville_eq_moebius_of_squarefree (n : ℕ) (hn : Squarefree n) :
    liouville n = ArithmeticFunction.moebius n := by
  sorry

end Sarnak
