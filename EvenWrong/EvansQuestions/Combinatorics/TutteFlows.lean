/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Tutte's nowhere-zero flow conjectures

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

The flow-conjecture half of Entry #62 of
[Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems) (alongside
`EvenWrong.EvansQuestions.Combinatorics.CycleDoubleCover`; Berge–Fulkerson is already in
`formal-conjectures`).

Tutte conjectured that:
* every finite bridgeless graph admits a nowhere-zero `5`-flow (**5-flow conjecture**),
* every finite `4`-edge-connected graph admits a nowhere-zero `3`-flow (**3-flow conjecture**),
* every finite bridgeless graph with no Petersen minor admits a nowhere-zero `4`-flow.

Jaeger proved the `8`-flow theorem and Seymour proved the `6`-flow theorem; Lovász, Thomassen, Wu
and Zhang proved the `3`-flow theorem for `6`-edge-connected graphs. All three conjectures remain
open.
-/

@[expose] public section

namespace TutteFlows

open SimpleGraph

variable {V : Type*}

/-- A *flow* on a finite graph `G` with values in an additive abelian group `A`: an antisymmetric
assignment of flow values to oriented edges satisfying Kirchhoff's conservation law at every
vertex. -/
structure Flow [Fintype V] (G : SimpleGraph V) (A : Type*) [AddCommGroup A] where
  /-- The flow value from `u` to `v`. -/
  val : V → V → A
  /-- Antisymmetry: flow from `v` to `u` is the negative of flow from `u` to `v`. -/
  skew : ∀ u v, val v u = -val u v
  /-- Flow is supported on edges of `G`. -/
  support : ∀ u v, ¬G.Adj u v → val u v = 0
  /-- Kirchhoff's current law: net outflow at every vertex is zero. -/
  kirchhoff : ∀ v, ∑ w : V, val v w = 0

/-- A flow is *nowhere-zero* if every edge carries nonzero flow. -/
def Flow.IsNowhereZero [Fintype V] {G : SimpleGraph V} {A : Type*} [AddCommGroup A]
    (f : Flow G A) : Prop :=
  ∀ u v, G.Adj u v → f.val u v ≠ 0

/-- `G` admits a *nowhere-zero integer `k`-flow*: a nowhere-zero `ℤ`-flow with all edge values
strictly less than `k` in absolute value. -/
def HasNZIntFlow [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Flow G ℤ, f.IsNowhereZero ∧ ∀ u v, |f.val u v| < k

/-- `G` admits a *nowhere-zero `ZMod k`-flow*. By a classical theorem of Tutte, this is equivalent
to having a nowhere-zero integer `k`-flow. -/
def HasNZModFlow [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Flow G (ZMod k), f.IsNowhereZero

/-- A graph is *bridgeless* if no single edge is a bridge. -/
def Bridgeless (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ¬G.IsBridge e

open scoped Classical in
/-- `G` is *`k`-edge-connected* if every nontrivial cut `(S, Sᶜ)` crosses at least `k` edges. -/
def IsEdgeConnected [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
    k ≤ (Finset.univ.filter fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card

/-! ## Challenges -/

/-- **Tutte's 5-flow conjecture.** Every finite bridgeless graph admits a nowhere-zero `5`-flow. -/
theorem tutte_five_flow [Fintype V] (G : SimpleGraph V) (h : Bridgeless G) :
    HasNZIntFlow G 5 := by
  sorry

/-- **Tutte's 3-flow conjecture.** Every finite `4`-edge-connected graph admits a nowhere-zero
`3`-flow. -/
theorem tutte_three_flow [Fintype V] (G : SimpleGraph V) (h : IsEdgeConnected G 4) :
    HasNZIntFlow G 3 := by
  sorry

/-- **Seymour's 6-flow theorem** (1981): every finite bridgeless graph admits a nowhere-zero
`6`-flow. This is the best known general bound towards Tutte's 5-flow conjecture. -/
theorem seymour_six_flow [Fintype V] (G : SimpleGraph V) (h : Bridgeless G) :
    HasNZIntFlow G 6 := by
  sorry

/-- **Jaeger's 8-flow theorem** (1979): every finite bridgeless graph admits a nowhere-zero
`8`-flow. -/
theorem jaeger_eight_flow [Fintype V] (G : SimpleGraph V) (h : Bridgeless G) :
    HasNZIntFlow G 8 := by
  sorry

/-- **Lovász–Thomassen–Wu–Zhang theorem** (2013): every finite `6`-edge-connected graph admits a
nowhere-zero `3`-flow. This is the strongest known result towards Tutte's 3-flow conjecture. -/
theorem lovasz_thomassen_wu_zhang [Fintype V] (G : SimpleGraph V) (h : IsEdgeConnected G 6) :
    HasNZIntFlow G 3 := by
  sorry

/-- **Tutte's equivalence** (1954): for `k ≥ 1`, a finite graph has a nowhere-zero integer `k`-flow
if and only if it has a nowhere-zero `ZMod k`-flow. -/
theorem hasNZIntFlow_iff_hasNZModFlow [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) :
    HasNZIntFlow G k ↔ HasNZModFlow G k := by
  sorry

/-- Bridgelessness is necessary: a graph containing a bridge admits no nowhere-zero flow. -/
theorem not_hasNZIntFlow_of_isBridge [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) (hbr : G.IsBridge e) (k : ℕ) : ¬HasNZIntFlow G k := by
  sorry

/-- Monotonicity of nowhere-zero integer flows in the bound `k`. -/
theorem hasNZIntFlow_mono [Fintype V] (G : SimpleGraph V) {k k' : ℕ} (hkk : k ≤ k')
    (h : HasNZIntFlow G k) : HasNZIntFlow G k' := by
  sorry

end TutteFlows
