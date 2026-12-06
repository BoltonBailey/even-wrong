/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Maze Game

Consider the following two-player zero-sum game, parameterized by a simple graph G.

- Player 1 provides a maze on G
  - (i.e. subgraph + subgraph-connected source and sink)
- Player 2 provides an algorithm for navigating graph
  - (i.e. algorithm that recieves subgraph structure incident to each prior visited node)
- Player 1 wants to maximize expected solving time.

This file asks some questions about the equilibrium of such maze games.

## TODO

- Formalize in better granularity the question of
  determining the how the value of the grid maze game scales with n.
- Explore different graph structures
  - how the value of the game depends on the diameter and size of the graph.

-/

@[expose] public section

namespace MazeGame

open Filter Topology
open scoped ENNReal

variable {V O O' : Type*}

/-- A maze on `G`: a subgraph with a source and a sink connected in the subgraph. -/
structure Maze (G : SimpleGraph V) where
  /-- The passages of the maze. -/
  graph : SimpleGraph V
  /-- The passages are edges of `G`. -/
  le : graph ≤ G
  /-- The starting point. -/
  source : V
  /-- The destination. -/
  sink : V
  /-- The destination can be reached. -/
  reachable : graph.Reachable source sink

/--
A type of functions to describe
what the navigator observes on visiting each node of a maze.
-/
abbrev View (G : SimpleGraph V) (O : Type*) := Maze G → V → O

/--
The most straightforward view is just to have the
navigator see exactly the set of neighboring nodes at each visited node.
(As if the maze were filled with fog)
-/
def incidentView (G : SimpleGraph V) : View G (Set V) :=
  fun M v => M.graph.neighborSet v

/-- The navigator's observations so far, most recent first. -/
abbrev History (V O : Type*) := List (V × O)

/-- A randomized navigation algorithm: given what it has seen, a distribution on where to go. -/
abbrev Navigator (V O : Type*) := History V O → PMF V

open Classical in
/-- Moving from `v` towards `u` succeeds along a passage, and otherwise stays put at a cost of one
time step. -/
noncomputable def move {G : SimpleGraph V} (M : Maze G) (v u : V) : V :=
  if M.graph.Adj v u then u else v

open Classical in
/-- The probability of reaching the sink within `k` steps from `v`, given history `h`. -/
noncomputable def reachWithin {G : SimpleGraph V} (view : View G O) (M : Maze G)
    (nav : Navigator V O) : ℕ → History V O → V → ℝ≥0∞
  | 0, _, v => if v = M.sink then 1 else 0
  | k + 1, h, v =>
    if v = M.sink then 1
    else ∑' u, nav ((v, view M v) :: h) u *
      reachWithin view M nav k ((v, view M v) :: h) (move M v u)

/-- The expected solving time, via `𝔼[T] = ∑ₖ ℙ(T > k)`. This is `⊤` when the navigator may fail
to reach the sink. -/
noncomputable def expectedTime {G : SimpleGraph V} (view : View G O) (M : Maze G)
    (nav : Navigator V O) : ℝ≥0∞ :=
  ∑' k, (1 - reachWithin view M nav k [] M.source)

/-- The expected solving time when Player 1 randomizes over mazes. -/
noncomputable def mixedTime {G : SimpleGraph V} (view : View G O) (μ : PMF (Maze G))
    (nav : Navigator V O) : ℝ≥0∞ :=
  ∑' M, μ M * expectedTime view M nav

/-- The best expected solving time that Player 1 can guarantee. -/
noncomputable def lowerValue (G : SimpleGraph V) (view : View G O) : ℝ≥0∞ :=
  ⨆ μ : PMF (Maze G), ⨅ nav : Navigator V O, mixedTime view μ nav

/-- The best expected solving time that Player 2 can guarantee. -/
noncomputable def value (G : SimpleGraph V) (view : View G O) : ℝ≥0∞ :=
  ⨅ nav : Navigator V O, ⨆ μ : PMF (Maze G), mixedTime view μ nav

/-- Neither player gains by deviating unilaterally. -/
def IsEquilibrium {G : SimpleGraph V} (view : View G O) (μ : PMF (Maze G))
    (nav : Navigator V O) : Prop :=
  (∀ ν, mixedTime view ν nav ≤ mixedTime view μ nav) ∧
    ∀ nav', mixedTime view μ nav ≤ mixedTime view μ nav'

/-- The game has a value. -/
theorem lowerValue_eq_value [Finite V] (G : SimpleGraph V) :
    lowerValue G (incidentView G) = value G (incidentView G) := by
  sorry

/-- The game has an equilibrium, in which each player has an optimal strategy. -/
theorem exists_isEquilibrium [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ μ nav, IsEquilibrium (incidentView G) μ nav := by
  sorry

/-- Depth-first search traverses each edge of a spanning tree at most twice. -/
theorem value_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    value G (incidentView G) ≤ 2 * (Fintype.card V - 1 : ℕ) := by
  sorry

/-- More edges give Player 1 more mazes. -/
theorem value_mono {G G' : SimpleGraph V} (h : G ≤ G') :
    value G (incidentView G) ≤ value G' (incidentView G') := by
  sorry

/-- Extra information cannot hurt the navigator: if the observations of `view'` can be recovered
from the current node and the observations of `view`, then `view` is at least as good. -/
theorem value_le_of_refines (G : SimpleGraph V) (view : View G O) (view' : View G O')
    (f : V → O → O') (hf : ∀ M v, view' M v = f v (view M v)) :
    value G view ≤ value G view' := by
  sorry

/-! ## Challenges: grids -/

/-- The `n × n` grid graph. -/
abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)

/-- The graph joining the cells of each row. -/
def rowGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj a b := a ≠ b ∧ a.1 = b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph joining the cells of each column. -/
def columnGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj a b := a ≠ b ∧ a.2 = b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A cell is visible from another when a straight open hall joins them. -/
def Visible {n : ℕ} (H : SimpleGraph (Fin n × Fin n)) (v u : Fin n × Fin n) : Prop :=
  (H ⊓ rowGraph n).Reachable v u ∨ (H ⊓ columnGraph n).Reachable v u

/-- The navigator sees straight down each hall, and the passages from each cell seen. -/
def hallView (n : ℕ) : View (grid n) (Set ((Fin n × Fin n) × (Fin n × Fin n))) :=
  fun M v => {e | Visible M.graph v e.1 ∧ M.graph.Adj e.1 e.2}

/-- Seeing down halls is at least as good as seeing the incident passages. -/
theorem value_hallView_le (n : ℕ) : value (grid n) (hallView n) ≤ value (grid n) (incidentView _) :=
  value_le_of_refines _ _ _ (fun v s => {u | (v, u) ∈ s}) fun M v => by
    ext u
    simp [hallView, incidentView, Visible]

/-- What is the least exponent such that the value of the n by n grid grows at most like `n` to
that power?

I claim informally that it is at least 1 (since the navigator must traverse at least a linear
number of cells in the worst case) and at most 2 (since the depth-first search traverses each edge
of a spanning tree at most twice).
-/
noncomputable def gridExponent {O : ℕ → Type*} (view : ∀ n, View (grid n) (O n)) : ℝ :=
  sInf {α : ℝ | (fun n : ℕ => (value (grid n) (view n)).toReal) =O[atTop] fun n : ℕ => (n : ℝ) ^ α}

/-- The exponent for the incident view is at least `1`. -/
theorem one_le_gridExponent_incidentView : 1 ≤ gridExponent fun n => incidentView (grid n) := by
  sorry

/-- The exponent for the incident view is at most `2`. -/
theorem gridExponent_incidentView_le_two : gridExponent (fun n => incidentView (grid n)) ≤ 2 := by
  sorry

/-- **Question.** Is the exponent for the incident view below `3/2`?

(This is a proxy for question about what exactly the true exponent is.)
-/
theorem gridExponent_incidentView_eq_two : gridExponent (fun n => incidentView (grid n)) ≤ 3/2 := by
  sorry

/-- The exponent for the hall view is at least `1`. -/
theorem one_le_gridExponent_hallView : 1 ≤ gridExponent hallView := by
  sorry

/-- The exponent for the hall view is at most `2`, since seeing down halls only helps. -/
theorem gridExponent_hallView_le_two : gridExponent hallView ≤ 2 := by
  sorry

/-- **Question.** Is the exponent for the hall view below `3/2`?

(This is a proxy for question about what exactly the true exponent is.)
-/
theorem gridExponent_hallView_eq_two : gridExponent hallView ≤ 3/2 := by
  sorry


end MazeGame
