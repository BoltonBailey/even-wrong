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

open Filter Asymptotics
open scoped ENNReal

variable {V O : Type*}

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

/-- The best expected solving time that Player 2 can guarantee. -/
noncomputable def value (G : SimpleGraph V) (view : View G O) : ℝ≥0∞ :=
  ⨅ nav : Navigator V O, ⨆ μ : PMF (Maze G), mixedTime view μ nav

/-- The `n × n` grid graph. -/
abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)

/-- The value of the `n × n` grid is of order `n ^ 2`. The navigator can search depth first, and the
sink could be anywhere, since the navigator does not see it until reaching it. -/
theorem value_grid_isTheta :
    (fun n : ℕ => (value (grid n) (incidentView (grid n))).toReal) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ 2 := by
  sorry

end MazeGame
