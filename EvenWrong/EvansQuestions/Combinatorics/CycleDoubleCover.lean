/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# The cycle double cover conjecture

🤖 **Note (AI-generated):** The definitions, theorem statements, and docstrings in this module were
written by AI and have not been fully audited by a human mathematician.

The cycle double cover half of Entry #62 of
[Evan Daniel's open-problem tier list](https://github.com/evand/open-math-problems) (the companion
Berge–Fulkerson and Fan–Raspaud conjectures are already in `formal-conjectures` as
`BergeFulkersonConjecture`).

Szekeres and Seymour conjectured that every bridgeless graph carries a family of cycles covering
each edge exactly twice. It would follow from, and is a close cousin of, Tutte's nowhere-zero flow
conjectures; it is open and reduces to the case of snarks.
-/

@[expose] public section

namespace CycleDoubleCover

open SimpleGraph

variable {V : Type*}

/-- A graph is *bridgeless* when no single edge disconnects it. Bridgeless-ness is necessary:
a bridge lies on no cycle at all, so it can never be covered twice. -/
def Bridgeless (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ¬G.IsBridge e

/-- A *closed walk family*: a multiset of closed walks in `G`, packaged with their basepoints. -/
abbrev CycleFamily (G : SimpleGraph V) : Type _ :=
  Multiset (Σ v : V, G.Walk v v)

open scoped Classical in
/-- The number of times an edge is used by a family of closed walks. -/
noncomputable def multiplicity (G : SimpleGraph V) (C : CycleFamily G) (e : Sym2 V) : ℕ :=
  (C.map fun c => c.2.edges.count e).sum

open scoped Classical in
/-- `C` is a *cycle double cover* of `G`: every member is a cycle, and every edge of `G` is used
by exactly two of them. -/
def IsCycleDoubleCover (G : SimpleGraph V) (C : CycleFamily G) : Prop :=
  (∀ c ∈ C, c.2.IsCycle) ∧ ∀ e ∈ G.edgeSet, multiplicity G C e = 2

/-! ## Challenges -/

/-- **The cycle double cover conjecture** (Szekeres, Seymour). -/
theorem cycle_double_cover (hfin : Finite V) (G : SimpleGraph V) (h : Bridgeless G) :
    ∃ C : CycleFamily G, IsCycleDoubleCover G C := by
  sorry

/-- Bridgelessness is necessary: a graph with a bridge admits no cycle double cover. This is the
provable half, and pins down the hypothesis. -/
theorem not_isCycleDoubleCover_of_isBridge (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet)
    (hbr : G.IsBridge e) (C : CycleFamily G) : ¬IsCycleDoubleCover G C := by
  sorry

/-- The *strong* cycle double cover conjecture (Goddyn): the cover can be chosen to contain any
prescribed cycle. -/
theorem strong_cycle_double_cover (hfin : Finite V) (G : SimpleGraph V) (h : Bridgeless G)
    {v : V} (c₀ : G.Walk v v) (hc₀ : c₀.IsCycle) :
    ∃ C : CycleFamily G, IsCycleDoubleCover G C ∧ (⟨v, c₀⟩ : Σ v : V, G.Walk v v) ∈ C := by
  sorry

end CycleDoubleCover
