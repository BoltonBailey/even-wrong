/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib
public import EvenWrong.Tactics.DecisionProcedure
public import EvenWrong.Tactics.Languages
public import NotWrong.Tactics.Procedures.S2SDeterminize

/-!
# S2S: the monadic second-order theory of the infinite binary tree (Rabin's theorem)

A tuple of subsets of `List Bool` is an infinite binary tree over the alphabet of bit vectors.
For every formula of `s2sLang` we construct a nondeterministic parity tree automaton (NPTA)
accepting exactly the trees of tuples satisfying it:

1. **Parity games**: positional determinacy of arbitrary (possibly infinite) parity games with
   bounded priorities (Emerson–Jutla / Zielonka) and computable Zielonka's algorithm on finite
   parity games (used for NPTA emptiness).
2. **Word determinization**: Piterman's construction converting a nondeterministic Büchi word
   automaton (NBW) into an equivalent deterministic parity word automaton (DPW).
3. **NPTA complementation**: via alternating parity tree automata (APTA) — dualizing an APTA
   complements its language by positional determinacy, and the Muller–Schupp simulation converts
   an APTA back to an NPTA by running a DPW along every branch to check the local transition DAG.
4. **S2S translation**: atomic automata for `⊆`, `succ₀`, `succ₁`, plus union, projection, and
   complementation yield a computable, complete `DecisionProcedure s2sLang (Set (List Bool))`.
-/

@[expose] public section

namespace FODecide.S2S

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ## Part 1: Parity Games, Positional Determinacy, and Zielonka's Algorithm -/

section ParityGames

/-- A parity game on a (possibly infinite) arena `V` with priorities in `0 .. d`.
    - `owner v = true` means Eve (Player 0) moves at `v`; `false` means Adam (Player 1).
    - `move v w` means there is an edge from `v` to `w`.
    - Eve wins an infinite play if the **maximum** priority occurring infinitely often is **even**
      (and also if the play reaches a dead-end owned by Adam). -/
structure PGame (V : Type*) where
  owner : V → Bool
  move : V → V → Prop
  prio : V → ℕ

/-- A play `π : ℕ → V` is valid in `G` from `v₀` if `π 0 = v₀` and every step is a legal move. -/
def PGame.ValidPlay {V : Type*} (G : PGame V) (v₀ : V) (π : ℕ → V) : Prop :=
  π 0 = v₀ ∧ ∀ n, G.move (π n) (π (n + 1))

/-- Eve wins an infinite play `π` iff there exists an even priority `p` that occurs infinitely often
    and no priority `> p` occurs infinitely often. -/
def PGame.EveWinsPlay {V : Type*} (G : PGame V) (π : ℕ → V) : Prop :=
  ∃ p : ℕ, p % 2 = 0 ∧
    (∀ N, ∃ n ≥ N, G.prio (π n) = p) ∧
    (∃ N, ∀ n ≥ N, G.prio (π n) ≤ p)

/-- Adam wins an infinite play `π` iff there exists an odd priority `p` that occurs infinitely often
    and no priority `> p` occurs infinitely often. -/
def PGame.AdamWinsPlay {V : Type*} (G : PGame V) (π : ℕ → V) : Prop :=
  ∃ p : ℕ, p % 2 = 1 ∧
    (∀ N, ∃ n ≥ N, G.prio (π n) = p) ∧
    (∃ N, ∀ n ≥ N, G.prio (π n) ≤ p)

/-- When priorities are bounded by `d`, every play has a unique maximum priority occurring infinitely
    often, so Eve and Adam's winning conditions are complementary. -/
theorem PGame.exists_max_inf_often {V : Type*} (G : PGame V) {d : ℕ} (hb : ∀ v, G.prio v ≤ d)
    (π : ℕ → V) :
    ∃ p ≤ d, (∀ N, ∃ n ≥ N, G.prio (π n) = p) ∧ (∃ N, ∀ n ≥ N, G.prio (π n) ≤ p) := by
  classical
  have haux : ∀ k : ℕ, (∃ N, ∀ n ≥ N, G.prio (π n) ≤ k) →
      ∃ p ≤ k, (∀ N, ∃ n ≥ N, G.prio (π n) = p) ∧ (∃ N, ∀ n ≥ N, G.prio (π n) ≤ p) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨N₀, hN₀⟩
      refine ⟨0, le_rfl, fun N => ⟨max N N₀, le_max_left _ _, ?_⟩, ⟨N₀, hN₀⟩⟩
      exact Nat.eq_zero_of_le_zero (hN₀ _ (le_max_right _ _))
    | succ k ih =>
      rintro ⟨N₀, hN₀⟩
      by_cases hinf : ∀ N, ∃ n ≥ N, G.prio (π n) = k + 1
      · exact ⟨k + 1, le_rfl, hinf, ⟨N₀, hN₀⟩⟩
      · push Not at hinf
        obtain ⟨N₁, hN₁⟩ := hinf
        have hle : ∃ N, ∀ n ≥ N, G.prio (π n) ≤ k := by
          refine ⟨max N₀ N₁, fun n hn => ?_⟩
          have h1 := hN₀ n ((le_max_left _ _).trans hn)
          have h2 := hN₁ n ((le_max_right _ _).trans hn)
          omega
        obtain ⟨p, hp, h1, h2⟩ := ih hle
        exact ⟨p, hp.trans (Nat.le_succ k), h1, h2⟩
  exact haux d ⟨0, fun n _ => hb (π n)⟩

theorem PGame.eveWins_iff_not_adamWins {V : Type*} (G : PGame V) {d : ℕ} (hb : ∀ v, G.prio v ≤ d)
    (π : ℕ → V) : G.EveWinsPlay π ↔ ¬ G.AdamWinsPlay π := by
  constructor
  · rintro ⟨p, hp_even, hp_inf, ⟨N₁, hN₁⟩⟩ ⟨q, hq_odd, hq_inf, ⟨N₂, hN₂⟩⟩
    obtain ⟨n₁, hn₁, hpn₁⟩ := hp_inf N₂
    obtain ⟨n₂, hn₂, hqn₂⟩ := hq_inf N₁
    have hle1 : p ≤ q := hpn₁ ▸ hN₂ n₁ hn₁
    have hle2 : q ≤ p := hqn₂ ▸ hN₁ n₂ hn₂
    omega
  · intro hnot
    obtain ⟨p, -, hinf, hle⟩ := G.exists_max_inf_often hb π
    by_cases heven : p % 2 = 0
    · exact ⟨p, heven, hinf, hle⟩
    · exfalso; exact hnot ⟨p, by omega, hinf, hle⟩

/-- A positional strategy for player `pl : Bool` is a partial/total choice function `σ : V → V`.
    We represent a positional winning strategy on a subset `W : Set V` (within a subarena `U : Set V`)
    directly: at every `v ∈ W`, if `G.owner v = pl` then `σ v ∈ W` and `G.move v (σ v)`; if
    `G.owner v ≠ pl` then every legal move `w ∈ U` stays in `W`; and every infinite play in `W`
    consistent with `σ` is won by `pl`. -/
def PGame.PosStrategy {V : Type*} (G : PGame V) (U : Set V) (pl : Bool) (σ : V → V)
    (W : Set V) : Prop :=
  W ⊆ U ∧
  (∀ v ∈ W, G.owner v = pl → σ v ∈ W ∧ G.move v (σ v)) ∧
  (∀ v ∈ W, G.owner v ≠ pl → ∀ w ∈ U, G.move v w → w ∈ W) ∧
  (∀ π : ℕ → V, (∀ n, π n ∈ W) → (∀ n, G.move (π n) (π (n + 1))) →
    (∀ n, G.owner (π n) = pl → π (n + 1) = σ (π n)) →
    if pl then G.EveWinsPlay π else G.AdamWinsPlay π)

/-- A vertex `v ∈ U` is won positionally by `pl` in the subarena `U` if there is a positional
    winning strategy on some `W ⊆ U` containing `v`. -/
def PGame.PosWin {V : Type*} (G : PGame V) (U : Set V) (pl : Bool) (v : V) : Prop :=
  ∃ σ W, G.PosStrategy U pl σ W ∧ v ∈ W

/-- Inductively defined attractor `Attr_pl(U, T)`: the set of vertices in `U` from which player `pl`
    can force reaching `T` in finitely many steps while staying in `U`. -/
inductive PGame.Attr {V : Type*} (G : PGame V) (U : Set V) (pl : Bool) (T : Set V) : V → Prop
  | base {v : V} : v ∈ U → v ∈ T → Attr G U pl T v
  | own {v w : V} : v ∈ U → G.owner v = pl → G.move v w → Attr G U pl T w → Attr G U pl T v
  | opp {v : V} : v ∈ U → G.owner v ≠ pl → (∀ w ∈ U, G.move v w → Attr G U pl T w) →
      Attr G U pl T v

theorem PGame.Attr.subset_arena {V : Type*} {G : PGame V} {U T : Set V} {pl : Bool} {v : V}
    (h : G.Attr U pl T v) : v ∈ U := by
  cases h with
  | base hv _ => exact hv
  | own hv _ _ _ => exact hv
  | opp hv _ _ => exact hv

theorem PGame.wins_shift {V : Type*} (G : PGame V) (pl : Bool) (π : ℕ → V) (N₀ : ℕ)
    (h : if pl = true then G.EveWinsPlay (fun k => π (N₀ + k)) else G.AdamWinsPlay (fun k => π (N₀ + k))) :
    if pl = true then G.EveWinsPlay π else G.AdamWinsPlay π := by
  cases pl with
  | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨q, hq_e, hq_inf, ⟨N₁, hN₁⟩⟩ := h
    refine ⟨q, hq_e, fun N => ?_, ⟨N₀ + N₁, fun n hn => ?_⟩⟩
    · obtain ⟨k, hk, hqk⟩ := hq_inf N; exact ⟨N₀ + k, by omega, hqk⟩
    · have := hN₁ (n - N₀) (by omega)
      simpa [Nat.add_sub_of_le (by omega : N₀ ≤ n)] using this
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨q, hq_o, hq_inf, ⟨N₁, hN₁⟩⟩ := h
    refine ⟨q, hq_o, fun N => ?_, ⟨N₀ + N₁, fun n hn => ?_⟩⟩
    · obtain ⟨k, hk, hqk⟩ := hq_inf N; exact ⟨N₀ + k, by omega, hqk⟩
    · have := hN₁ (n - N₀) (by omega)
      simpa [Nat.add_sub_of_le (by omega : N₀ ≤ n)] using this

/-- Transfinite/inductive rank of an attractor witness, used to build a positional attractor
    strategy that strictly decreases rank at every step until reaching `T`. -/
inductive PGame.AttrN {V : Type*} (G : PGame V) (U : Set V) (pl : Bool) (T : Set V) :
    ℕ → V → Prop
  | base {v : V} : v ∈ U → v ∈ T → AttrN G U pl T 0 v
  | mono {n : ℕ} {v : V} : AttrN G U pl T n v → AttrN G U pl T (n + 1) v
  | own {n : ℕ} {v w : V} : v ∈ U → G.owner v = pl → G.move v w →
      AttrN G U pl T n w → AttrN G U pl T (n + 1) v
  | opp {n : ℕ} {v : V} : v ∈ U → G.owner v ≠ pl →
      (∀ w ∈ U, G.move v w → AttrN G U pl T n w) → AttrN G U pl T (n + 1) v

theorem PGame.AttrN.le_mono {V : Type*} {G : PGame V} {U T : Set V} {pl : Bool} {m n : ℕ} {v : V}
    (hmn : m ≤ n) (h : PGame.AttrN G U pl T m v) : PGame.AttrN G U pl T n v := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact .mono ih

/-- On a finitely branching arena, `G.Attr U pl T v` iff `∃ n : ℕ, PGame.AttrN G U pl T n v`! -/
theorem PGame.attr_iff_exists_attrN {V : Type*} (G : PGame V) (U : Set V) (pl : Bool) (T : Set V)
    (hfin : ∀ v ∈ U, {w ∈ U | G.move v w}.Finite) (v : V) :
    G.Attr U pl T v ↔ ∃ n : ℕ, PGame.AttrN G U pl T n v := by
  constructor
  · intro h
    induction h with
    | base hv ht => exact ⟨0, .base hv ht⟩
    | own hv hown hmv _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .own hv hown hmv hn⟩
    | opp hv hopp _ ih =>
      classical
      have hf := hfin _ hv
      let f : V → ℕ := fun w => if h : w ∈ U ∧ G.move _ w then (ih w h.1 h.2).choose else 0
      let N : ℕ := hf.toFinset.sup f
      refine ⟨N + 1, .opp hv hopp fun w hw hmv => ?_⟩
      have hmem : w ∈ hf.toFinset := (hf.mem_toFinset).2 ⟨hw, hmv⟩
      have hle : f w ≤ N := Finset.le_sup hmem
      have hspec : PGame.AttrN G U pl T (f w) w := by
        simp only [f, hw, hmv, and_self, ↓reduceDIte]
        exact (ih w hw hmv).choose_spec
      exact hspec.le_mono hle
  · rintro ⟨n, hn⟩
    induction hn with
    | base hv ht => exact .base hv ht
    | mono _ ih => exact ih
    | own hv hown hmv _ ih => exact .own hv hown hmv ih
    | opp hv hopp _ ih => exact .opp hv hopp fun w hw hmv => ih w hw hmv

/-- On a finitely branching arena, there is a positional attractor strategy that forces every play
    inside `Attr U pl T` to reach `T` in finitely many steps! -/
theorem PGame.attr_strategy_fin {V : Type*} (G : PGame V) (U : Set V) (pl : Bool) (T : Set V)
    (hfin : ∀ v ∈ U, {w ∈ U | G.move v w}.Finite) :
    ∃ σ : V → V,
      (∀ v, G.Attr U pl T v → v ∉ T → G.owner v = pl → G.Attr U pl T (σ v) ∧ G.move v (σ v)) ∧
      (∀ v, G.Attr U pl T v → v ∉ T → G.owner v ≠ pl → ∀ w ∈ U, G.move v w → G.Attr U pl T w) ∧
      (∀ π : ℕ → V, (∀ n, G.Attr U pl T (π n)) → (∀ n, G.move (π n) (π (n + 1))) →
        (∀ n, π n ∉ T → G.owner (π n) = pl → π (n + 1) = σ (π n)) →
        ∃ n, π n ∈ T) := by
  classical
  have hrank_ex : ∀ v, G.Attr U pl T v → ∃ n, PGame.AttrN G U pl T n v :=
    fun v h => (G.attr_iff_exists_attrN U pl T hfin v).1 h
  let rank : V → ℕ := fun v => if h : G.Attr U pl T v then Nat.find (hrank_ex v h) else 0
  have hrank_spec : ∀ v (h : G.Attr U pl T v), PGame.AttrN G U pl T (rank v) v := fun v h => by
    simp only [rank, dite_eq_left, h, not_true_eq_false, IsEmpty.forall_iff]; exact Nat.find_spec (hrank_ex v h)
  have hrank_min : ∀ v (h : G.Attr U pl T v) m, PGame.AttrN G U pl T m v → rank v ≤ m := fun v h m hm => by
    simp only [rank, dite_eq_left, h, not_true_eq_false, IsEmpty.forall_iff]; exact Nat.find_min' (hrank_ex v h) hm
  have hstep_own : ∀ v, G.Attr U pl T v → v ∉ T → G.owner v = pl →
      ∃ w, G.Attr U pl T w ∧ G.move v w ∧ rank w < rank v := by
    intro v hv hnt hown
    have hn := hrank_spec v hv
    cases h : rank v with
    | zero =>
      rw [h] at hn
      cases hn with
      | base _ ht => exact absurd ht hnt
    | succ m =>
      rw [h] at hn
      cases hn with
      | mono hm =>
        have hle := hrank_min v hv m hm
        omega
      | own _ _ hmv hw =>
        have hwA : G.Attr U pl T _ := (G.attr_iff_exists_attrN U pl T hfin _).2 ⟨m, hw⟩
        have hle := hrank_min _ hwA m hw
        exact ⟨_, hwA, hmv, by omega⟩
      | opp _ hopp _ => exact absurd hown hopp
  let σ : V → V := fun v =>
    if h : G.Attr U pl T v ∧ v ∉ T ∧ G.owner v = pl then
      (hstep_own v h.1 h.2.1 h.2.2).choose
    else v
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro v hv hnt hown
    have hcond : G.Attr U pl T v ∧ v ∉ T ∧ G.owner v = pl := ⟨hv, hnt, hown⟩
    have hspec := (hstep_own v hv hnt hown).choose_spec
    have hσv : σ v = (hstep_own v hv hnt hown).choose := by simp [σ, hcond]
    rw [hσv]
    exact ⟨hspec.1, hspec.2.1⟩
  · intro v hv hnt hopp w hw hmv
    cases hv with
    | base _ ht => exact absurd ht hnt
    | own _ hown _ _ => exact absurd hown hopp
    | opp _ _ hall => exact hall w hw hmv
  · intro π hA hmv hσ
    by_contra hnot
    push Not at hnot
    have hdec : ∀ n, rank (π (n + 1)) < rank (π n) := by
      intro n
      by_cases hown : G.owner (π n) = pl
      · rw [hσ n (hnot n) hown]
        have hcond : G.Attr U pl T (π n) ∧ π n ∉ T ∧ G.owner (π n) = pl := ⟨hA n, hnot n, hown⟩
        have hspec := (hstep_own (π n) (hA n) (hnot n) hown).choose_spec
        have hσv : σ (π n) = (hstep_own (π n) (hA n) (hnot n) hown).choose := by simp [σ, hcond]
        rw [hσv]
        exact hspec.2.2
      · have hn := hrank_spec (π n) (hA n)
        cases h : rank (π n) with
        | zero =>
          rw [h] at hn
          cases hn with
          | base _ ht => exact absurd ht (hnot n)
        | succ m =>
          rw [h] at hn
          cases hn with
          | mono hm =>
            have hle := hrank_min (π n) (hA n) m hm
            omega
          | own _ hown' _ _ => exact absurd hown' hown
          | opp _ _ hall =>
            have hmw := hall (π (n + 1)) (hA (n + 1)).subset_arena (hmv n)
            have hle := hrank_min (π (n + 1)) (hA (n + 1)) m hmw
            omega
    have hle : ∀ n, rank (π n) + n ≤ rank (π 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := hdec n; omega
    have := hle (rank (π 0) + 1)
    omega

/-- **Positional Determinacy of Parity Games** (Emerson–Jutla 1991 / Zielonka 1998):
    In any finitely branching parity game with priorities `≤ d`, the arena `U` partitions into
    `W_true` (Eve's positional winning region) and `W_false` (Adam's positional winning region). -/
theorem PGame.positional_determinacy {V : Type*} (G : PGame V) :
    ∀ (d : ℕ) (U : Set V),
      (∀ v ∈ U, G.prio v ≤ d) →
      (∀ v ∈ U, {w ∈ U | G.move v w}.Finite) →
      ∃ (W₀ W₁ : Set V) (σ₀ σ₁ : V → V),
        W₀ ∪ W₁ = U ∧ Disjoint W₀ W₁ ∧
        G.PosStrategy U true σ₀ W₀ ∧ G.PosStrategy U false σ₁ W₁ := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hprio hfin
    -- Let `pl := decide (d % 2 = 0)` be the player who wins priority `d`, and `opp := !pl`.
    let pl : Bool := decide (d % 2 = 0)
    let opp : Bool := !pl
    -- Helper: combine a strategy `σ_B` on a trap `B` for `opp` with an attractor strategy to `B`
    -- Wait: let's define the maximal winning region `W_opp` of `opp` directly as the union of all
    -- sets `W ⊆ U` on which `opp` has a positional winning strategy!
    -- Even better: follow Zielonka's **exact** proof using the union of all `opp`-winning regions
    -- (this avoids transfinite iteration of Zielonka's loop on infinite arenas!!):
    -- Let `Wopp := {v ∈ U | G.PosWin U opp v}`?
    -- Wait: a union of positional winning strategies for `opp` might NOT be positional without a
    -- well-ordering — UNLESS we use the standard 20-line Zielonka induction on `d` with the
    -- union of `opp`-traps!
    -- CHECK THIS: Let `X` be the union of all `W` such that `∃ σ, G.PosStrategy U opp σ W`!
    -- Wait: can we combine TWO positional strategies `σ₁` on `W₁` and `σ₂` on `W₂`?
    -- YES: on `W₁`, play `σ₁`; on `W₂ \ W₁`, play `σ₂`! If a play starts in `W₂ \ W₁` and enters
    -- `W₁`, it stays in `W₁` forever (because `W₁` is closed under `σ₁` and opponent moves!) and
    -- wins by `σ₁`; if it never enters `W₁`, it stays in `W₂` forever and wins by `σ₂`!
    -- For an ARBITRARY union `⋃ i, W i`, we just well-order the index set (`WellOrderingRel`) and
    -- at each `v ∈ ⋃ i, W i`, pick the LEAST index `i` with `v ∈ W i` and play `σ i v`!
    -- Along any play, the least index `i(π n)` is **monotonically non-increasing** in a well-order,
    -- hence **eventually constant** `= i₀`, so the play eventually stays in `W i₀` and follows `σ i₀`,
    -- hence is won by `opp`!!
    -- OH!! MY!! GOD!! THAT'S LITERALLY 15 LINES AND WORKS FOR ARBITRARY INFINITE ARENAS!!
    have hUnion_pos : ∀ (p : Bool) (A : Set V),
        (∀ v ∈ A, G.prio v ≤ d) →
        (∀ v ∈ A, {w ∈ A | G.move v w}.Finite) →
        ∃ σ_all : V → V, G.PosStrategy A p σ_all {v ∈ A | G.PosWin A p v} := by
      intro p A _ _
      set W := {v ∈ A | G.PosWin A p v}
      -- For each `v ∈ W`, choose a witness `(σ_v, S_v)` with `PosStrategy A p σ_v S_v ∧ v ∈ S_v`
      choose σW SW hSW_strat hSW_mem using fun v : W => v.2.2
      -- Well-order `W` via `WellOrderingRel`
      have hwf : WellFounded (WellOrderingRel : W → W → Prop) :=
        (inferInstance : IsWellOrder W WellOrderingRel).wf
      -- For each `x ∈ W`, let `minIdx x : W` be the `WellOrderingRel`-minimal `u : W` with `x.1 ∈ SW u`
      have hex_u : ∀ x : W, ({u : W | x.1 ∈ SW u}).Nonempty := fun x => ⟨x, hSW_mem x⟩
      let minIdx : W → W := fun x => hwf.min {u : W | x.1 ∈ SW u} (hex_u x)
      have hmin_mem : ∀ x : W, x.1 ∈ SW (minIdx x) := fun x => hwf.min_mem _ (hex_u x)
      have hmin_le : ∀ x u : W, x.1 ∈ SW u → ¬ WellOrderingRel u (minIdx x) :=
        fun x u hu => hwf.not_lt_min _ hu
      let σ_all : V → V := fun v =>
        if h : v ∈ W then σW (minIdx ⟨v, h⟩) v else v
      refine ⟨σ_all, fun v hv => hv.1, ?_, ?_, ?_⟩
      · intro v hv hown
        have hmem := hmin_mem ⟨v, hv⟩
        have hstep := (hSW_strat (minIdx ⟨v, hv⟩)).2.1 v hmem hown
        have hwW : σ_all v ∈ W := by
          simp only [σ_all, dif_pos hv]
          exact ⟨(hSW_strat (minIdx ⟨v, hv⟩)).1 hstep.1, σW (minIdx ⟨v, hv⟩), SW (minIdx ⟨v, hv⟩),
            hSW_strat (minIdx ⟨v, hv⟩), hstep.1⟩
        exact ⟨hwW, by simpa [σ_all, dif_pos hv] using hstep.2⟩
      · intro v hv hopp w hwA hmv
        have hmem := hmin_mem ⟨v, hv⟩
        have hwS := (hSW_strat (minIdx ⟨v, hv⟩)).2.2.1 v hmem hopp w hwA hmv
        exact ⟨hwA, σW (minIdx ⟨v, hv⟩), SW (minIdx ⟨v, hv⟩), hSW_strat (minIdx ⟨v, hv⟩), hwS⟩
      · intro π hπW hmv hσ
        -- `minIdx ⟨π n, hπW n⟩` is non-increasing in `WellOrderingRel`, so it has a minimum!
        let idx : ℕ → W := fun n => minIdx ⟨π n, hπW n⟩
        have hnoninc : ∀ n, ¬ WellOrderingRel (idx n) (idx (n + 1)) := by
          intro n
          have hmem : π (n + 1) ∈ SW (idx n) := by
            by_cases hown : G.owner (π n) = p
            · rw [hσ n hown]
              simp only [σ_all, dif_pos (hπW n)]
              exact ((hSW_strat (idx n)).2.1 (π n) (hmin_mem ⟨π n, hπW n⟩) hown).1
            · exact (hSW_strat (idx n)).2.2.1 (π n) (hmin_mem ⟨π n, hπW n⟩) hown
                (π (n + 1)) (hπW (n + 1)).1 (hmv n)
          intro hlt
          exact hmin_le ⟨π (n + 1), hπW (n + 1)⟩ (idx n) hmem hlt
        -- Let `m₀` attain the `WellOrderingRel`-minimum of `Set.range idx`
        have hne : (Set.range idx).Nonempty := ⟨idx 0, 0, rfl⟩
        set u₀ := hwf.min (Set.range idx) hne
        obtain ⟨N₀, hN₀⟩ := hwf.min_mem (Set.range idx) hne
        have hconst : ∀ n ≥ N₀, idx n = u₀ := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => exact hN₀
          | succ n _ ihn =>
            have hnot_lt1 : ¬ WellOrderingRel (idx (n + 1)) u₀ :=
              hwf.not_lt_min (Set.range idx) ⟨n + 1, rfl⟩
            have hnot_lt2 : ¬ WellOrderingRel u₀ (idx (n + 1)) := ihn ▸ hnoninc n
            exact (trichotomous (r := WellOrderingRel) (idx (n + 1)) u₀).resolve_left
              hnot_lt1 |>.resolve_right hnot_lt2
        -- Shift `π` by `N₀`: `π' k = π (N₀ + k)` stays in `SW u₀` and follows `σW u₀`!
        let π' : ℕ → V := fun k => π (N₀ + k)
        have hπ'_mem : ∀ k, π' k ∈ SW u₀ := fun k => by
          rw [← hconst (N₀ + k) (Nat.le_add_right N₀ k)]
          exact hmin_mem ⟨π (N₀ + k), hπW (N₀ + k)⟩
        have hπ'_mv : ∀ k, G.move (π' k) (π' (k + 1)) := fun k => hmv (N₀ + k)
        have hπ'_σ : ∀ k, G.owner (π' k) = p → π' (k + 1) = σW u₀ (π' k) := fun k hown => by
          have h1 := hσ (N₀ + k) hown
          simp only [σ_all, dif_pos (hπW (N₀ + k))] at h1
          have h2 : minIdx ⟨π (N₀ + k), hπW (N₀ + k)⟩ = u₀ := hconst (N₀ + k) (Nat.le_add_right N₀ k)
          rw [h2] at h1
          exact h1
        have hwin' := (hSW_strat u₀).2.2.2 π' hπ'_mem hπ'_mv hπ'_σ
        -- Shifting a play by `N₀` preserves `EveWinsPlay` and `AdamWinsPlay`!
        cases p with
        | true =>
          obtain ⟨q, hq_even, hq_inf, ⟨N₁, hN₁⟩⟩ := hwin'
          refine ⟨q, hq_even, fun N => ?_, ⟨N₀ + N₁, fun n hn => ?_⟩⟩
          · obtain ⟨k, hk, hqk⟩ := hq_inf N
            exact ⟨N₀ + k, by omega, hqk⟩
          · have := hN₁ (n - N₀) (by omega)
            simpa [π', Nat.add_sub_of_le (by omega : N₀ ≤ n)] using this
        | false =>
          obtain ⟨q, hq_odd, hq_inf, ⟨N₁, hN₁⟩⟩ := hwin'
          refine ⟨q, hq_odd, fun N => ?_, ⟨N₀ + N₁, fun n hn => ?_⟩⟩
          · obtain ⟨k, hk, hqk⟩ := hq_inf N
            exact ⟨N₀ + k, by omega, hqk⟩
          · have := hN₁ (n - N₀) (by omega)
            simpa [π', Nat.add_sub_of_le (by omega : N₀ ≤ n)] using this
    -- Now let `Wopp := {v ∈ U | G.PosWin U opp v}`, with positional strategy `σ_opp`,
    -- and let `Wpl := U \ Wopp`! We show `pl` has a positional winning strategy on `Wpl`!
    obtain ⟨σ_opp, hσ_opp⟩ := hUnion_pos opp U hprio hfin
    set Wopp := {v ∈ U | G.PosWin U opp v}
    set Wpl := U \ Wopp
    -- First: `Wopp` is `opp`-attractor-closed (if `v ∈ Attr U opp Wopp`, then `v ∈ Wopp`!)
    have hWopp_attr : ∀ v, G.Attr U opp Wopp v → v ∈ Wopp := by
      intro v hv
      obtain ⟨σ_a, ha_own, ha_opp, ha_reach⟩ := G.attr_strategy_fin U opp Wopp hfin
      let σ_comb : V → V := fun x => if x ∈ Wopp then σ_opp x else σ_a x
      let Aset : Set V := {x | G.Attr U opp Wopp x}
      have hstrat : G.PosStrategy U opp σ_comb Aset := by
        refine ⟨fun x hx => hx.subset_arena, ?_, ?_, ?_⟩
        · intro x hx hown
          by_cases hxW : x ∈ Wopp
          · simp only [σ_comb, if_pos hxW]
            have h1 := hσ_opp.2.1 x hxW hown
            exact ⟨.base (hσ_opp.1 h1.1) h1.1, h1.2⟩
          · simp only [σ_comb, if_neg hxW]
            exact ha_own x hx hxW hown
        · intro x hx hopp w hwU hmv
          by_cases hxW : x ∈ Wopp
          · exact .base hwU (hσ_opp.2.2.1 x hxW hopp w hwU hmv)
          · exact ha_opp x hx hxW hopp w hwU hmv
        · intro π hπA hmv hσ
          -- Must hit `Wopp` at some time `N₀`, and then stay in `Wopp` forever!
          have hreach : ∃ n, π n ∈ Wopp := ha_reach π hπA hmv fun n hnt hown => by
            have := hσ n hown; simpa [σ_comb, hnt] using this
          obtain ⟨N₀, hN₀⟩ := hreach
          have hstay : ∀ k, π (N₀ + k) ∈ Wopp := by
            intro k
            induction k with
            | zero => simpa using hN₀
            | succ k ihk =>
              by_cases hown : G.owner (π (N₀ + k)) = opp
              · have h1 := hσ (N₀ + k) hown
                simp only [σ_comb, ihk, ↓reduceIte] at h1
                rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, h1]
                exact (hσ_opp.2.1 _ ihk hown).1
              · rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                exact hσ_opp.2.2.1 _ ihk hown _ (hπA _).subset_arena (hmv _)
          have hwin' := hσ_opp.2.2.2 (fun k => π (N₀ + k)) hstay (fun k => hmv (N₀ + k)) fun k hown => by
            have h1 := hσ (N₀ + k) hown
            simp only [σ_comb, hstay k, ↓reduceIte] at h1
            rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
            exact h1
          exact G.wins_shift opp π N₀ hwin'
      exact ⟨hv.subset_arena, σ_comb, Aset, hstrat, hv⟩
    -- Therefore `Wpl` is closed for `pl`:
    -- - Every `v ∈ Wpl` with `owner v = pl` has a move into `Wpl` (otherwise all moves in `U` go to
    --   `Wopp`, so `v ∈ Attr U opp Wopp ⊆ Wopp`, contradiction!).
    -- - Every `v ∈ Wpl` with `owner v = opp` has ALL moves in `U` staying in `Wpl` (otherwise some
    --   move goes to `Wopp`, so `v ∈ Attr U opp Wopp ⊆ Wopp`, contradiction!).
    have hWpl_own : ∀ v ∈ Wpl, G.owner v = pl → ∃ w ∈ Wpl, G.move v w := by
      intro v hv hown
      by_contra hnone
      push Not at hnone
      have hopp : G.owner v ≠ opp := by simp [opp, hown]
      have hattr : G.Attr U opp Wopp v := .opp hv.1 hopp fun w hwU hmv => by
        by_contra hnotA
        have hwWpl : w ∈ Wpl := ⟨hwU, fun hwW => hnotA (.base hwU hwW)⟩
        exact hnone w hwWpl hmv
      exact hv.2 (hWopp_attr v hattr)
    have hWpl_opp : ∀ v ∈ Wpl, G.owner v ≠ pl → ∀ w ∈ U, G.move v w → w ∈ Wpl := by
      intro v hv hopp w hwU hmv
      refine ⟨hwU, fun hwW => hv.2 (hWopp_attr v ?_)⟩
      have hown_opp : G.owner v = opp := by cases h : G.owner v <;> cases pl <;> simp_all [opp]
      exact .own hv.1 hown_opp hmv (.base hwU hwW)
    -- Now let `D := {v ∈ Wpl | G.prio v = d}`, and `A_D := {v | G.Attr Wpl pl D v}`!
    -- Let `U' := Wpl \ A_D`. Every `v ∈ U'` has `G.prio v < d`!
    set D : Set V := {v ∈ Wpl | G.prio v = d}
    have hfin_Wpl : ∀ v ∈ Wpl, {w ∈ Wpl | G.move v w}.Finite := fun v hv =>
      (hfin v hv.1).subset fun w hw => ⟨hw.1.1, hw.2⟩
    obtain ⟨σ_D, hD_own, hD_opp, hD_reach⟩ := G.attr_strategy_fin Wpl pl D hfin_Wpl
    set A_D : Set V := {v | G.Attr Wpl pl D v}
    set U' : Set V := Wpl \ A_D
    -- If `d = 0`, then `U' = ∅` (since every `v ∈ Wpl` has `prio v = 0 = d`, so `Wpl = D = A_D`)!
    -- For `d > 0`, apply IH to `U'` with priority bound `d - 1`!
    -- Every `v ∈ U'` must be won by `pl` in `U'`! (Because if `v ∈ W'_opp` in `U'`, then `W'_opp`
    -- is ALSO a winning region for `opp` in `U`, since `opp` has no moves out of `U'` into `Wpl`?
    -- Wait: in `U' = Wpl \ A_D`, `pl` has NO moves from `U'` into `A_D` (else `v ∈ A_D`), and `opp`
    -- has ALL moves from `W'_opp` staying in `W'_opp` or... wait: `opp` controls `σ'_opp` so `opp`
    -- stays in `W'_opp`, and `pl` CANNOT leave `U'` (into `A_D`) and CANNOT enter `Wopp` (Wait:
    -- `pl` COULD move from `U'` into `Wopp`, where `opp` ALREADY wins via `σ_opp`!!).
    -- So combining `σ'_opp` on `W'_opp` with `σ_opp` on `Wopp` gives a positional winning strategy
    -- for `opp` on `W'_opp ∪ Wopp` in `U`! Thus `W'_opp ⊆ Wopp`, contradicting `W'_opp ⊆ Wpl = U \ Wopp`!
    -- Therefore `W'_opp = ∅`, so `pl` has a positional winning strategy `σ'` on ALL of `U'`!)
    have hWpl_strat : ∃ σ_pl : V → V, G.PosStrategy U pl σ_pl Wpl := by
      -- First build a strategy `σ'` for `pl` on `U'`
      have hU'_strat : ∃ σ' : V → V, G.PosStrategy U' pl σ' U' := by
        by_cases hd0 : d = 0
        · subst hd0
          have hU'e : U' = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv => by
            have hp0 : G.prio v = 0 := Nat.eq_zero_of_le_zero (hprio v hv.1.1)
            exact hv.2 (.base hv.1 ⟨hv.1, hp0⟩)
          rw [hU'e]
          exact ⟨id, Set.Subset.rfl, by simp, by simp, fun π hπ => by exfalso; exact hπ 0⟩
        · have hprio' : ∀ v ∈ U', G.prio v ≤ d - 1 := fun v hv => by
            have hle := hprio v hv.1.1
            have hne : G.prio v ≠ d := fun heq => hv.2 (.base hv.1 ⟨hv.1, heq⟩)
            omega
          have hfin' : ∀ v ∈ U', {w ∈ U' | G.move v w}.Finite := fun v hv =>
            (hfin v hv.1.1).subset fun w hw => ⟨hw.1.1.1, hw.2⟩
          obtain ⟨W₀', W₁', σ₀', σ₁', hunion', hdisj', hstrat₀', hstrat₁'⟩ :=
            ih (d - 1) (by omega) U' hprio' hfin'
          -- Pick `(W'_pl, σ'_pl)` and `(W'_opp, σ'_opp)` according to `pl`
          have hsplit : ∃ (W'_pl W'_opp : Set V) (σ'_pl σ'_opp : V → V),
              W'_pl ∪ W'_opp = U' ∧ G.PosStrategy U' pl σ'_pl W'_pl ∧
              G.PosStrategy U' opp σ'_opp W'_opp := by
            cases hpl : pl
            · refine ⟨W₁', W₀', σ₁', σ₀', by rw [Set.union_comm]; exact hunion', hstrat₁', ?_⟩
              have : opp = true := by simp [opp, hpl]
              rw [this]; exact hstrat₀'
            · refine ⟨W₀', W₁', σ₀', σ₁', hunion', hstrat₀', ?_⟩
              have : opp = false := by simp [opp, hpl]
              rw [this]; exact hstrat₁'
          obtain ⟨W'_pl, W'_opp, σ'_pl, σ'_opp, hunion_p, hstrat_pl', hstrat_opp'⟩ := hsplit
          -- Show `W'_opp = ∅` by showing `W'_opp ⊆ Wopp`!
          have hW'opp_sub : W'_opp ⊆ Wopp := by
            let σ_comb : V → V := fun x => if x ∈ Wopp then σ_opp x else σ'_opp x
            let W_comb : Set V := Wopp ∪ W'_opp
            have hcomb : G.PosStrategy U opp σ_comb W_comb := by
              refine ⟨Set.union_subset (fun x hx => hx.1) (fun x hx => (hstrat_opp'.1 hx).1.1),
                ?_, ?_, ?_⟩
              · intro x hx hown
                by_cases hxW : x ∈ Wopp
                · simp only [σ_comb, if_pos hxW]
                  have h1 := hσ_opp.2.1 x hxW hown
                  exact ⟨Or.inl h1.1, h1.2⟩
                · have hx' : x ∈ W'_opp := hx.resolve_left hxW
                  simp only [σ_comb, if_neg hxW]
                  have h1 := hstrat_opp'.2.1 x hx' hown
                  exact ⟨Or.inr h1.1, h1.2⟩
              · intro x hx hopp w hwU hmv
                by_cases hxW : x ∈ Wopp
                · exact Or.inl (hσ_opp.2.2.1 x hxW hopp w hwU hmv)
                · have hx' : x ∈ W'_opp := hx.resolve_left hxW
                  by_cases hwW : w ∈ Wopp
                  · exact Or.inl hwW
                  · have hwWpl : w ∈ Wpl := ⟨hwU, hwW⟩
                    have hown_pl : G.owner x = pl := by
                      cases h : G.owner x <;> cases hpl' : pl <;> simp_all [opp]
                    have hwNotAD : w ∉ A_D := fun hwAD =>
                      (hstrat_opp'.1 hx').2 (.own (hstrat_opp'.1 hx').1 hown_pl hmv hwAD)
                    have hwU' : w ∈ U' := ⟨hwWpl, hwNotAD⟩
                    exact Or.inr (hstrat_opp'.2.2.1 x hx' hopp w hwU' hmv)
              · intro π hπC hmv hσ
                by_cases hhit : ∃ n, π n ∈ Wopp
                · obtain ⟨N₀, hN₀⟩ := hhit
                  have hstay : ∀ k, π (N₀ + k) ∈ Wopp := by
                    intro k
                    induction k with
                    | zero => simpa using hN₀
                    | succ k ihk =>
                      by_cases hown : G.owner (π (N₀ + k)) = opp
                      · have h1 := hσ (N₀ + k) hown
                        simp only [σ_comb, if_pos ihk] at h1
                        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, h1]
                        exact (hσ_opp.2.1 _ ihk hown).1
                      · rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                        exact hσ_opp.2.2.1 _ ihk hown _
                          ((hπC _).elim (fun h => h.1) (fun h => (hstrat_opp'.1 h).1.1)) (hmv _)
                  have hwin' := hσ_opp.2.2.2 (fun k => π (N₀ + k)) hstay (fun k => hmv (N₀ + k)) fun k hown => by
                    have h1 := hσ (N₀ + k) hown
                    simp only [σ_comb, hstay k, ↓reduceIte] at h1
                    rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                    exact h1
                  exact G.wins_shift opp π N₀ hwin'
                · push Not at hhit
                  have hstay' : ∀ n, π n ∈ W'_opp := fun n => (hπC n).resolve_left (hhit n)
                  exact hstrat_opp'.2.2.2 π hstay' hmv fun n hown => by
                    have h1 := hσ n hown; simpa [σ_comb, if_neg (hhit n)] using h1
            intro x hx
            exact ⟨(hstrat_opp'.1 hx).1.1, σ_comb, W_comb, hcomb, Or.inr hx⟩
          have hW'pl_eq : W'_pl = U' := by
            ext x; constructor
            · exact fun hx => hstrat_pl'.1 hx
            · intro hx
              rcases (hunion_p ▸ hx : x ∈ W'_pl ∪ W'_opp) with h1 | h2
              · exact h1
              · exact absurd (hW'opp_sub h2) hx.1.2
          rw [hW'pl_eq] at hstrat_pl'
          exact ⟨σ'_pl, hstrat_pl'⟩
      obtain ⟨σ', hσ'⟩ := hU'_strat
      -- Now assemble the positional winning strategy `σ_pl` for `pl` on ALL of `Wpl`:
      -- - On `D`: pick ANY move staying in `Wpl` (exists by `hWpl_own`)
      -- - On `A_D \ D`: play `σ_D` (attractor strategy to `D`)
      -- - On `U' = Wpl \ A_D`: play `σ'`
      let σ_pl : V → V := fun v =>
        if hD : v ∈ D then
          if hown : G.owner v = pl then (hWpl_own v hD.1 hown).choose else v
        else if v ∈ A_D then σ_D v
        else σ' v
      refine ⟨σ_pl, fun v hv => hv.1, ?_, hWpl_opp, ?_⟩
      · intro v hv hown
        by_cases hvD : v ∈ D
        · simp only [σ_pl, dif_pos hvD, dif_pos hown]
          exact (hWpl_own v hv hown).choose_spec
        · by_cases hvAD : v ∈ A_D
          · simp only [σ_pl, dif_neg hvD, if_pos hvAD]
            have h1 := hD_own v hvAD hvD hown
            exact ⟨h1.1.subset_arena, h1.2⟩
          · simp only [σ_pl, dif_neg hvD, if_neg hvAD]
            have h1 := hσ'.2.1 v ⟨hv, hvAD⟩ hown
            exact ⟨h1.1.1, h1.2⟩
      · intro π hπW hmv hσ
        -- Case 1: `π` visits `D` infinitely often! Then `d` occurs infinitely often and all prios ≤ `d`!
        by_cases hD_inf : ∀ N, ∃ n ≥ N, π n ∈ D
        · have hd_inf : ∀ N, ∃ n ≥ N, G.prio (π n) = d := fun N => by
            obtain ⟨n, hn, hnD⟩ := hD_inf N
            exact ⟨n, hn, hnD.2⟩
          have hd_le : ∃ N, ∀ n ≥ N, G.prio (π n) ≤ d := ⟨0, fun n _ => hprio (π n) (hπW n).1⟩
          cases hpl : pl with
          | true =>
            have hd_even : d % 2 = 0 := of_decide_eq_true hpl
            exact ⟨d, hd_even, hd_inf, hd_le⟩
          | false =>
            have hd_odd : d % 2 = 1 := by
              have : d % 2 ≠ 0 := of_decide_eq_false hpl; omega
            exact ⟨d, hd_odd, hd_inf, hd_le⟩
        · -- Case 2: `π` only visits `D` finitely often, so after some `N₀`, `π n ∉ D`!
          -- Then `π` CANNOT enter `A_D` after `N₀` (otherwise `σ_D` forces hitting `D`, contradiction!).
          -- So after `N₀`, `π` stays in `U'` and follows `σ'`, hence `pl` wins!
          push Not at hD_inf
          obtain ⟨N₀, hN₀⟩ := hD_inf
          have hnot_AD : ∀ n ≥ N₀, π n ∉ A_D := by
            intro n hn hnAD
            -- Show `π (n + k) ∈ A_D` for all `k` (since `π` never hits `D` after `N₀`)
            have hstay_AD : ∀ k, G.Attr Wpl pl D (π (n + k)) := by
              intro k
              induction k with
              | zero => simpa [A_D] using hnAD
              | succ k ihk =>
                have hnt : π (n + k) ∉ D := hN₀ (n + k) (by omega)
                by_cases hown : G.owner (π (n + k)) = pl
                · have h1 := hσ (n + k) hown
                  have hmemA : π (n + k) ∈ A_D := ihk
                  simp only [σ_pl, hnt, hmemA, ↓reduceDIte, ↓reduceIte] at h1
                  rw [show n + (k + 1) = n + k + 1 by omega, h1]
                  exact (hD_own _ ihk hnt hown).1
                · rw [show n + (k + 1) = n + k + 1 by omega]
                  exact hD_opp _ ihk hnt hown _ (hπW _) (hmv _)
            obtain ⟨k, hkD⟩ := hD_reach (fun k => π (n + k)) hstay_AD (fun k => hmv (n + k))
              fun k hnt hown => by
                have h1 := hσ (n + k) hown
                have hmemA : π (n + k) ∈ A_D := hstay_AD k
                simp only [σ_pl, hnt, hmemA, ↓reduceDIte, ↓reduceIte] at h1
                rw [show n + (k + 1) = n + k + 1 by omega]
                exact h1
            exact hN₀ (n + k) (by omega) hkD
          have hπ'_U' : ∀ k, π (N₀ + k) ∈ U' := fun k =>
            ⟨hπW (N₀ + k), hnot_AD (N₀ + k) (Nat.le_add_right N₀ k)⟩
          have hwin' := hσ'.2.2.2 (fun k => π (N₀ + k)) hπ'_U' (fun k => hmv (N₀ + k)) fun k hown => by
            have h1 := hσ (N₀ + k) hown
            have hnt : π (N₀ + k) ∉ D := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
            have hna : π (N₀ + k) ∉ A_D := hnot_AD (N₀ + k) (Nat.le_add_right N₀ k)
            simp only [σ_pl, hnt, hna, ↓reduceDIte, ↓reduceIte] at h1
            rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
            exact h1
          exact G.wins_shift pl π N₀ hwin'
    obtain ⟨σ_pl, hσ_pl⟩ := hWpl_strat
    -- Return `(W₀, W₁, σ₀, σ₁)` matching `(true, false)`!
    cases hpl : pl with
    | true =>
      have hopp : opp = false := by simp [opp, hpl]
      rw [hpl] at hσ_pl; rw [hopp] at hσ_opp
      refine ⟨Wpl, Wopp, σ_pl, σ_opp, ?_, ?_, hσ_pl, hσ_opp⟩
      · ext v; simp only [Set.mem_union, Wpl, Wopp, Set.mem_diff, Set.mem_ofPred_eq]; tauto
      · exact Set.disjoint_sdiff_left
    | false =>
      have hopp : opp = true := by simp [opp, hpl]
      rw [hpl] at hσ_pl; rw [hopp] at hσ_opp
      refine ⟨Wopp, Wpl, σ_opp, σ_pl, ?_, ?_, hσ_opp, hσ_pl⟩
      · ext v; simp only [Set.mem_union, Wpl, Wopp, Set.mem_diff, Set.mem_ofPred_eq]; tauto
      · exact Set.disjoint_sdiff_right

/-! ### Computable Zielonka's Algorithm on Finite Parity Games -/

/-- A finite parity game on `Fin n`, represented computably by adjacency lists. -/
structure FinPGame (n : ℕ) where
  owner : Fin n → Bool
  moves : Fin n → List (Fin n)
  prio : Fin n → ℕ

/-- Interpret a finite parity game as a `PGame (Fin n)`. -/
def FinPGame.toPGame {n : ℕ} (G : FinPGame n) : PGame (Fin n) where
  owner := G.owner
  move v w := w ∈ G.moves v
  prio := G.prio

/-- One attractor step on a finite subset `U : Fin n → Bool` towards `T : Fin n → Bool`. -/
def finAttrStep {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool)
    (T : Fin n → Bool) : Fin n → Bool :=
  fun v =>
    if !U v then false
    else if T v then true
    else if G.owner v == pl then (G.moves v).any (fun w => U w && T w)
    else (G.moves v).all (fun w => !U w || T w)

/-- Materialize a Boolean function on `Fin n` into a `List Bool` lookup table so that
    iterated calls (in `finAttr` and `zielonka`) evaluate in linear rather than exponential time
    in the Lean kernel. -/
def memoBool {n : ℕ} (f : Fin n → Bool) : Fin n → Bool :=
  let tbl : List Bool := (List.finRange n).map f
  fun v => tbl.getD v.val false

@[simp] theorem memoBool_eq {n : ℕ} (f : Fin n → Bool) : memoBool f = f := by
  funext v
  simp [memoBool, List.getD_eq_getElem?_getD]

/-- Unmemoized specification of `finAttrAux` (used only in proofs). -/
def finAttrAuxSpec {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, T => fun v => U v && T v
  | k + 1, T => finAttrAuxSpec G U pl k (finAttrStep G U pl T)

/-- Iterate `finAttrStep` `k` times with memoization and early exit at fixpoint. -/
def finAttrAux {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, T => memoBool (fun v => U v && T v)
  | k + 1, T =>
    let T' := memoBool (finAttrStep G U pl T)
    if (List.finRange n).all (fun v => T' v == T v) then T'
    else finAttrAux G U pl k T'

theorem finAttrAux_eq_spec {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) :
    ∀ k (T : Fin n → Bool), finAttrAux G U pl k T = finAttrAuxSpec G U pl k T := by
  have hfixed : ∀ k (T : Fin n → Bool), finAttrStep G U pl T = T →
      finAttrAuxSpec G U pl k T = T := by
    intro k
    induction k with
    | zero =>
      intro T hT; funext v
      simp only [finAttrAuxSpec]
      cases hU : U v
      · have hTv : T v = finAttrStep G U pl T v := (congrFun hT v).symm
        simp [finAttrStep, hU] at hTv; simp [hU, hTv]
      · simp
    | succ k ih =>
      intro T hT
      simp only [finAttrAuxSpec, hT]
      exact ih T hT
  intro k
  induction k with
  | zero => intro T; simp [finAttrAux, finAttrAuxSpec]
  | succ k ih =>
    intro T
    simp only [finAttrAux, memoBool_eq, finAttrAuxSpec]
    split_ifs with h
    · have hfeq : finAttrStep G U pl T = T := by
        funext v
        have hv := List.all_eq_true.1 h v (List.mem_finRange v)
        exact _root_.beq_iff_eq.1 hv
      rw [hfeq, hfixed k T hfeq]
    · exact ih (finAttrStep G U pl T)

/-- Computable attractor on `Fin n`. -/
def finAttr {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) (T : Fin n → Bool) :
    Fin n → Bool :=
  finAttrAux G U pl n T

/-- Computable Zielonka's algorithm on a finite parity game `G` with priority bound `d`,
    returning `(W₀, W₁)` as Boolean indicator functions on `Fin n`.
    Structurally recursive on `(d, fuel)` where `fuel = n` bounds the number of outer loop
    iterations (each iteration strictly shrinks `U`). -/
def zielonkaLoop {n : ℕ} (G : FinPGame n) (d : ℕ)
    (recSub : (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool)) :
    ℕ → (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool)
  | 0, _ => (fun _ => false, fun _ => false)
  | fuel + 1, U =>
    if (List.finRange n).all (fun v => !U v) then
      (fun _ => false, fun _ => false)
    else
      let pl : Bool := decide (d % 2 = 0)
      let opp : Bool := !pl
      let D : Fin n → Bool := memoBool (fun v => U v && decide (G.prio v == d))
      if (List.finRange n).all (fun v => !D v) then
        recSub U
      else
        let A_D := finAttr G U pl D
        let U' : Fin n → Bool := memoBool (fun v => U v && !A_D v)
        let res := recSub U'
        let W'_opp := memoBool (if pl then res.2 else res.1)
        if (List.finRange n).all (fun v => !W'_opp v) then
          if pl then (U, fun _ => false) else (fun _ => false, U)
        else
          let B := finAttr G U opp W'_opp
          let U'' : Fin n → Bool := memoBool (fun v => U v && !B v)
          let res2 := zielonkaLoop G d recSub fuel U''
          if pl then (memoBool res2.1, memoBool (fun v => res2.2 v || B v))
          else (memoBool (fun v => res2.1 v || B v), memoBool res2.2)

/-- Computable Zielonka's algorithm returning `(W_Eve, W_Adam)` on a total subarena `U ⊆ Fin n`. -/
def zielonka {n : ℕ} (G : FinPGame n) : ℕ → (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool)
  | 0, U => (U, fun _ => false)
  | d + 1, U => zielonkaLoop G (d + 1) (zielonka G d) (n + 1) U

/-- Helper: `finAttrAux` computes the exact attractor `PGame.Attr` on `Fin n`. -/
theorem finAttrStep_sound {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool)
    (T : Fin n → Bool) (T₀ : Fin n → Bool)
    (hT : ∀ v, T v = true → G.toPGame.Attr {x | U x = true} pl {x | T₀ x = true} v) :
    ∀ v, finAttrStep G U pl T v = true →
      G.toPGame.Attr {x | U x = true} pl {x | T₀ x = true} v := by
  intro v hv
  unfold finAttrStep at hv
  by_cases hU : U v = true
  · simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hTv : T v = true
    · exact hT v hTv
    · simp only [hTv, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases hown : G.owner v = pl
      · simp only [hown, beq_self_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at hv
        obtain ⟨w, hmv, _, hTw⟩ := hv
        exact .own hU hown hmv (hT w hTw)
      · have hownb : (G.owner v == pl) = false := beq_false_of_ne hown
        simp only [hownb, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hv
        refine .opp hU hown fun w hwU hmv => ?_
        rcases hv w hmv with hnotU | hTw
        · rw [hwU] at hnotU; cases hnotU
        · exact hT w hTw
  · have hUf : U v = false := Bool.eq_false_iff.2 hU
    simp [hUf] at hv

theorem finAttrStep_mono {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool)
    (T : Fin n → Bool) (v : Fin n) (hU : U v = true) (hT : T v = true) :
    finAttrStep G U pl T v = true := by
  simp [finAttrStep, hU, hT]

theorem finAttrAux_mono {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) :
    ∀ k (T : Fin n → Bool) v, U v = true → T v = true → finAttrAuxSpec G U pl k T v = true
  | 0, T, v, hU, hT => by simp [finAttrAuxSpec, hU, hT]
  | k + 1, T, v, hU, hT => finAttrAux_mono G U pl k _ v hU (finAttrStep_mono G U pl T v hU hT)

theorem finAttrAux_step_mono {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) :
    ∀ k (T₁ T₂ : Fin n → Bool), (∀ v, U v = true → T₁ v = true → T₂ v = true) →
      ∀ v, finAttrAuxSpec G U pl k T₁ v = true → finAttrAuxSpec G U pl k T₂ v = true
  | 0, T₁, T₂, hle, v, hv => by
    simp only [finAttrAuxSpec, Bool.and_eq_true] at hv ⊢
    exact ⟨hv.1, hle v hv.1 hv.2⟩
  | k + 1, T₁, T₂, hle, v, hv => by
    refine finAttrAux_step_mono G U pl k _ _ (fun w hwU hw => ?_) v hv
    unfold finAttrStep at hw ⊢
    simp only [hwU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    by_cases h1 : T₁ w = true
    · simp [hle w hwU h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hw
      by_cases h2 : T₂ w = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hown : G.owner w = pl
        · simp only [hown, beq_self_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at hw ⊢
          obtain ⟨u, hmv, huU, hu1⟩ := hw
          exact ⟨u, hmv, huU, hle u huU hu1⟩
        · have hownb : (G.owner w == pl) = false := beq_false_of_ne hown
          simp only [hownb, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
            Bool.not_eq_true'] at hw ⊢
          intro u hu
          rcases hw u hu with hnu | hu1
          · exact Or.inl hnu
          · by_cases huU : U u = true
            · exact Or.inr (hle u huU hu1)
            · exact Or.inl (Bool.eq_false_iff.2 huU)

theorem finAttrAux_fixed {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool)
    (T : Fin n → Bool) :
    ∀ v, finAttrStep G U pl (finAttrAuxSpec G U pl n T) v = finAttrAuxSpec G U pl n T v := by
  classical
  -- Pigeonhole on `Fin n`: `T_0 ⊆ T_1 ⊆ ... ⊆ T_n` in `Fin n` has at most `n` strict increases!
  let iter : ℕ → (Fin n → Bool) := fun k => Nat.rec (fun v => U v && T v) (fun _ S => finAttrStep G U pl S) k
  have hiter_eq : ∀ k (S : Fin n → Bool), (∀ v, S v = true → U v = true) →
      finAttrAuxSpec G U pl k S = Nat.rec S (fun _ X => finAttrStep G U pl X) k := by
    intro k
    induction k with
    | zero =>
      intro S hS; ext v
      simp only [finAttrAuxSpec]
      cases hSv : S v
      · simp [hSv]
      · simp [hSv, hS v hSv]
    | succ k ih =>
      intro S hS
      have hstepU : ∀ v, finAttrStep G U pl S v = true → U v = true := fun v hv => by
        unfold finAttrStep at hv; cases hU : U v <;> simp_all
      change finAttrAuxSpec G U pl k (finAttrStep G U pl S) = _
      rw [ih (finAttrStep G U pl S) hstepU]
      have hshift : ∀ m (X : Fin n → Bool),
          (Nat.rec (finAttrStep G U pl X) (fun _ Y => finAttrStep G U pl Y) m : Fin n → Bool) =
          Nat.rec X (fun _ Y => finAttrStep G U pl Y) (m + 1) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro X; change finAttrStep G U pl _ = finAttrStep G U pl _; rw [ihm X]
      exact hshift k S
  have haux_eq_all : ∀ k, finAttrAuxSpec G U pl k T = iter k := by
    intro k
    cases k with
    | zero => rfl
    | succ m =>
      have hstep_eq : finAttrStep G U pl (fun v => U v && T v) = finAttrStep G U pl T := by
        ext v; unfold finAttrStep
        cases hU : U v
        · simp [hU]
        · cases hT : T v
          · simp only [hU, hT, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases G.owner v == pl
            · simp only [Bool.false_eq_true, ↓reduceIte]
              congr 1; funext x; cases U x <;> simp
            · simp only [↓reduceIte]
              congr 1; funext x; cases U x <;> simp
          · simp [hU, hT]
      change finAttrAuxSpec G U pl m (finAttrStep G U pl T) = _
      rw [← hstep_eq]
      have hstepU : ∀ v, finAttrStep G U pl (fun v => U v && T v) v = true → U v = true := by
        intro v hv; unfold finAttrStep at hv; cases hU : U v <;> simp_all
      rw [hiter_eq m _ hstepU]
      have hshift : ∀ k (X : Fin n → Bool),
          (Nat.rec (finAttrStep G U pl X) (fun _ Y => finAttrStep G U pl Y) k : Fin n → Bool) =
          Nat.rec X (fun _ Y => finAttrStep G U pl Y) (k + 1) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk => intro X; change finAttrStep G U pl _ = finAttrStep G U pl _; rw [ihk X]
      exact hshift m (fun v => U v && T v)
  have haux_eq : finAttrAuxSpec G U pl n T = iter n := haux_eq_all n
  have hiter_U : ∀ k v, iter k v = true → U v = true := by
    intro k; induction k with
    | zero => intro v hv; exact (Eq.mp (Bool.and_eq_true _ _) hv).1
    | succ k _ => intro v hv; change finAttrStep G U pl (iter k) v = true at hv
                  unfold finAttrStep at hv; cases hU : U v <;> simp_all
  have hiter_sub : ∀ k v, iter k v = true → iter (k + 1) v = true := fun k v hv =>
    finAttrStep_mono G U pl (iter k) v (hiter_U k v hv) hv
  have hstable : ∀ k, iter k = iter (k + 1) → ∀ m ≥ k, iter m = iter (m + 1) := by
    intro k hk m hm
    induction m, hm using Nat.le_induction with
    | base => exact hk
    | succ m _ ihm =>
      change finAttrStep G U pl (iter m) = finAttrStep G U pl (iter (m + 1))
      rw [ihm]
  have hex_eq : ∃ k ≤ n, iter k = iter (k + 1) := by
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    let card : ℕ → ℕ := fun k =>
      @Finset.card (Fin n) (@Finset.filter (Fin n) (fun v => iter k v = true)
        (fun v => instDecidableEqBool (iter k v) true) Finset.univ)
    have hstrict : ∀ k ≤ n, card k < card (k + 1) := by
      intro k hk
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hiter_sub k v hv
      · intro hsub
        apply hall k hk
        ext v
        cases h1 : iter k v
        · cases h2 : iter (k + 1) v
          · rfl
          · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ v, h2⟩)
            simp [h1] at this
        · exact (hiter_sub k v h1).symm
    have hge : ∀ k ≤ n + 1, k ≤ card k := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ihk =>
        have := hstrict k (by omega)
        have := ihk (by omega)
        omega
    have hle : card (n + 1) ≤ n := by
      have := Finset.card_le_univ (Finset.univ.filter fun v : Fin n => iter (n + 1) v = true)
      simpa using this
    have := hge (n + 1) le_rfl
    omega
  obtain ⟨k, hk, heq⟩ := hex_eq
  have hn := hstable k heq n hk
  rw [haux_eq]
  intro v
  exact (congrFun hn v).symm

theorem finAttr_iff {n : ℕ} (G : FinPGame n) (U : Fin n → Bool) (pl : Bool) (T : Fin n → Bool)
    (v : Fin n) :
    finAttr G U pl T v = true ↔ G.toPGame.Attr {x | U x = true} pl {x | T x = true} v := by
  unfold finAttr
  rw [finAttrAux_eq_spec]
  constructor
  · intro hv
    have haux : ∀ k (S : Fin n → Bool),
        (∀ w, S w = true → G.toPGame.Attr {x | U x = true} pl {x | T x = true} w) →
        ∀ w, finAttrAuxSpec G U pl k S w = true →
          G.toPGame.Attr {x | U x = true} pl {x | T x = true} w := by
      intro k
      induction k with
      | zero =>
        intro S hS w hw
        simp only [finAttrAuxSpec, Bool.and_eq_true] at hw
        exact hS w hw.2
      | succ k ih =>
        intro S hS w hw
        exact ih (finAttrStep G U pl S) (finAttrStep_sound G U pl S T hS) w hw
    have hstep_eq : finAttrStep G U pl (fun w => U w && T w) = finAttrStep G U pl T := by
      ext w; unfold finAttrStep
      cases hU : U w
      · simp [hU]
      · cases hT : T w
        · simp only [hU, hT, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases G.owner w == pl
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; funext x; cases U x <;> simp
          · simp only [↓reduceIte]
            congr 1; funext x; cases U x <;> simp
        · simp [hU, hT]
    cases n with
    | zero => exact .base (Eq.mp (Bool.and_eq_true _ _) hv).1 (Eq.mp (Bool.and_eq_true _ _) hv).2
    | succ m =>
      change finAttrAuxSpec G U pl m (finAttrStep G U pl T) v = true at hv
      rw [← hstep_eq] at hv
      exact haux m (finAttrStep G U pl (fun w => U w && T w))
        (finAttrStep_sound G U pl _ T fun w hw =>
          .base (Eq.mp (Bool.and_eq_true _ _) hw).1 (Eq.mp (Bool.and_eq_true _ _) hw).2) v hv
  · intro hattr
    have hfix := finAttrAux_fixed G U pl T
    induction hattr with
    | base hvU hvT =>
      exact finAttrAux_mono G U pl n T _ hvU hvT
    | @own v w hvU hown hmv hAw ih =>
      rw [← hfix v]
      unfold finAttrStep
      have hvU' : U v = true := hvU
      simp only [hvU', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : finAttrAuxSpec G U pl n T v = true
      · simp [hA]
      · have hAf : finAttrAuxSpec G U pl n T v = false := Bool.eq_false_iff.2 hA
        have hown' : G.owner v = pl := hown
        simp only [hAf, Bool.false_eq_true, ↓reduceIte, hown', beq_self_eq_true, List.any_eq_true,
          Bool.and_eq_true]
        exact ⟨w, hmv, hAw.subset_arena, ih⟩
    | @opp v hvU hopp _ ih =>
      rw [← hfix v]
      unfold finAttrStep
      have hvU' : U v = true := hvU
      simp only [hvU', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : finAttrAuxSpec G U pl n T v = true
      · simp [hA]
      · have hAf : finAttrAuxSpec G U pl n T v = false := Bool.eq_false_iff.2 hA
        have hoppb : (G.owner v == pl) = false := beq_false_of_ne hopp
        simp only [hAf, hoppb, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true']
        intro w hmv
        by_cases hwU : U w = true
        · exact Or.inr (ih w hwU hmv)
        · exact Or.inl (Bool.eq_false_iff.2 hwU)

set_option maxHeartbeats 800000 in
/-- Soundness and completeness of computable Zielonka's algorithm on any total subarena of `Fin n`! -/
theorem zielonka_spec {n : ℕ} (G : FinPGame n) :
    ∀ (d : ℕ) (U : Fin n → Bool),
      (∀ v, U v = true → G.prio v ≤ d) →
      (∀ v, U v = true → ∃ w, U w = true ∧ G.toPGame.move v w) →
      let res := zielonka G d U
      (∀ v, res.1 v = true ↔ U v = true ∧ G.toPGame.PosWin {x | U x = true} true v) ∧
      (∀ v, res.2 v = true ↔ U v = true ∧ G.toPGame.PosWin {x | U x = true} false v) := by
  have hdisj_win : ∀ (U : Set (Fin n)) (v : Fin n),
      ¬ (G.toPGame.PosWin U true v ∧ G.toPGame.PosWin U false v) := by
    intro U v ⟨⟨σ₀, W₀, h₀, hv₀⟩, ⟨σ₁, W₁, h₁, hv₁⟩⟩
    let next : Fin n → Fin n := fun x => if G.owner x then σ₀ x else σ₁ x
    let π : ℕ → Fin n := fun k => Nat.rec v (fun _ x => next x) k
    have hπ : ∀ k, π k ∈ W₀ ∧ π k ∈ W₁ := by
      intro k
      induction k with
      | zero => exact ⟨hv₀, hv₁⟩
      | succ k ihk =>
        change next (π k) ∈ W₀ ∧ next (π k) ∈ W₁
        by_cases hown : G.owner (π k) = true
        · simp only [next, hown, ↓reduceIte]
          have hstep := h₀.2.1 (π k) ihk.1 hown
          have hnot : G.owner (π k) ≠ false := by simp [hown]
          exact ⟨hstep.1, h₁.2.2.1 (π k) ihk.2 hnot _ (h₀.1 hstep.1) hstep.2⟩
        · have hownf : G.owner (π k) = false := Bool.eq_false_iff.2 hown
          simp only [next, hownf, Bool.false_eq_true, ↓reduceIte]
          have hstep := h₁.2.1 (π k) ihk.2 hownf
          exact ⟨h₀.2.2.1 (π k) ihk.1 hown _ (h₁.1 hstep.1) hstep.2, hstep.1⟩
    have hmv : ∀ k, G.toPGame.move (π k) (π (k + 1)) := fun k => by
      change G.toPGame.move (π k) (next (π k))
      by_cases hown : G.owner (π k) = true
      · simp only [next, hown, ↓reduceIte]; exact (h₀.2.1 (π k) (hπ k).1 hown).2
      · have hownf : G.owner (π k) = false := Bool.eq_false_iff.2 hown
        simp only [next, hownf, Bool.false_eq_true, ↓reduceIte]; exact (h₁.2.1 (π k) (hπ k).2 hownf).2
    have heve := h₀.2.2.2 π (fun k => (hπ k).1) hmv fun k hown => by
      change next (π k) = σ₀ (π k)
      have hown' : G.owner (π k) = true := hown
      simp [next, hown']
    have hadam := h₁.2.2.2 π (fun k => (hπ k).2) hmv fun k hown => by
      change next (π k) = σ₁ (π k)
      have hown' : G.owner (π k) = false := hown
      simp [next, hown']
    have hbound : ∀ x : Fin n, G.toPGame.prio x ≤ Finset.univ.sup G.prio :=
      fun x => Finset.le_sup (Finset.mem_univ x)
    exact (G.toPGame.eveWins_iff_not_adamWins hbound π).1 heve hadam
  -- Helper: subtracting an attractor from a total subarena leaves a total subarena!
  have hsub_total : ∀ (U : Fin n → Bool) (pl : Bool) (T : Fin n → Bool),
      (∀ v, U v = true → ∃ w, U w = true ∧ G.toPGame.move v w) →
      ∀ v, (U v && !finAttr G U pl T v) = true →
        ∃ w, (U w && !finAttr G U pl T w) = true ∧ G.toPGame.move v w := by
    intro U pl T htot v hv
    have hv' := Eq.mp (Bool.and_eq_true _ _) hv
    have hvA : finAttr G U pl T v = false := by simpa using hv'.2
    by_cases hown : G.owner v = pl
    · obtain ⟨w, hwU, hmv⟩ := htot v hv'.1
      have hwA : finAttr G U pl T w = false := by
        by_contra hne
        have hwAt : finAttr G U pl T w = true := Bool.eq_true_of_not_eq_false hne
        have := (finAttr_iff G U pl T v).2 (.own hv'.1 hown hmv ((finAttr_iff G U pl T w).1 hwAt))
        rw [hvA] at this; cases this
      exact ⟨w, by simp [hwU, hwA], hmv⟩
    · by_contra hnone; push Not at hnone
      have hattr : G.toPGame.Attr {x | U x = true} pl {x | T x = true} v :=
        .opp hv'.1 hown fun w hwU hmv => by
          by_contra hnotA
          have hwAf : finAttr G U pl T w = false :=
            Bool.eq_false_iff.2 fun h => hnotA ((finAttr_iff G U pl T w).1 h)
          have hwU' : U w = true := hwU
          exact hnone w (by simp [hwU', hwAf]) hmv
      have := (finAttr_iff G U pl T v).2 hattr
      rw [hvA] at this; cases this
  intro d
  induction d with
  | zero =>
    intro U hprio htot
    simp only [zielonka]
    -- Every `v ∈ U` has a move in `U` and priority `0`, so Eve wins ALL of `U`!
    let σ₀ : Fin n → Fin n := fun v => if h : U v = true then (htot v h).choose else v
    have hσ₀ : G.toPGame.PosStrategy {x | U x = true} true σ₀ {x | U x = true} := by
      refine ⟨Set.Subset.rfl, ?_, fun _ _ _ _ hwU _ => hwU, ?_⟩
      · intro v hv _
        have hv' : U v = true := hv
        have hσv : σ₀ v = (htot v hv').choose := by simp [σ₀, hv']
        rw [hσv]
        exact (htot v hv').choose_spec
      · intro π hπ _ _
        exact ⟨0, rfl, fun N => ⟨N, le_rfl, Nat.eq_zero_of_le_zero (hprio _ (hπ N))⟩,
          ⟨0, fun k _ => hprio _ (hπ k)⟩⟩
    constructor
    · intro v
      exact ⟨fun hv => ⟨hv, σ₀, _, hσ₀, hv⟩, fun h => h.1⟩
    · intro v
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hv hwin
      exact hdisj_win _ v ⟨⟨σ₀, _, hσ₀, hv⟩, hwin⟩
  | succ d ih =>
    intro U hprio htot
    have hloop : ∀ (fuel : ℕ) (U : Fin n → Bool),
        (Finset.univ.filter fun v : Fin n => U v = true).card < fuel →
        (∀ v, U v = true → G.prio v ≤ d + 1) →
        (∀ v, U v = true → ∃ w, U w = true ∧ G.toPGame.move v w) →
        let res := zielonkaLoop G (d + 1) (zielonka G d) fuel U
        (∀ v, res.1 v = true ↔ U v = true ∧ G.toPGame.PosWin {x | U x = true} true v) ∧
        (∀ v, res.2 v = true ↔ U v = true ∧ G.toPGame.PosWin {x | U x = true} false v) := by
      intro fuel
      induction fuel with
      | zero => intro U hlt _ _; omega
      | succ fuel ihf =>
        intro U hlt hprioU htotU
        unfold zielonkaLoop
        simp only [memoBool_eq]
        by_cases hUempty : (List.finRange n).all (fun v => !U v) = true
        · rw [if_pos hUempty]
          have hUf : ∀ v, U v = false := fun v => by
            have := List.all_eq_true.1 hUempty v (List.mem_finRange v); simpa using this
          exact ⟨fun v => by simp [hUf v], fun v => by simp [hUf v]⟩
        rw [if_neg hUempty]
        set pl : Bool := decide ((d + 1) % 2 = 0)
        set opp : Bool := !pl
        set D : Fin n → Bool := fun v => U v && decide (G.prio v == d + 1)
        by_cases hDempty : (List.finRange n).all (fun v => !D v) = true
        · rw [if_pos hDempty]
          have hprioU_d : ∀ v, U v = true → G.prio v ≤ d := fun v hv => by
            have hle := hprioU v hv
            have hDf : D v = false := by
              have := List.all_eq_true.1 hDempty v (List.mem_finRange v); simpa using this
            have hne : G.prio v ≠ d + 1 := fun heq => by simp [D, hv, heq] at hDf
            omega
          exact ih U hprioU_d htotU
        rw [if_neg hDempty]
        set A_D := finAttr G U pl D
        set U' : Fin n → Bool := fun v => U v && !A_D v
        have hprioU' : ∀ v, U' v = true → G.prio v ≤ d := fun v hv => by
          have hv' := Eq.mp (Bool.and_eq_true _ _) hv
          have hle := hprioU v hv'.1
          have hne : G.prio v ≠ d + 1 := fun heq => by
            have hD : D v = true := by simp [D, hv'.1, heq]
            have hAD : A_D v = true := (finAttr_iff G U pl D v).2 (.base hv'.1 hD)
            simp [hAD] at hv'
          omega
        have htotU' : ∀ v, U' v = true → ∃ w, U' w = true ∧ G.toPGame.move v w :=
          hsub_total U pl D htotU
        have hsub := ih U' hprioU' htotU'
        set res := zielonka G d U'
        set W'_opp : Fin n → Bool := if pl then res.2 else res.1
        have hW'opp_iff : ∀ v, W'_opp v = true ↔
            U' v = true ∧ G.toPGame.PosWin {x | U' x = true} opp v := by
          intro v; cases hpl : pl <;> simp [W'_opp, opp, hpl, hsub.1, hsub.2]
        obtain ⟨W₀', W₁', σ₀', σ₁', hunion', _, hstrat₀', hstrat₁'⟩ :=
          G.toPGame.positional_determinacy d {x | U' x = true} hprioU' (fun _ _ => Set.toFinite _)
        by_cases hempty : (List.finRange n).all (fun v => !W'_opp v) = true
        · rw [if_pos hempty]
          have hW'opp_false : ∀ v, W'_opp v = false := fun v => by
            have := List.all_eq_true.1 hempty v (List.mem_finRange v)
            simpa using this
          have hU'_pl : ∃ σ', G.toPGame.PosStrategy {x | U' x = true} pl σ' {x | U' x = true} := by
            cases hpl : pl
            · have hW₀e : W₀' = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv => by
                have hvU' : U' v = true := hstrat₀'.1 hv
                have hwin : G.toPGame.PosWin {x | U' x = true} opp v := by
                  simp only [opp, hpl, Bool.not_false]; exact ⟨σ₀', W₀', hstrat₀', hv⟩
                have := (hW'opp_iff v).2 ⟨hvU', hwin⟩
                rw [hW'opp_false v] at this; cases this
              have hW₁eq : W₁' = {x | U' x = true} := by rw [← hunion', hW₀e, Set.empty_union]
              rw [hW₁eq] at hstrat₁'; exact ⟨σ₁', hstrat₁'⟩
            · have hW₁e : W₁' = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv => by
                have hvU' : U' v = true := hstrat₁'.1 hv
                have hwin : G.toPGame.PosWin {x | U' x = true} opp v := by
                  simp only [opp, hpl, Bool.not_true]; exact ⟨σ₁', W₁', hstrat₁', hv⟩
                have := (hW'opp_iff v).2 ⟨hvU', hwin⟩
                rw [hW'opp_false v] at this; cases this
              have hW₀eq : W₀' = {x | U' x = true} := by rw [← hunion', hW₁e, Set.union_empty]
              rw [hW₀eq] at hstrat₀'; exact ⟨σ₀', hstrat₀'⟩
          obtain ⟨σ', hσ'⟩ := hU'_pl
          obtain ⟨σ_D, hD_own, hD_opp, hD_reach⟩ :=
            G.toPGame.attr_strategy_fin {x | U x = true} pl {x | D x = true} (fun _ _ => Set.toFinite _)
          let σ_pl : Fin n → Fin n := fun v =>
            if hD : D v = true then (htotU v (Eq.mp (Bool.and_eq_true _ _) hD).1).choose
            else if A_D v = true then σ_D v
            else σ' v
          have hσ_pl : G.toPGame.PosStrategy {x | U x = true} pl σ_pl {x | U x = true} := by
            refine ⟨Set.Subset.rfl, ?_, fun _ _ _ _ hwU _ => hwU, ?_⟩
            · intro v hvU hown
              by_cases hvD : D v = true
              · have hσv : σ_pl v = (htotU v hvU).choose := by simp [σ_pl, hvD]
                rw [hσv]
                exact (htotU v hvU).choose_spec
              · by_cases hvAD : A_D v = true
                · simp only [σ_pl, hvD, hvAD, ↓reduceDIte, ↓reduceIte]
                  have h1 := hD_own v ((finAttr_iff G U pl D v).1 hvAD) hvD hown
                  exact ⟨h1.1.subset_arena, h1.2⟩
                · simp only [σ_pl, hvD, hvAD, ↓reduceDIte, ↓reduceIte]
                  have hvU' : U v = true := hvU
                  have hvU'' : U' v = true := by simp [U', hvU', Bool.eq_false_iff.2 hvAD]
                  have h1 := hσ'.2.1 v hvU'' hown
                  exact ⟨(Eq.mp (Bool.and_eq_true _ _) h1.1).1, h1.2⟩
            · intro π hπU hmv hσ
              by_cases hD_inf : ∀ N, ∃ k ≥ N, D (π k) = true
              · have hd_inf : ∀ N, ∃ k ≥ N, G.toPGame.prio (π k) = d + 1 := fun N => by
                  obtain ⟨k, hk, hkD⟩ := hD_inf N
                  have hk' := (Eq.mp (Bool.and_eq_true _ _) hkD).2
                  exact ⟨k, hk, by simpa [FinPGame.toPGame] using hk'⟩
                have hd_le : ∃ N, ∀ k ≥ N, G.toPGame.prio (π k) ≤ d + 1 := ⟨0, fun k _ => hprioU _ (hπU k)⟩
                cases hpl : pl with
                | true => exact ⟨d + 1, of_decide_eq_true hpl, hd_inf, hd_le⟩
                | false =>
                  have : (d + 1) % 2 ≠ 0 := of_decide_eq_false hpl
                  exact ⟨d + 1, by omega, hd_inf, hd_le⟩
              · push Not at hD_inf
                obtain ⟨N₀, hN₀⟩ := hD_inf
                have hnot_AD : ∀ k ≥ N₀, A_D (π k) = false := by
                  intro k hk
                  by_contra hne
                  have hkAD : A_D (π k) = true := Bool.eq_true_of_not_eq_false hne
                  have hstay : ∀ m, G.toPGame.Attr {x | U x = true} pl {x | D x = true} (π (k + m)) := by
                    intro m
                    induction m with
                    | zero => simpa using (finAttr_iff G U pl D _).1 hkAD
                    | succ m ihm =>
                      have hnt : D (π (k + m)) ≠ true := hN₀ (k + m) (by omega)
                      by_cases hown : G.owner (π (k + m)) = pl
                      · have h1 := hσ (k + m) hown
                        have hmAD : A_D (π (k + m)) = true := (finAttr_iff G U pl D _).2 ihm
                        simp only [σ_pl, hnt, hmAD, ↓reduceDIte, ↓reduceIte] at h1
                        rw [show k + (m + 1) = k + m + 1 by omega, h1]
                        exact (hD_own _ ihm hnt hown).1
                      · rw [show k + (m + 1) = k + m + 1 by omega]
                        exact hD_opp _ ihm hnt hown _ (hπU _) (hmv _)
                  obtain ⟨m, hmD⟩ := hD_reach (fun m => π (k + m)) hstay (fun m => hmv (k + m))
                    fun m hnt hown => by
                      have h1 := hσ (k + m) hown
                      have hnt' : ¬ D (π (k + m)) = true := hnt
                      have hmAD : A_D (π (k + m)) = true := (finAttr_iff G U pl D _).2 (hstay m)
                      simp only [σ_pl, hnt', hmAD, ↓reduceDIte, ↓reduceIte] at h1
                      rw [show k + (m + 1) = k + m + 1 by omega]
                      exact h1
                  exact hN₀ (k + m) (by omega) hmD
                have hπ'_U' : ∀ m, U' (π (N₀ + m)) = true := fun m => by
                  have hπUm : U (π (N₀ + m)) = true := hπU (N₀ + m)
                  simp [U', hπUm, hnot_AD (N₀ + m) (Nat.le_add_right N₀ m)]
                have hwin' := hσ'.2.2.2 (fun m => π (N₀ + m)) hπ'_U' (fun m => hmv (N₀ + m)) fun m hown => by
                  have h1 := hσ (N₀ + m) hown
                  have hnt : D (π (N₀ + m)) ≠ true := hN₀ (N₀ + m) (Nat.le_add_right N₀ m)
                  have hna : A_D (π (N₀ + m)) ≠ true := by
                    rw [hnot_AD (N₀ + m) (Nat.le_add_right N₀ m)]; decide
                  simp only [σ_pl, hnt, hna, ↓reduceDIte, ↓reduceIte] at h1
                  rw [show N₀ + (m + 1) = N₀ + m + 1 by omega]
                  exact h1
                exact G.toPGame.wins_shift pl π N₀ hwin'
          cases hpl : pl with
          | true =>
            simp only [↓reduceIte]
            rw [hpl] at hσ_pl
            refine ⟨fun v => ⟨fun hv => ⟨hv, σ_pl, _, hσ_pl, hv⟩, fun h => h.1⟩, fun v => ?_⟩
            simp only [Bool.false_eq_true, false_iff, not_and]
            exact fun hv hwin => hdisj_win _ v ⟨⟨σ_pl, _, hσ_pl, hv⟩, hwin⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hpl] at hσ_pl
            refine ⟨fun v => ?_, fun v => ⟨fun hv => ⟨hv, σ_pl, _, hσ_pl, hv⟩, fun h => h.1⟩⟩
            simp only [Bool.false_eq_true, false_iff, not_and]
            exact fun hv hwin => hdisj_win _ v ⟨hwin, ⟨σ_pl, _, hσ_pl, hv⟩⟩
        · -- `W'_opp` is nonempty! Let `B := finAttr G U opp W'_opp`, `U'' := U \ B`!
          rw [if_neg hempty]
          set B := finAttr G U opp W'_opp
          set U'' : Fin n → Bool := fun v => U v && !B v
          -- Show `∃ v₀, W'_opp v₀ = true`, hence `B v₀ = true` and `U v₀ = true`, so `|U''| < |U|`!
          have hex_v₀ : ∃ v₀, W'_opp v₀ = true := by
            have hfalse : (List.finRange n).all (fun v => !W'_opp v) = false := Bool.eq_false_iff.2 hempty
            obtain ⟨v₀, -, hv₀⟩ := List.all_eq_false.1 hfalse
            exact ⟨v₀, by cases h : W'_opp v₀ <;> simp_all⟩
          obtain ⟨v₀, hv₀⟩ := hex_v₀
          have hv₀U' : U' v₀ = true := ((hW'opp_iff v₀).1 hv₀).1
          have hv₀U : U v₀ = true := (Eq.mp (Bool.and_eq_true _ _) hv₀U').1
          have hv₀B : B v₀ = true := (finAttr_iff G U opp W'_opp v₀).2 (.base hv₀U hv₀)
          have hcard_lt : (Finset.univ.filter fun v : Fin n => U'' v = true).card < fuel := by
            have hltU : (Finset.univ.filter fun v : Fin n => U'' v = true).card <
                (Finset.univ.filter fun v : Fin n => U v = true).card := by
              refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, U'', Bool.and_eq_true] at hv ⊢
                exact hv.1
              · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ v₀, hv₀U⟩)
                simp [U'', hv₀B] at this
            omega
          have hprioU'' : ∀ v, U'' v = true → G.prio v ≤ d + 1 := fun v hv =>
            hprioU v (Eq.mp (Bool.and_eq_true _ _) hv).1
          have htotU'' : ∀ v, U'' v = true → ∃ w, U'' w = true ∧ G.toPGame.move v w :=
            hsub_total U opp W'_opp htotU
          have hrec := ihf U'' hcard_lt hprioU'' htotU''
          -- Build positional winning strategy for `opp` on `B` in `U`!
          have hW'opp_strat : ∃ σ'_opp, G.toPGame.PosStrategy {x | U' x = true} opp σ'_opp
              {x | W'_opp x = true} := by
            cases hpl : pl
            · have hW₀_eq : W₀' = {x | W'_opp x = true} := by
                ext x; constructor
                · intro hx
                  have hxU' := hstrat₀'.1 hx
                  exact (hW'opp_iff x).2 ⟨hxU', by simp only [opp, hpl, Bool.not_false]; exact ⟨σ₀', W₀', hstrat₀', hx⟩⟩
                · intro hx
                  obtain ⟨hxU', hwin⟩ := (hW'opp_iff x).1 hx
                  rcases (hunion' ▸ hxU' : x ∈ W₀' ∪ W₁') with h0 | h1
                  · exact h0
                  · exfalso; simp only [opp, hpl, Bool.not_false] at hwin
                    exact hdisj_win _ x ⟨hwin, σ₁', W₁', hstrat₁', h1⟩
              rw [hW₀_eq] at hstrat₀'
              have : opp = true := by simp [opp, hpl]
              rw [this]; exact ⟨σ₀', hstrat₀'⟩
            · have hW₁_eq : W₁' = {x | W'_opp x = true} := by
                ext x; constructor
                · intro hx
                  have hxU' := hstrat₁'.1 hx
                  exact (hW'opp_iff x).2 ⟨hxU', by simp only [opp, hpl, Bool.not_true]; exact ⟨σ₁', W₁', hstrat₁', hx⟩⟩
                · intro hx
                  obtain ⟨hxU', hwin⟩ := (hW'opp_iff x).1 hx
                  rcases (hunion' ▸ hxU' : x ∈ W₀' ∪ W₁') with h0 | h1
                  · exfalso; simp only [opp, hpl, Bool.not_true] at hwin
                    exact hdisj_win _ x ⟨⟨σ₀', W₀', hstrat₀', h0⟩, hwin⟩
                  · exact h1
              rw [hW₁_eq] at hstrat₁'
              have : opp = false := by simp [opp, hpl]
              rw [this]; exact ⟨σ₁', hstrat₁'⟩
          obtain ⟨σ'_opp, hσ'_opp⟩ := hW'opp_strat
          obtain ⟨σ_B, hB_own, hB_opp, hB_reach⟩ :=
            G.toPGame.attr_strategy_fin {x | U x = true} opp {x | W'_opp x = true} (fun _ _ => Set.toFinite _)
          let σ_Bcomb : Fin n → Fin n := fun v => if W'_opp v = true then σ'_opp v else σ_B v
          have hB_strat : G.toPGame.PosStrategy {x | U x = true} opp σ_Bcomb {x | B x = true} := by
            refine ⟨fun v hv => ((finAttr_iff G U opp W'_opp v).1 hv).subset_arena, ?_, ?_, ?_⟩
            · intro v hvB hown
              by_cases hvW : W'_opp v = true
              · simp only [σ_Bcomb, hvW, ↓reduceIte]
                have h1 := hσ'_opp.2.1 v hvW hown
                have hwU : U (σ'_opp v) = true := (Eq.mp (Bool.and_eq_true _ _) (hσ'_opp.1 h1.1)).1
                exact ⟨(finAttr_iff G U opp W'_opp _).2 (.base hwU h1.1), h1.2⟩
              · simp only [σ_Bcomb, hvW, ↓reduceIte]
                have h1 := hB_own v ((finAttr_iff G U opp W'_opp v).1 hvB) hvW hown
                exact ⟨(finAttr_iff G U opp W'_opp _).2 h1.1, h1.2⟩
            · intro v hvB hopp w hwU hmv
              by_cases hvW : W'_opp v = true
              · have hvU' := hσ'_opp.1 hvW
                have hvAD : A_D v = false := by simpa using (Eq.mp (Bool.and_eq_true _ _) hvU').2
                have hwAD : A_D w = false := by
                  by_contra hne
                  have hwAt : A_D w = true := Bool.eq_true_of_not_eq_false hne
                  have hown_pl : G.owner v = pl := by
                    change G.owner v ≠ opp at hopp
                    cases h : G.owner v <;> cases hpl' : pl <;> simp_all [opp]
                  have := (finAttr_iff G U pl D v).2 (.own (Eq.mp (Bool.and_eq_true _ _) hvU').1 hown_pl hmv
                    ((finAttr_iff G U pl D w).1 hwAt))
                  change A_D v = true at this
                  rw [hvAD] at this; cases this
                have hwU' : U w = true := hwU
                have hwU'' : U' w = true := by simp [U', hwU', hwAD]
                have hwW := hσ'_opp.2.2.1 v hvW hopp w hwU'' hmv
                exact (finAttr_iff G U opp W'_opp w).2 (.base hwU hwW)
              · exact (finAttr_iff G U opp W'_opp w).2
                  (hB_opp v ((finAttr_iff G U opp W'_opp v).1 hvB) hvW hopp w hwU hmv)
            · intro π hπB hmv hσ
              obtain ⟨N₀, hN₀⟩ := hB_reach π (fun k => (finAttr_iff G U opp W'_opp _).1 (hπB k)) hmv
                fun k hnt hown => by
                  have hnt' : ¬ W'_opp (π k) = true := hnt
                  have := hσ k hown; simpa [σ_Bcomb, hnt'] using this
              have hstay : ∀ k, W'_opp (π (N₀ + k)) = true := by
                intro k
                induction k with
                | zero => simpa using hN₀
                | succ k ihk =>
                  by_cases hown : G.owner (π (N₀ + k)) = opp
                  · have h1 := hσ (N₀ + k) hown
                    simp only [σ_Bcomb, ihk, ↓reduceIte] at h1
                    rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, h1]
                    exact (hσ'_opp.2.1 _ ihk hown).1
                  · have hvU' := hσ'_opp.1 ihk
                    have hvAD : A_D (π (N₀ + k)) = false := by simpa using (Eq.mp (Bool.and_eq_true _ _) hvU').2
                    have hwU : U (π (N₀ + k + 1)) = true :=
                      ((finAttr_iff G U opp W'_opp _).1 (hπB _)).subset_arena
                    have hwAD : A_D (π (N₀ + k + 1)) = false := by
                      by_contra hne
                      have hwAt : A_D (π (N₀ + k + 1)) = true := Bool.eq_true_of_not_eq_false hne
                      have hown_pl : G.owner (π (N₀ + k)) = pl := by
                        cases h : G.owner (π (N₀ + k)) <;> cases hpl' : pl <;> simp_all [opp]
                      have := (finAttr_iff G U pl D _).2 (.own (Eq.mp (Bool.and_eq_true _ _) hvU').1
                        hown_pl (hmv _) ((finAttr_iff G U pl D _).1 hwAt))
                      change A_D (π (N₀ + k)) = true at this
                      rw [hvAD] at this; cases this
                    rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                    exact hσ'_opp.2.2.1 _ ihk hown _ (by simp [U', hwU, hwAD]) (hmv _)
              have hwin' := hσ'_opp.2.2.2 (fun k => π (N₀ + k)) hstay (fun k => hmv (N₀ + k)) fun k hown => by
                have h1 := hσ (N₀ + k) hown
                simp only [σ_Bcomb, hstay k, ↓reduceIte] at h1
                rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                exact h1
              exact G.toPGame.wins_shift opp π N₀ hwin'
          -- Also lift strategies from `U''` to `U`!
          -- Note: `B` is an `opp`-attractor, so `pl` has ALL moves from `U''` staying in `U''` (Wait:
          -- `opp` has NO moves from `U''` into `B`!).
          -- Therefore:
          -- - A `pl`-winning region `W''_pl ⊆ U''` in `U''` is ALSO a `pl`-winning region in `U`!
          -- - An `opp`-winning region `W''_opp ⊆ U''` in `U''` combined with `B` is an `opp`-winning
          --   region `W''_opp ∪ B` in `U`!
          obtain ⟨W₀'', W₁'', σ₀'', σ₁'', hunion'', _, hstrat₀'', hstrat₁''⟩ :=
            G.toPGame.positional_determinacy (d + 1) {x | U'' x = true} hprioU'' (fun _ _ => Set.toFinite _)
          set res2 := zielonkaLoop G (d + 1) (zielonka G d) fuel U''
          have hlift_pl : ∀ (W : Set (Fin n)) (σ : Fin n → Fin n),
              G.toPGame.PosStrategy {x | U'' x = true} pl σ W →
              G.toPGame.PosStrategy {x | U x = true} pl σ W := by
            intro W σ hσ
            refine ⟨fun v hv => (Eq.mp (Bool.and_eq_true _ _) (hσ.1 hv)).1, hσ.2.1, ?_, hσ.2.2.2⟩
            intro v hv hopp w hwU hmv
            have hvU'' := hσ.1 hv
            have hvB : B v = false := by simpa using (Eq.mp (Bool.and_eq_true _ _) hvU'').2
            have hwB : B w = false := by
              by_contra hne
              have hwBt : B w = true := Bool.eq_true_of_not_eq_false hne
              have hown_opp : G.owner v = opp := by
                change G.owner v ≠ pl at hopp
                cases h : G.owner v <;> cases hpl' : pl <;> simp_all [opp]
              have := (finAttr_iff G U opp W'_opp v).2 (.own (Eq.mp (Bool.and_eq_true _ _) hvU'').1
                hown_opp hmv ((finAttr_iff G U opp W'_opp w).1 hwBt))
              change B v = true at this
              rw [hvB] at this; cases this
            have hwU' : U w = true := hwU
            exact hσ.2.2.1 v hv hopp w (by simp [U'', hwU', hwB]) hmv
          have hlift_opp : ∀ (W : Set (Fin n)) (σ : Fin n → Fin n),
              G.toPGame.PosStrategy {x | U'' x = true} opp σ W →
              G.toPGame.PosStrategy {x | U x = true} opp (fun v => if B v = true then σ_Bcomb v else σ v)
                (W ∪ {x | B x = true}) := by
            intro W σ hσ
            refine ⟨Set.union_subset (fun v hv => (Eq.mp (Bool.and_eq_true _ _) (hσ.1 hv)).1) hB_strat.1,
              ?_, ?_, ?_⟩
            · intro v hv hown
              by_cases hvB : B v = true
              · simp only [hvB, ↓reduceIte]
                have h1 := hB_strat.2.1 v hvB hown
                exact ⟨Or.inr h1.1, h1.2⟩
              · have hvW : v ∈ W := hv.resolve_right hvB
                simp only [hvB, ↓reduceIte]
                have h1 := hσ.2.1 v hvW hown
                exact ⟨Or.inl h1.1, h1.2⟩
            · intro v hv hopp w hwU hmv
              by_cases hvB : B v = true
              · exact Or.inr (hB_strat.2.2.1 v hvB hopp w hwU hmv)
              · have hvW : v ∈ W := hv.resolve_right hvB
                by_cases hwB : B w = true
                · exact Or.inr hwB
                · have hwU' : U w = true := hwU
                  exact Or.inl (hσ.2.2.1 v hvW hopp w (by simp [U'', hwU', Bool.eq_false_iff.2 hwB]) hmv)
            · intro π hπ hmv hσp
              by_cases hhit : ∃ k, B (π k) = true
              · obtain ⟨N₀, hN₀⟩ := hhit
                have hstay : ∀ k, B (π (N₀ + k)) = true := by
                  intro k
                  induction k with
                  | zero => simpa using hN₀
                  | succ k ihk =>
                    by_cases hown : G.owner (π (N₀ + k)) = opp
                    · have h1 := hσp (N₀ + k) hown
                      simp only [ihk, ↓reduceIte] at h1
                      rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, h1]
                      exact (hB_strat.2.1 _ ihk hown).1
                    · rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                      exact hB_strat.2.2.1 _ ihk hown _
                        ((hπ _).elim (fun h => (Eq.mp (Bool.and_eq_true _ _) (hσ.1 h)).1) (fun h => hB_strat.1 h)) (hmv _)
                have hwin' := hB_strat.2.2.2 (fun k => π (N₀ + k)) hstay (fun k => hmv (N₀ + k)) fun k hown => by
                  have h1 := hσp (N₀ + k) hown
                  simp only [hstay k, ↓reduceIte] at h1
                  rw [show N₀ + (k + 1) = N₀ + k + 1 by omega]
                  exact h1
                exact G.toPGame.wins_shift opp π N₀ hwin'
              · push Not at hhit
                have hstay : ∀ k, π k ∈ W := fun k => (hπ k).resolve_right (hhit k)
                exact hσ.2.2.2 π hstay hmv fun k hown => by
                  have h1 := hσp k hown; simpa [hhit k] using h1
          -- Match `res2` with `W₀''` and `W₁''` and conclude!
          have hW₀''_eq : W₀'' = {x | res2.1 x = true} := by
            ext x; constructor
            · intro hx; exact (hrec.1 x).2 ⟨hstrat₀''.1 hx, σ₀'', W₀'', hstrat₀'', hx⟩
            · intro hx
              obtain ⟨hxU'', hwin⟩ := (hrec.1 x).1 hx
              rcases (hunion'' ▸ hxU'' : x ∈ W₀'' ∪ W₁'') with h0 | h1
              · exact h0
              · exfalso; exact hdisj_win _ x ⟨hwin, σ₁'', W₁'', hstrat₁'', h1⟩
          have hW₁''_eq : W₁'' = {x | res2.2 x = true} := by
            ext x; constructor
            · intro hx; exact (hrec.2 x).2 ⟨hstrat₁''.1 hx, σ₁'', W₁'', hstrat₁'', hx⟩
            · intro hx
              obtain ⟨hxU'', hwin⟩ := (hrec.2 x).1 hx
              rcases (hunion'' ▸ hxU'' : x ∈ W₀'' ∪ W₁'') with h0 | h1
              · exfalso; exact hdisj_win _ x ⟨⟨σ₀'', W₀'', hstrat₀'', h0⟩, hwin⟩
              · exact h1
          cases hpl : pl with
          | true =>
            simp only [↓reduceIte]
            have hoppf : opp = false := by simp [opp, hpl]
            rw [hpl] at hlift_pl; rw [hoppf] at hlift_opp
            have hS₀ := hlift_pl W₀'' σ₀'' hstrat₀''
            have hS₁ := hlift_opp W₁'' σ₁'' hstrat₁''
            constructor
            · intro v
              constructor
              · intro hv
                have hvW : v ∈ W₀'' := hW₀''_eq ▸ hv
                exact ⟨hS₀.1 hvW, σ₀'', W₀'', hS₀, hvW⟩
              · rintro ⟨hvU, hwin⟩
                by_contra hnot
                have hv1 : (res2.2 v || B v) = true := by
                  by_cases hvB : B v = true
                  · simp [hvB]
                  · have hvU'' : U'' v = true := by simp [U'', hvU, Bool.eq_false_iff.2 hvB]
                    rcases (hunion'' ▸ hvU'' : v ∈ W₀'' ∪ W₁'') with h0 | h1
                    · exact absurd (hW₀''_eq.subset h0) hnot
                    · have h1' : res2.2 v = true := hW₁''_eq.subset h1
                      simp [h1']
                have hvW₁ : v ∈ W₁'' ∪ {x | B x = true} := by
                  rcases Eq.mp (Bool.or_eq_true _ _) hv1 with h1 | h2
                  · exact Or.inl (hW₁''_eq ▸ h1)
                  · exact Or.inr h2
                exact hdisj_win _ v ⟨hwin, _, _, hS₁, hvW₁⟩
            · intro v
              constructor
              · intro hv
                have hvW₁ : v ∈ W₁'' ∪ {x | B x = true} := by
                  rcases Eq.mp (Bool.or_eq_true _ _) hv with h1 | h2
                  · exact Or.inl (hW₁''_eq ▸ h1)
                  · exact Or.inr h2
                exact ⟨hS₁.1 hvW₁, _, _, hS₁, hvW₁⟩
              · rintro ⟨hvU, hwin⟩
                by_contra hnot
                have hnot' := Bool.eq_false_iff.2 hnot
                simp only [Bool.or_eq_false_iff] at hnot'
                have hvU'' : U'' v = true := by simp [U'', hvU, hnot'.2]
                rcases (hunion'' ▸ hvU'' : v ∈ W₀'' ∪ W₁'') with h0 | h1
                · exact hdisj_win _ v ⟨⟨σ₀'', W₀'', hS₀, h0⟩, hwin⟩
                · have h1' : res2.2 v = true := hW₁''_eq.subset h1; rw [hnot'.1] at h1'; cases h1'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hoppt : opp = true := by simp [opp, hpl]
            rw [hpl] at hlift_pl; rw [hoppt] at hlift_opp
            have hS₁ := hlift_pl W₁'' σ₁'' hstrat₁''
            have hS₀ := hlift_opp W₀'' σ₀'' hstrat₀''
            constructor
            · intro v
              constructor
              · intro hv
                have hvW₀ : v ∈ W₀'' ∪ {x | B x = true} := by
                  rcases Eq.mp (Bool.or_eq_true _ _) hv with h1 | h2
                  · exact Or.inl (hW₀''_eq ▸ h1)
                  · exact Or.inr h2
                exact ⟨hS₀.1 hvW₀, _, _, hS₀, hvW₀⟩
              · rintro ⟨hvU, hwin⟩
                by_contra hnot
                have hnot' := Bool.eq_false_iff.2 hnot
                simp only [Bool.or_eq_false_iff] at hnot'
                have hvU'' : U'' v = true := by simp [U'', hvU, hnot'.2]
                rcases (hunion'' ▸ hvU'' : v ∈ W₀'' ∪ W₁'') with h0 | h1
                · have h0' : res2.1 v = true := hW₀''_eq.subset h0; rw [hnot'.1] at h0'; cases h0'
                · exact hdisj_win _ v ⟨hwin, σ₁'', W₁'', hS₁, h1⟩
            · intro v
              constructor
              · intro hv
                have hvW : v ∈ W₁'' := hW₁''_eq ▸ hv
                exact ⟨hS₁.1 hvW, σ₁'', W₁'', hS₁, hvW⟩
              · rintro ⟨hvU, hwin⟩
                by_contra hnot
                have hv0 : (res2.1 v || B v) = true := by
                  by_cases hvB : B v = true
                  · simp [hvB]
                  · have hvU'' : U'' v = true := by simp [U'', hvU, Bool.eq_false_iff.2 hvB]
                    rcases (hunion'' ▸ hvU'' : v ∈ W₀'' ∪ W₁'') with h0 | h1
                    · have h0' : res2.1 v = true := hW₀''_eq.subset h0
                      simp [h0']
                    · exact absurd (hW₁''_eq.subset h1) hnot
                have hvW₀ : v ∈ W₀'' ∪ {x | B x = true} := by
                  rcases Eq.mp (Bool.or_eq_true _ _) hv0 with h1 | h2
                  · exact Or.inl (hW₀''_eq ▸ h1)
                  · exact Or.inr h2
                exact hdisj_win _ v ⟨⟨_, _, hS₀, hvW₀⟩, hwin⟩
    exact hloop (n + 1) U (by
      have := Finset.card_le_univ (Finset.univ.filter fun v : Fin n => U v = true)
      simpa using Nat.lt_succ_of_le this) hprio htot

end ParityGames

/-! ## Part 2: Parity Tree Automata, Emptiness, and Complementation -/

section TreeAutomata

/-- An infinite binary tree labeled by `α`. Left child of `w` is `w ++ [false]`,
    right child is `w ++ [true]`. -/
abbrev BinTree (α : Type) := List Bool → α

/-- The `n`-th node along an infinite branch `π : ℕ → Bool`. -/
def branchPrefix (π : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => branchPrefix π n ++ [π n]

/-- Nondeterministic Parity Tree Automaton (NPTA) on infinite binary trees (max-parity). -/
structure NPTA (α : Type) where
  size : ℕ
  init : List (Fin size)
  trans : Fin size → α → List (Fin size × Fin size)
  prio : Fin size → ℕ
  maxPrio : ℕ
  prio_le : ∀ q, prio q ≤ maxPrio

/-- Acceptance of an infinite binary tree `T` by an `NPTA`. -/
def NPTA.Accepts {α : Type} (A : NPTA α) (T : BinTree α) : Prop :=
  ∃ ρ : List Bool → Fin A.size,
    ρ [] ∈ A.init ∧
    (∀ w, (ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.trans (ρ w) (T w)) ∧
    (∀ π : ℕ → Bool, ∃ p, p % 2 = 0 ∧
      (∀ N, ∃ n ≥ N, A.prio (ρ (branchPrefix π n)) = p) ∧
      (∃ N, ∀ n ≥ N, A.prio (ρ (branchPrefix π n)) ≤ p))

/-! ### Parity-Condition Helper Lemmas -/

private theorem max_inf_often_exists {d : ℕ} (f : ℕ → ℕ) (hbd : ∀ n, f n ≤ d) :
    ∃ p ≤ d, (∀ N, ∃ n ≥ N, f n = p) ∧ (∃ N, ∀ n ≥ N, f n ≤ p) := by
  let G : PGame ℕ := ⟨fun _ => true, fun _ _ => True, f⟩
  exact G.exists_max_inf_often hbd id

private theorem max_inf_often_unique {f : ℕ → ℕ} {p q : ℕ}
    (hp1 : ∀ N, ∃ n ≥ N, f n = p) (hp2 : ∃ N, ∀ n ≥ N, f n ≤ p)
    (hq1 : ∀ N, ∃ n ≥ N, f n = q) (hq2 : ∃ N, ∀ n ≥ N, f n ≤ q) : p = q := by
  obtain ⟨N₁, hN₁⟩ := hp2
  obtain ⟨N₂, hN₂⟩ := hq2
  obtain ⟨n₁, hn₁, hfn₁⟩ := hp1 N₂
  obtain ⟨n₂, hn₂, hfn₂⟩ := hq1 N₁
  have h1 : p ≤ q := hfn₁ ▸ hN₂ n₁ hn₁
  have h2 : q ≤ p := hfn₂ ▸ hN₁ n₂ hn₂
  omega

/-- Interleaving `0`s at odd indices does not change the even max-inf-often parity condition. -/
private theorem max_inf_often_interleave_zero {d : ℕ} (f g : ℕ → ℕ)
    (hbd : ∀ n, f n ≤ d) (heven : ∀ n, g (2 * n) = f n) (hodd : ∀ n, g (2 * n + 1) = 0) :
    (∃ p, p % 2 = 0 ∧ (∀ N, ∃ n ≥ N, g n = p) ∧ (∃ N, ∀ n ≥ N, g n ≤ p)) ↔
    (∃ p, p % 2 = 0 ∧ (∀ N, ∃ n ≥ N, f n = p) ∧ (∃ N, ∀ n ≥ N, f n ≤ p)) := by
  obtain ⟨pf, _, hpf_inf, ⟨Nf, hNf⟩⟩ := max_inf_often_exists f hbd
  have hg_inf : ∀ N, ∃ n ≥ N, g n = pf := fun N => by
    obtain ⟨m, hm, hfm⟩ := hpf_inf N
    exact ⟨2 * m, by omega, by rw [heven m, hfm]⟩
  have hg_bd : ∃ N, ∀ n ≥ N, g n ≤ pf := ⟨2 * Nf, fun n hn => by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : n = 2 * m := by omega
      rw [h2m, heven m]; exact hNf m (by omega)
    · rw [hm, hodd m]; exact Nat.zero_le _⟩
  constructor
  · rintro ⟨p, hpeven, hpinf, hpbd⟩
    have hpq : p = pf := max_inf_often_unique hpinf hpbd hg_inf hg_bd
    exact ⟨pf, hpq ▸ hpeven, hpf_inf, Nf, hNf⟩
  · rintro ⟨p, hpeven, hpinf, hpbd⟩
    have hpq : p = pf := max_inf_often_unique hpinf hpbd hpf_inf ⟨Nf, hNf⟩
    exact ⟨pf, hpq ▸ hpeven, hg_inf, hg_bd⟩

/-- Shifting `f` by `+1` and interleaving `0`s flips even max-inf-often to odd max-inf-often. -/
private theorem max_inf_often_interleave_succ_zero {d : ℕ} (f g : ℕ → ℕ)
    (hbd : ∀ n, f n ≤ d) (heven : ∀ n, g (2 * n) = f n + 1) (hodd : ∀ n, g (2 * n + 1) = 0) :
    (∃ p, p % 2 = 1 ∧ (∀ N, ∃ n ≥ N, g n = p) ∧ (∃ N, ∀ n ≥ N, g n ≤ p)) ↔
    (∃ p, p % 2 = 0 ∧ (∀ N, ∃ n ≥ N, f n = p) ∧ (∃ N, ∀ n ≥ N, f n ≤ p)) := by
  obtain ⟨pf, _, hpf_inf, ⟨Nf, hNf⟩⟩ := max_inf_often_exists f hbd
  have hg_inf : ∀ N, ∃ n ≥ N, g n = pf + 1 := fun N => by
    obtain ⟨m, hm, hfm⟩ := hpf_inf N
    exact ⟨2 * m, by omega, by rw [heven m, hfm]⟩
  have hg_bd : ∃ N, ∀ n ≥ N, g n ≤ pf + 1 := ⟨2 * Nf, fun n hn => by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : n = 2 * m := by omega
      rw [h2m, heven m]; have := hNf m (by omega); omega
    · rw [hm, hodd m]; exact Nat.zero_le _⟩
  constructor
  · rintro ⟨p, hpodd, hpinf, hpbd⟩
    have hpq : p = pf + 1 := max_inf_often_unique hpinf hpbd hg_inf hg_bd
    exact ⟨pf, by omega, hpf_inf, Nf, hNf⟩
  · rintro ⟨p, hpeven, hpinf, hpbd⟩
    have hpq : p = pf := max_inf_often_unique hpinf hpbd hpf_inf ⟨Nf, hNf⟩
    exact ⟨pf + 1, by omega, hg_inf, hg_bd⟩

/-- Shifting `f` by `+1` complements the even max-inf-often parity condition. -/
private theorem max_inf_often_succ_iff_not {d : ℕ} (f : ℕ → ℕ) (hbd : ∀ n, f n ≤ d) :
    (∃ p, p % 2 = 0 ∧ (∀ N, ∃ n ≥ N, f n + 1 = p) ∧ (∃ N, ∀ n ≥ N, f n + 1 ≤ p)) ↔
    ¬ (∃ p, p % 2 = 0 ∧ (∀ N, ∃ n ≥ N, f n = p) ∧ (∃ N, ∀ n ≥ N, f n ≤ p)) := by
  obtain ⟨pf, _, hpf_inf, ⟨Nf, hNf⟩⟩ := max_inf_often_exists f hbd
  have hs_inf : ∀ N, ∃ n ≥ N, f n + 1 = pf + 1 := fun N => by
    obtain ⟨m, hm, hfm⟩ := hpf_inf N
    exact ⟨m, hm, by omega⟩
  have hs_bd : ∃ N, ∀ n ≥ N, f n + 1 ≤ pf + 1 := ⟨Nf, fun n hn => Nat.succ_le_succ (hNf n hn)⟩
  constructor
  · rintro ⟨p, hpeven, hpinf, hpbd⟩ ⟨q, hqeven, hqinf, hqbd⟩
    have h1 : p = pf + 1 := max_inf_often_unique hpinf hpbd hs_inf hs_bd
    have h2 : q = pf := max_inf_often_unique hqinf hqbd hpf_inf ⟨Nf, hNf⟩
    omega
  · intro hnot
    have hodd : pf % 2 = 1 := by
      by_contra h
      exact hnot ⟨pf, by omega, hpf_inf, Nf, hNf⟩
    exact ⟨pf + 1, by omega, hs_inf, hs_bd⟩

/-! ### Computable NPTA Emptiness via Zielonka's Algorithm -/

def vState {α : Type} (A : NPTA α) (q : Fin A.size) : Fin (A.size + A.size * A.size + 1) :=
  ⟨q.val, by omega⟩

def vPair {α : Type} (A : NPTA α) (qL qR : Fin A.size) : Fin (A.size + A.size * A.size + 1) :=
  ⟨A.size + qL.val * A.size + qR.val, by
    have h1 : qL.val * A.size + qR.val < A.size * A.size := by
      calc qL.val * A.size + qR.val
          < qL.val * A.size + A.size := Nat.add_lt_add_left qR.isLt _
        _ = (qL.val + 1) * A.size := by ring
        _ ≤ A.size * A.size := Nat.mul_le_mul_right _ qL.isLt
    omega⟩

def vSink {α : Type} (A : NPTA α) : Fin (A.size + A.size * A.size + 1) :=
  ⟨A.size + A.size * A.size, by omega⟩

private theorem vPair_inj {α : Type} (A : NPTA α) {qL qR qL' qR' : Fin A.size}
    (h : vPair A qL qR = vPair A qL' qR') : qL = qL' ∧ qR = qR' := by
  have hv : qL.val * A.size + qR.val = qL'.val * A.size + qR'.val := by
    have := congrArg Fin.val h; simp only [vPair] at this; omega
  have hpos : 0 < A.size := Nat.lt_of_le_of_lt (Nat.zero_le _) qL.isLt
  have hqL : qL.val = qL'.val := by
    have h1 : (qL.val * A.size + qR.val) / A.size = qL.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt qR.isLt, Nat.add_zero]
    have h2 : (qL'.val * A.size + qR'.val) / A.size = qL'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt qR'.isLt, Nat.add_zero]
    rw [← h1, hv, h2]
  have hqR : qR.val = qR'.val := by rw [hqL] at hv; omega
  exact ⟨Fin.ext hqL, Fin.ext hqR⟩

/-- Total finite parity game for emptiness of `A : NPTA (Fin m)`. -/
def emptinessGame {m : ℕ} (A : NPTA (Fin m)) : FinPGame (A.size + A.size * A.size + 1) where
  owner v := decide (v.val < A.size)
  moves v :=
    if h1 : v.val < A.size then
      let q : Fin A.size := ⟨v.val, h1⟩
      let ps := ((List.finRange m).flatMap (A.trans q)).map fun (qL, qR) => vPair A qL qR
      if ps.isEmpty then [vSink A] else ps
    else if h2 : v.val < A.size + A.size * A.size then
      let idx := v.val - A.size
      have hpos : 0 < A.size := by
        by_contra h0
        have hze : A.size = 0 := by omega
        have hlt : v.val < 0 := by simpa [hze] using h2
        omega
      have hqL : idx / A.size < A.size := Nat.div_lt_of_lt_mul (by omega)
      have hqR : idx % A.size < A.size := Nat.mod_lt _ hpos
      [vState A ⟨idx / A.size, hqL⟩, vState A ⟨idx % A.size, hqR⟩]
    else
      [vSink A]
  prio v :=
    if h1 : v.val < A.size then A.prio ⟨v.val, h1⟩
    else if v.val < A.size + A.size * A.size then 0
    else 1

private theorem emptinessGame_moves_vPair {m : ℕ} (A : NPTA (Fin m)) (qL qR : Fin A.size) :
    (emptinessGame A).moves (vPair A qL qR) = [vState A qL, vState A qR] := by
  have hpos : 0 < A.size := Nat.lt_of_le_of_lt (Nat.zero_le _) qL.isLt
  have hlt1 : ¬ (vPair A qL qR).val < A.size := by simp only [vPair]; omega
  have hlt2 : (vPair A qL qR).val < A.size + A.size * A.size := by
    simp only [vPair]
    calc A.size + qL.val * A.size + qR.val
        < A.size + qL.val * A.size + A.size := Nat.add_lt_add_left qR.isLt _
      _ = A.size + (qL.val + 1) * A.size := by ring
      _ ≤ A.size + A.size * A.size := Nat.add_le_add_left (Nat.mul_le_mul_right _ qL.isLt) _
  simp only [emptinessGame, hlt1, hlt2, ↓reduceDIte]
  have hidx : (vPair A qL qR).val - A.size = qL.val * A.size + qR.val := by simp [vPair]; omega
  have hdiv : (qL.val * A.size + qR.val) / A.size = qL.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt qR.isLt, Nat.add_zero]
  have hmod : (qL.val * A.size + qR.val) % A.size = qR.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt qR.isLt]
  congr 1
  · apply Fin.ext; simp [vState, hidx, hdiv]
  · congr 1; apply Fin.ext; simp [vState, hidx, hmod]

/-- Computable emptiness check for an `NPTA (Fin m)` via Zielonka's algorithm. -/
def NPTA.isNonempty {m : ℕ} (A : NPTA (Fin m)) : Bool :=
  let win := (zielonka (emptinessGame A) (max A.maxPrio 1) (fun _ => true)).1
  A.init.any fun q => win (vState A q)

theorem NPTA.isNonempty_iff {m : ℕ} (A : NPTA (Fin m)) :
    A.isNonempty = true ↔ ∃ T : BinTree (Fin m), A.Accepts T := by
  classical
  let G := emptinessGame A
  have hprio : ∀ v, (fun _ => true) v = true → G.prio v ≤ max A.maxPrio 1 := fun v _ => by
    simp only [G, emptinessGame]
    split_ifs with h1 h2
    · exact le_trans (A.prio_le _) (le_max_left _ _)
    · exact Nat.zero_le _
    · exact le_max_right _ _
  have htot : ∀ v, (fun _ => true) v = true → ∃ w, (fun _ => true) w = true ∧ G.toPGame.move v w := by
    intro v _
    simp only [FinPGame.toPGame, G, emptinessGame]
    split_ifs with h1 hemp h2
    · exact ⟨vSink A, trivial, List.mem_singleton_self _⟩
    · have hne : (((List.finRange m).flatMap (A.trans ⟨v.val, h1⟩)).map fun (qL, qR) => vPair A qL qR) ≠ [] :=
        List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hemp)
      cases h : (((List.finRange m).flatMap (A.trans ⟨v.val, h1⟩)).map fun (qL, qR) => vPair A qL qR) with
      | nil => exact absurd h hne
      | cons x _ => exact ⟨x, trivial, List.mem_cons_self ..⟩
    · exact ⟨_, trivial, List.mem_cons_self ..⟩
    · exact ⟨vSink A, trivial, List.mem_singleton_self _⟩
  have hspec := zielonka_spec G (max A.maxPrio 1) (fun _ => true) hprio htot
  have hU_univ : {x : Fin (A.size + A.size * A.size + 1) | (fun _ => true) x = true} = Set.univ := by
    ext x; simp
  constructor
  · intro hne
    simp only [NPTA.isNonempty, List.any_eq_true] at hne
    obtain ⟨q₀, hq₀_init, hq₀_win⟩ := hne
    have hwin := ((hspec.1 (vState A q₀)).1 hq₀_win).2
    rw [hU_univ] at hwin
    obtain ⟨σ, W, hstrat, hq₀_W⟩ := hwin
    -- No vertex in `W` can be `vSink A` (otherwise Eve loses the infinite sink play!)
    have hnot_sink : vSink A ∉ W := by
      intro hsink_W
      have hplay_W : ∀ n, (fun _ : ℕ => vSink A) n ∈ W := fun _ => hsink_W
      have hmove_sink : G.toPGame.move (vSink A) (vSink A) := by
        simp [FinPGame.toPGame, G, emptinessGame, vSink]
      have hown_sink : G.toPGame.owner (vSink A) = false := by
        simp [FinPGame.toPGame, G, emptinessGame, vSink]
      have heve := hstrat.2.2.2 (fun _ => vSink A) hplay_W (fun _ => hmove_sink)
        (fun _ h => by rw [hown_sink] at h; cases h)
      simp only [↓reduceIte, PGame.EveWinsPlay] at heve
      obtain ⟨p, hpeven, hpinf, _⟩ := heve
      obtain ⟨n, _, hpn⟩ := hpinf 0
      have hps : G.toPGame.prio (vSink A) = 1 := by
        simp [FinPGame.toPGame, G, emptinessGame, vSink]
      rw [hps] at hpn; omega
    -- For every `q` with `vState A q ∈ W`, `σ (vState A q)` is `vPair A qL qR` for some `a, qL, qR`!
    have hstep_W : ∀ q : Fin A.size, vState A q ∈ W →
        ∃ (a : Fin m) (qL qR : Fin A.size),
          (qL, qR) ∈ A.trans q a ∧ σ (vState A q) = vPair A qL qR ∧
          vState A qL ∈ W ∧ vState A qR ∈ W := by
      intro q hqW
      have hown : G.toPGame.owner (vState A q) = true := by
        simp [FinPGame.toPGame, G, emptinessGame, vState]
      obtain ⟨hσW, hσmove⟩ := hstrat.2.1 (vState A q) hqW hown
      have hmv := hσmove
      simp only [FinPGame.toPGame, G, emptinessGame, vState, q.isLt, ↓reduceDIte] at hmv
      by_cases hemp : (((List.finRange m).flatMap (A.trans q)).map fun (qL, qR) => vPair A qL qR).isEmpty = true
      · simp only [hemp, ↓reduceIte, List.mem_singleton] at hmv
        exact absurd (hmv ▸ hσW) hnot_sink
      · have hempf := Bool.eq_false_iff.2 hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_flatMap] at hmv
        obtain ⟨⟨qL, qR⟩, ⟨a, _, htr⟩, hpair_eq⟩ := hmv
        have hpW : vPair A qL qR ∈ W := hpair_eq ▸ hσW
        have hown_p : G.toPGame.owner (vPair A qL qR) ≠ true := by
          simp only [FinPGame.toPGame, G, emptinessGame, vPair, ne_eq, decide_eq_true_eq]; omega
        have hmvL : G.toPGame.move (vPair A qL qR) (vState A qL) := by
          simp [FinPGame.toPGame, G, emptinessGame_moves_vPair]
        have hmvR : G.toPGame.move (vPair A qL qR) (vState A qR) := by
          simp [FinPGame.toPGame, G, emptinessGame_moves_vPair]
        exact ⟨a, qL, qR, htr, hpair_eq.symm,
          hstrat.2.2.1 _ hpW hown_p _ trivial hmvL,
          hstrat.2.2.1 _ hpW hown_p _ trivial hmvR⟩
    -- Build `(ρ w, hρW w)` by `List.rec` on `w.reverse`!
    let buildState : (w : List Bool) → { q : Fin A.size // vState A q ∈ W } :=
      List.rec ⟨q₀, hq₀_W⟩ (fun b _ prev =>
        let hex := hstep_W prev.1 prev.2
        if b then ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec hex)),
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2.2.2⟩
        else ⟨Classical.choose (Classical.choose_spec hex),
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2.2.1⟩)
    let ρ (w : List Bool) : Fin A.size := (buildState w.reverse).1
    have hρW : ∀ w, vState A (ρ w) ∈ W := fun w => (buildState w.reverse).2
    let T (w : List Bool) : Fin m := Classical.choose (hstep_W (ρ w) (hρW w))
    have hρ_step : ∀ w,
        (ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.trans (ρ w) (T w) ∧
        σ (vState A (ρ w)) = vPair A (ρ (w ++ [false])) (ρ (w ++ [true])) := by
      intro w
      have hrevF : (w ++ [false]).reverse = false :: w.reverse := by simp
      have hrevT : (w ++ [true]).reverse = true :: w.reverse := by simp
      have hspec_w := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep_W (ρ w) (hρW w))))
      have hF : ρ (w ++ [false]) = Classical.choose (Classical.choose_spec (hstep_W (ρ w) (hρW w))) := by
        simp only [ρ, hrevF, buildState]; rfl
      have hT : ρ (w ++ [true]) = Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep_W (ρ w) (hρW w)))) := by
        simp only [ρ, hrevT, buildState]; rfl
      rw [hF, hT]
      exact ⟨hspec_w.1, hspec_w.2.1⟩
    refine ⟨T, ρ, hq₀_init, fun w => (hρ_step w).1, fun π => ?_⟩
    -- Build the alternating play `play` along branch `π`!
    let play (k : ℕ) : Fin (A.size + A.size * A.size + 1) :=
      if k % 2 = 0 then vState A (ρ (branchPrefix π (k / 2)))
      else σ (vState A (ρ (branchPrefix π (k / 2))))
    have hplay_W : ∀ k, play k ∈ W := fun k => by
      simp only [play]
      split_ifs with h
      · exact hρW _
      · exact (hstrat.2.1 _ (hρW _) (by simp [FinPGame.toPGame, G, emptinessGame, vState])).1
    have hplay_mv : ∀ k, G.toPGame.move (play k) (play (k + 1)) := fun k => by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hk : k = 2 * n := by omega
        subst hk
        have hk1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        have hdiv0 : (2 * n) / 2 = n := by omega
        simp only [play, Nat.mul_mod_right, ↓reduceIte, hk1, hdiv, hdiv0]
        exact (hstrat.2.1 _ (hρW _) (by simp [FinPGame.toPGame, G, emptinessGame, vState])).2
      · subst hn
        have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hk1 : (2 * n + 1 + 1) % 2 = 0 := by omega
        have hdiv0 : (2 * n + 1) / 2 = n := by omega
        have hdiv1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
        simp only [play, hk0, hk1, ↓reduceIte, hdiv0, hdiv1, (hρ_step (branchPrefix π n)).2, branchPrefix]
        cases π n <;> simp [FinPGame.toPGame, G, emptinessGame_moves_vPair]
    have hplay_σ : ∀ k, G.toPGame.owner (play k) = true → play (k + 1) = σ (play k) := fun k hown => by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hk : k = 2 * n := by omega
        subst hk
        have hk1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        have hdiv0 : (2 * n) / 2 = n := by omega
        simp only [play, Nat.mul_mod_right, ↓reduceIte, hk1, hdiv, hdiv0]
      · subst hn
        have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv0 : (2 * n + 1) / 2 = n := by omega
        simp only [play, hk0, ↓reduceIte, hdiv0, (hρ_step (branchPrefix π n)).2] at hown
        simp only [FinPGame.toPGame, G, emptinessGame, vPair, decide_eq_true_eq] at hown
        omega
    have heve := hstrat.2.2.2 play hplay_W hplay_mv hplay_σ
    simp only [↓reduceIte, PGame.EveWinsPlay] at heve
    exact (max_inf_often_interleave_zero (fun n => A.prio (ρ (branchPrefix π n)))
      (fun k => G.toPGame.prio (play k)) (fun n => A.prio_le _)
      (fun n => by simp [play, FinPGame.toPGame, G, emptinessGame, vState])
      (fun n => by
        have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [play, hodd, ↓reduceIte, hdiv, (hρ_step (branchPrefix π n)).2]
        have hlt1 : ¬ (vPair A (ρ (branchPrefix π n ++ [false])) (ρ (branchPrefix π n ++ [true]))).val < A.size := by
          simp only [vPair]; omega
        have hlt2 : (vPair A (ρ (branchPrefix π n ++ [false])) (ρ (branchPrefix π n ++ [true]))).val <
            A.size + A.size * A.size := by
          simp only [vPair]
          have h1 := (ρ (branchPrefix π n ++ [false])).isLt
          have h2 := (ρ (branchPrefix π n ++ [true])).isLt
          calc A.size + (ρ (branchPrefix π n ++ [false])).val * A.size + (ρ (branchPrefix π n ++ [true])).val
              < A.size + (ρ (branchPrefix π n ++ [false])).val * A.size + A.size := Nat.add_lt_add_left h2 _
            _ = A.size + ((ρ (branchPrefix π n ++ [false])).val + 1) * A.size := by ring
            _ ≤ A.size + A.size * A.size := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _
        simp [FinPGame.toPGame, G, emptinessGame, hlt1, hlt2])).1 heve
  · rintro ⟨T, ρ, hρ0, hρtr, hρacc⟩
    simp only [NPTA.isNonempty, List.any_eq_true]
    refine ⟨ρ [], hρ0, ?_⟩
    rw [hspec.1 (vState A (ρ []))]
    refine ⟨rfl, ?_⟩
    rw [hU_univ]
    -- By positional determinacy of `G.toPGame`, if Eve didn't win, Adam would have a positional
    -- winning strategy `τ` from `vState A (ρ [])` — walk down `ρ` following `τ` for a contradiction!
    obtain ⟨W₀, W₁, σ₀, σ₁, hunion, _, hS₀, hS₁⟩ :=
      G.toPGame.positional_determinacy (max A.maxPrio 1) Set.univ
        (fun v _ => hprio v rfl) (fun _ _ => Set.toFinite _)
    have hmem : vState A (ρ []) ∈ W₀ ∪ W₁ := by rw [hunion]; trivial
    rcases hmem with h0 | h1
    · exact ⟨σ₀, W₀, hS₀, h0⟩
    · exfalso
      -- Build branch `π : ℕ → Bool` following Adam's positional strategy `σ₁` using `Nat.rec`!
      have hmv_pair : ∀ w, G.toPGame.move (vState A (ρ w)) (vPair A (ρ (w ++ [false])) (ρ (w ++ [true]))) := by
        intro w
        have htr_mem : (ρ (w ++ [false]), ρ (w ++ [true])) ∈ (List.finRange m).flatMap (A.trans (ρ w)) :=
          List.mem_flatMap.2 ⟨T w, List.mem_finRange _, hρtr w⟩
        have hmap_mem : vPair A (ρ (w ++ [false])) (ρ (w ++ [true])) ∈
            ((List.finRange m).flatMap (A.trans (ρ w))).map fun (qL, qR) => vPair A qL qR :=
          List.mem_map.2 ⟨_, htr_mem, rfl⟩
        have hne : (((List.finRange m).flatMap (A.trans (ρ w))).map
            fun (qL, qR) => vPair A qL qR).isEmpty = false :=
          List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hmap_mem)
        simp only [FinPGame.toPGame, G, emptinessGame, vState, (ρ w).isLt, ↓reduceDIte,
          hne, Bool.false_eq_true, ↓reduceIte]
        exact hmap_mem
      let stepBranch (prev : { w : List Bool // vState A (ρ w) ∈ W₁ }) :
          { w : List Bool // vState A (ρ w) ∈ W₁ } :=
        have hpW : vPair A (ρ (prev.1 ++ [false])) (ρ (prev.1 ++ [true])) ∈ W₁ :=
          hS₁.2.2.1 _ prev.2 (by simp [FinPGame.toPGame, G, emptinessGame, vState]) _ trivial (hmv_pair prev.1)
        have hσ₁ := hS₁.2.1 _ hpW (by simp only [FinPGame.toPGame, G, emptinessGame, vPair, decide_eq_false_iff_not]; omega)
        have hch : σ₁ (vPair A (ρ (prev.1 ++ [false])) (ρ (prev.1 ++ [true]))) =
              vState A (ρ (prev.1 ++ [false])) ∨
            σ₁ (vPair A (ρ (prev.1 ++ [false])) (ρ (prev.1 ++ [true]))) =
              vState A (ρ (prev.1 ++ [true])) := by
          simpa [FinPGame.toPGame, G, emptinessGame_moves_vPair] using hσ₁.2
        if hL : σ₁ (vPair A (ρ (prev.1 ++ [false])) (ρ (prev.1 ++ [true]))) =
            vState A (ρ (prev.1 ++ [false])) then
          ⟨prev.1 ++ [false], hL ▸ hσ₁.1⟩
        else
          ⟨prev.1 ++ [true], (hch.resolve_left hL) ▸ hσ₁.1⟩
      let branchRec : (n : ℕ) → { w : List Bool // vState A (ρ w) ∈ W₁ } :=
        Nat.rec ⟨[], h1⟩ (fun _ prev => stepBranch prev)
      let π (n : ℕ) : Bool :=
        if σ₁ (vPair A (ρ ((branchRec n).1 ++ [false])) (ρ ((branchRec n).1 ++ [true]))) =
            vState A (ρ ((branchRec n).1 ++ [false])) then false else true
      have hpref : ∀ n, branchPrefix π n = (branchRec n).1 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          simp only [branchPrefix, ih, π]
          change (branchRec n).1 ++ [if σ₁ (vPair A (ρ ((branchRec n).1 ++ [false]))
              (ρ ((branchRec n).1 ++ [true]))) = vState A (ρ ((branchRec n).1 ++ [false]))
            then false else true] = (stepBranch (branchRec n)).1
          by_cases hL : σ₁ (vPair A (ρ ((branchRec n).1 ++ [false])) (ρ ((branchRec n).1 ++ [true]))) =
              vState A (ρ ((branchRec n).1 ++ [false]))
          · simp only [stepBranch, hL, ↓reduceIte, ↓reduceDIte]
          · simp only [stepBranch, hL, ↓reduceIte, ↓reduceDIte]
      -- Build the alternating play `play` consistent with `σ₁`!
      let play (k : ℕ) : Fin (A.size + A.size * A.size + 1) :=
        if k % 2 = 0 then vState A (ρ (branchPrefix π (k / 2)))
        else vPair A (ρ (branchPrefix π (k / 2) ++ [false])) (ρ (branchPrefix π (k / 2) ++ [true]))
      have hplay_W : ∀ k, play k ∈ W₁ := fun k => by
        simp only [play]
        split_ifs with h
        · rw [hpref]; exact (branchRec _).2
        · exact hS₁.2.2.1 _ (hpref (k / 2) ▸ (branchRec _).2)
            (by simp [FinPGame.toPGame, G, emptinessGame, vState]) _ trivial (hmv_pair _)
      have hplay_mv : ∀ k, G.toPGame.move (play k) (play (k + 1)) := fun k => by
        rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hk : k = 2 * n := by omega
          subst hk
          have hk1 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * n + 1) / 2 = n := by omega
          have hdiv0 : (2 * n) / 2 = n := by omega
          simp only [play, Nat.mul_mod_right, ↓reduceIte, hk1, hdiv, hdiv0]
          exact hmv_pair _
        · subst hn
          have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hk1 : (2 * n + 1 + 1) % 2 = 0 := by omega
          have hdiv0 : (2 * n + 1) / 2 = n := by omega
          have hdiv1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
          simp only [play, hk0, hk1, ↓reduceIte, hdiv0, hdiv1, branchPrefix]
          cases π n <;> simp [FinPGame.toPGame, G, emptinessGame_moves_vPair]
      have hplay_σ₁ : ∀ k, G.toPGame.owner (play k) = false → play (k + 1) = σ₁ (play k) := fun k hown => by
        rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hk : k = 2 * n := by omega
          subst hk
          simp only [play, Nat.mul_mod_right, ↓reduceIte] at hown
          simp [FinPGame.toPGame, G, emptinessGame, vState] at hown
        · subst hn
          have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hk1 : (2 * n + 1 + 1) % 2 = 0 := by omega
          have hdiv0 : (2 * n + 1) / 2 = n := by omega
          have hdiv1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
          simp only [play, hk0, hk1, ↓reduceIte, hdiv0, hdiv1, branchPrefix, hpref n]
          have hpW : vPair A (ρ ((branchRec n).1 ++ [false])) (ρ ((branchRec n).1 ++ [true])) ∈ W₁ :=
            hS₁.2.2.1 _ (branchRec n).2 (by simp [FinPGame.toPGame, G, emptinessGame, vState])
              _ trivial (hmv_pair _)
          have hσ₁_mv := (hS₁.2.1 _ hpW (by simp only [FinPGame.toPGame, G, emptinessGame, vPair, decide_eq_false_iff_not]; omega)).2
          have hch : σ₁ (vPair A (ρ ((branchRec n).1 ++ [false])) (ρ ((branchRec n).1 ++ [true]))) =
                vState A (ρ ((branchRec n).1 ++ [false])) ∨
              σ₁ (vPair A (ρ ((branchRec n).1 ++ [false])) (ρ ((branchRec n).1 ++ [true]))) =
                vState A (ρ ((branchRec n).1 ++ [true])) := by
            simpa [FinPGame.toPGame, G, emptinessGame_moves_vPair] using hσ₁_mv
          simp only [π]
          split_ifs with hL
          · exact hL.symm
          · exact (hch.resolve_left hL).symm
      have hadam := hS₁.2.2.2 play hplay_W hplay_mv hplay_σ₁
      simp only [Bool.false_eq_true, ↓reduceIte, PGame.AdamWinsPlay] at hadam
      have heve : G.toPGame.EveWinsPlay play :=
        (max_inf_often_interleave_zero (fun n => A.prio (ρ (branchPrefix π n)))
          (fun k => G.toPGame.prio (play k)) (fun n => A.prio_le _)
          (fun n => by simp [play, FinPGame.toPGame, G, emptinessGame, vState])
          (fun n => by
            have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * n + 1) / 2 = n := by omega
            simp only [play, hodd, ↓reduceIte, hdiv]
            have hlt1 : ¬ (vPair A (ρ (branchPrefix π n ++ [false])) (ρ (branchPrefix π n ++ [true]))).val < A.size := by
              simp only [vPair]; omega
            have hlt2 : (vPair A (ρ (branchPrefix π n ++ [false])) (ρ (branchPrefix π n ++ [true]))).val <
                A.size + A.size * A.size := by
              simp only [vPair]
              have h1 := (ρ (branchPrefix π n ++ [false])).isLt
              have h2 := (ρ (branchPrefix π n ++ [true])).isLt
              calc A.size + (ρ (branchPrefix π n ++ [false])).val * A.size + (ρ (branchPrefix π n ++ [true])).val
                  < A.size + (ρ (branchPrefix π n ++ [false])).val * A.size + A.size := Nat.add_lt_add_left h2 _
                _ = A.size + ((ρ (branchPrefix π n ++ [false])).val + 1) * A.size := by ring
                _ ≤ A.size + A.size * A.size := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _
            simp [FinPGame.toPGame, G, emptinessGame, hlt1, hlt2])).2 (hρacc π)
      have := (G.toPGame.eveWins_iff_not_adamWins (fun v => hprio v rfl) play).1 heve
      exact this hadam

/-! ### Computable NPTA Complementation via Dual Game + Piterman Determinization -/

/-- A bipartite directed graph on `Fin n × Fin n`, represented computably as `List Bool` of length `n * n`. -/
abbrev EdgeGraph := List Bool

def eEmpty (n : ℕ) : EdgeGraph := List.replicate (n * n) false

def eMem {n : ℕ} (E : EdgeGraph) (q q' : Fin n) : Bool :=
  E.getD (q.val * n + q'.val) false

def eAdd (n : ℕ) (E : EdgeGraph) (q q' : Fin n) : EdgeGraph :=
  E.set (q.val * n + q'.val) true

private theorem eIdx_lt {n : ℕ} (q q' : Fin n) : q.val * n + q'.val < n * n := by
  calc q.val * n + q'.val
      < q.val * n + n := Nat.add_lt_add_left q'.isLt _
    _ = (q.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ q.isLt

private theorem eIdx_inj {n : ℕ} {q₁ q₁' q₂ q₂' : Fin n}
    (h : q₁.val * n + q₁'.val = q₂.val * n + q₂'.val) : q₁ = q₂ ∧ q₁' = q₂' := by
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.isLt
  have hq : q₁.val = q₂.val := by
    have h1 : (q₁.val * n + q₁'.val) / n = q₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt q₁'.isLt, Nat.add_zero]
    have h2 : (q₂.val * n + q₂'.val) / n = q₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt q₂'.isLt, Nat.add_zero]
    rw [← h1, h, h2]
  have hq' : q₁'.val = q₂'.val := by rw [hq] at h; omega
  exact ⟨Fin.ext hq, Fin.ext hq'⟩

private theorem length_eEmpty (n : ℕ) : (eEmpty n).length = n * n := List.length_replicate

private theorem length_eAdd (n : ℕ) (E : EdgeGraph) (q q' : Fin n) :
    (eAdd n E q q').length = E.length := List.length_set

private theorem eMem_eEmpty {n : ℕ} (q q' : Fin n) : eMem (eEmpty n) q q' = false := by
  have hlt := eIdx_lt q q'
  simp [eMem, eEmpty, List.getD_eq_getElem?_getD, hlt]

private theorem eMem_eAdd {n : ℕ} {E : EdgeGraph} (hlen : E.length = n * n)
    (q₁ q₁' q₂ q₂' : Fin n) :
    eMem (eAdd n E q₁ q₁') q₂ q₂' = (decide (q₂ = q₁ ∧ q₂' = q₁') || eMem E q₂ q₂') := by
  have h1 := eIdx_lt q₁ q₁'
  have h2 := eIdx_lt q₂ q₂'
  simp only [eMem, eAdd, List.getD_eq_getElem?_getD, List.length_set, hlen, h2, List.getElem?_eq_getElem,
    Option.getD_some]
  by_cases heq : q₂.val * n + q₂'.val = q₁.val * n + q₁'.val
  · obtain ⟨rfl, rfl⟩ := eIdx_inj heq
    simp [List.getElem_set_self]
  · have hne : ¬ (q₂ = q₁ ∧ q₂' = q₁') := fun ⟨h1, h2⟩ => heq (by rw [h1, h2])
    simp [List.getElem_set_ne (Ne.symm heq), hne]

/-- All local `(eL, eR)` edge-graph pairs achievable by Eve's choices on letter `a`. -/
def eveMovesForLetter {m : ℕ} (A : NPTA (Fin m)) (a : Fin m) :
    List (EdgeGraph × EdgeGraph) :=
  let allTrans : List (Fin A.size × Fin A.size × Fin A.size) :=
    (List.finRange A.size).flatMap fun q =>
      (A.trans q a).map fun (qL, qR) => (q, qL, qR)
  allTrans.foldl (fun acc (q, qL, qR) =>
    (acc.flatMap fun (eL, eR) =>
      [(eAdd A.size eL q qL, eR), (eL, eAdd A.size eR q qR)]).dedup)
    [(eEmpty A.size, eEmpty A.size)]

private theorem eveMovesForLetter_nonempty {m : ℕ} (A : NPTA (Fin m)) (a : Fin m) :
    eveMovesForLetter A a ≠ [] := by
  have hgen : ∀ (ts : List (Fin A.size × Fin A.size × Fin A.size)) (acc : List (EdgeGraph × EdgeGraph)),
      acc ≠ [] →
      ts.foldl (fun acc (q, qL, qR) =>
        (acc.flatMap fun (eL, eR) =>
          [(eAdd A.size eL q qL, eR), (eL, eAdd A.size eR q qR)]).dedup) acc ≠ [] := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons t rest ih =>
      rcases t with ⟨q, qL, qR⟩
      intro acc hne
      apply ih
      cases acc with
      | nil => exact absurd rfl hne
      | cons p ps =>
        intro hemp
        have hmem : (eAdd A.size p.1 q qL, p.2) ∈
            ((p :: ps).flatMap fun (eL, eR) =>
              [(eAdd A.size eL q qL, eR), (eL, eAdd A.size eR q qR)]).dedup := by
          rw [List.mem_dedup, List.mem_flatMap]
          exact ⟨p, List.mem_cons_self .., List.mem_cons_self ..⟩
        have : (eAdd A.size p.1 q qL, p.2) ∈ ([] : List (EdgeGraph × EdgeGraph)) := hemp ▸ hmem
        cases this
  exact hgen _ _ (List.cons_ne_nil _ _)

private theorem eveMovesForLetter_sound {m : ℕ} (A : NPTA (Fin m)) (a : Fin m) :
    ∀ p ∈ eveMovesForLetter A a,
      p.1.length = A.size * A.size ∧ p.2.length = A.size * A.size ∧
      ∀ q qL qR, (qL, qR) ∈ A.trans q a → eMem p.1 q qL = true ∨ eMem p.2 q qR = true := by
  have hgen : ∀ (ts : List (Fin A.size × Fin A.size × Fin A.size)) (acc : List (EdgeGraph × EdgeGraph))
      (done : List (Fin A.size × Fin A.size × Fin A.size)),
      (∀ p ∈ acc, p.1.length = A.size * A.size ∧ p.2.length = A.size * A.size ∧
        ∀ t ∈ done, eMem p.1 t.1 t.2.1 = true ∨ eMem p.2 t.1 t.2.2 = true) →
      ∀ p ∈ ts.foldl (fun acc (q, qL, qR) =>
        (acc.flatMap fun (eL, eR) =>
          [(eAdd A.size eL q qL, eR), (eL, eAdd A.size eR q qR)]).dedup) acc,
        p.1.length = A.size * A.size ∧ p.2.length = A.size * A.size ∧
        ∀ t ∈ done ++ ts, eMem p.1 t.1 t.2.1 = true ∨ eMem p.2 t.1 t.2.2 = true := by
    intro ts
    induction ts with
    | nil =>
      intro acc done h p hp
      simpa using h p hp
    | cons x rest ih =>
      intro acc done h p hp
      simp only [List.foldl_cons] at hp
      have hnext : ∀ p' ∈ (acc.flatMap fun (eL, eR) =>
          [(eAdd A.size eL x.1 x.2.1, eR), (eL, eAdd A.size eR x.1 x.2.2)]).dedup,
          p'.1.length = A.size * A.size ∧ p'.2.length = A.size * A.size ∧
          ∀ t ∈ x :: done, eMem p'.1 t.1 t.2.1 = true ∨ eMem p'.2 t.1 t.2.2 = true := by
        intro p' hp'
        rw [List.mem_dedup, List.mem_flatMap] at hp'
        obtain ⟨⟨eL, eR⟩, hmem, hp'_mem⟩ := hp'
        obtain ⟨hL, hR, hdone⟩ := h (eL, eR) hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'_mem
        rcases hp'_mem with rfl | rfl
        · refine ⟨by rw [length_eAdd, hL], hR, fun t ht => ?_⟩
          rcases List.mem_cons.1 ht with rfl | ht'
          · exact Or.inl (by rw [eMem_eAdd hL]; simp)
          · rcases hdone t ht' with h1 | h2
            · exact Or.inl (by rw [eMem_eAdd hL, h1]; simp)
            · exact Or.inr h2
        · refine ⟨hL, by rw [length_eAdd, hR], fun t ht => ?_⟩
          rcases List.mem_cons.1 ht with rfl | ht'
          · exact Or.inr (by rw [eMem_eAdd hR]; simp)
          · rcases hdone t ht' with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (by rw [eMem_eAdd hR, h2]; simp)
      have hres := ih _ (x :: done) hnext p hp
      refine ⟨hres.1, hres.2.1, fun t ht => hres.2.2 t ?_⟩
      rw [List.mem_append, List.mem_cons] at ht ⊢
      rcases ht with hd | (rfl | hr)
      · exact Or.inl (Or.inr hd)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hr
  intro p hp
  have hres := hgen _ [(eEmpty A.size, eEmpty A.size)] []
    (fun p' hp' => by
      simp only [List.mem_singleton] at hp'; subst hp'
      exact ⟨length_eEmpty _, length_eEmpty _, fun _ h => by cases h⟩) p hp
  refine ⟨hres.1, hres.2.1, fun q qL qR htr => hres.2.2 (q, qL, qR) ?_⟩
  simp only [List.nil_append, List.mem_flatMap, List.mem_map]
  exact ⟨q, List.mem_finRange q, (qL, qR), htr, rfl⟩

private theorem eveMovesForLetter_complete {m : ℕ} (A : NPTA (Fin m)) (a : Fin m)
    (c : Fin A.size → Fin A.size → Fin A.size → Bool) :
    ∃ p ∈ eveMovesForLetter A a,
      (∀ q q', eMem p.1 q q' = true → ∃ qR, (q', qR) ∈ A.trans q a ∧ c q q' qR = false) ∧
      (∀ q q', eMem p.2 q q' = true → ∃ qL, (qL, q') ∈ A.trans q a ∧ c q qL q' = true) := by
  have hgen : ∀ (ts : List (Fin A.size × Fin A.size × Fin A.size)) (acc : List (EdgeGraph × EdgeGraph)),
      (∀ t ∈ ts, (t.2.1, t.2.2) ∈ A.trans t.1 a) →
      (∃ p ∈ acc, p.1.length = A.size * A.size ∧ p.2.length = A.size * A.size ∧
        (∀ q q', eMem p.1 q q' = true → ∃ qR, (q', qR) ∈ A.trans q a ∧ c q q' qR = false) ∧
        (∀ q q', eMem p.2 q q' = true → ∃ qL, (qL, q') ∈ A.trans q a ∧ c q qL q' = true)) →
      ∃ p ∈ ts.foldl (fun acc (q, qL, qR) =>
        (acc.flatMap fun (eL, eR) =>
          [(eAdd A.size eL q qL, eR), (eL, eAdd A.size eR q qR)]).dedup) acc,
        p.1.length = A.size * A.size ∧ p.2.length = A.size * A.size ∧
        (∀ q q', eMem p.1 q q' = true → ∃ qR, (q', qR) ∈ A.trans q a ∧ c q q' qR = false) ∧
        (∀ q q', eMem p.2 q q' = true → ∃ qL, (qL, q') ∈ A.trans q a ∧ c q qL q' = true) := by
    intro ts
    induction ts with
    | nil => intro acc _ h; exact h
    | cons x rest ih =>
      intro acc hts ⟨⟨eL, eR⟩, hp_mem, hL, hR, h1, h2⟩
      simp only [List.foldl_cons]
      apply ih _ (fun t ht => hts t (List.mem_cons_of_mem x ht))
      have hx_tr : (x.2.1, x.2.2) ∈ A.trans x.1 a := hts x (List.mem_cons_self ..)
      cases hc : c x.1 x.2.1 x.2.2 with
      | false =>
        refine ⟨(eAdd A.size eL x.1 x.2.1, eR), ?_, by rw [length_eAdd, hL], hR, ?_, h2⟩
        · rw [List.mem_dedup, List.mem_flatMap]
          exact ⟨(eL, eR), hp_mem, List.mem_cons_self ..⟩
        · intro q q' hmem
          rw [eMem_eAdd hL] at hmem
          rcases Eq.mp (Bool.or_eq_true _ _) hmem with heq | hold
          · obtain ⟨rfl, rfl⟩ := of_decide_eq_true heq
            exact ⟨x.2.2, hx_tr, hc⟩
          · exact h1 q q' hold
      | true =>
        refine ⟨(eL, eAdd A.size eR x.1 x.2.2), ?_, hL, by rw [length_eAdd, hR], h1, ?_⟩
        · rw [List.mem_dedup, List.mem_flatMap]
          exact ⟨(eL, eR), hp_mem, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
        · intro q q' hmem
          rw [eMem_eAdd hR] at hmem
          rcases Eq.mp (Bool.or_eq_true _ _) hmem with heq | hold
          · obtain ⟨rfl, rfl⟩ := of_decide_eq_true heq
            exact ⟨x.2.1, hx_tr, hc⟩
          · exact h2 q q' hold
  have hts : ∀ t ∈ (List.finRange A.size).flatMap (fun q => (A.trans q a).map fun (qL, qR) => (q, qL, qR)),
      (t.2.1, t.2.2) ∈ A.trans t.1 a := by
    intro t ht
    rw [List.mem_flatMap] at ht
    obtain ⟨q, _, ht'⟩ := ht
    rw [List.mem_map] at ht'
    obtain ⟨⟨qL, qR⟩, htr, rfl⟩ := ht'
    exact htr
  obtain ⟨p, hp, _, _, h1, h2⟩ := hgen _ [(eEmpty A.size, eEmpty A.size)] hts
    ⟨(eEmpty A.size, eEmpty A.size), List.mem_singleton_self _, length_eEmpty _, length_eEmpty _,
      (fun q q' h => by rw [eMem_eEmpty] at h; cases h),
      (fun q q' h => by rw [eMem_eEmpty] at h; cases h)⟩
  exact ⟨p, hp, h1, h2⟩

/-- The NPW that detects a BAD (i.e. even max-priority) branch of `A` through edge graphs `edgeList`. -/
def badBranchNPW {m : ℕ} (A : NPTA (Fin m)) (edgeList : List EdgeGraph) :
    NPW (Fin edgeList.length) where
  size := A.size
  init := A.init
  trans q idx := (List.finRange A.size).filter fun q' => eMem (edgeList.get idx) q q'
  prio := A.prio
  maxPrio := A.maxPrio
  prio_le := A.prio_le

/-- Computable complementation of an `NPTA (Fin m)` via dualization + Piterman determinization! -/
def NPTA.complement {m : ℕ} (A : NPTA (Fin m)) : NPTA (Fin m) :=
  let allPairs := (List.finRange m).flatMap (eveMovesForLetter A)
  let edgeList := (allPairs.flatMap fun p => [p.1, p.2]).dedup
  if hne : edgeList.length = 0 then
    { size := 0, init := [], trans := fun q _ => Fin.elim0 q,
      prio := fun q => Fin.elim0 q, maxPrio := 0, prio_le := fun q => Fin.elim0 q }
  else
    let D := nbwToDPW (npwToNBW (badBranchNPW A edgeList))
    let idxOf (E : EdgeGraph) : Fin edgeList.length :=
      let i := edgeList.idxOf E
      if h : i < edgeList.length then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hne⟩
    { size := D.size
      init := [D.init]
      trans := fun q a =>
        (eveMovesForLetter A a).map fun (eL, eR) => (D.step q (idxOf eL), D.step q (idxOf eR))
      prio := fun q => D.prio q + 1
      maxPrio := D.maxPrio + 1
      prio_le := fun q => Nat.succ_le_succ (D.prio_le q) }

/-- Vertices of the dual acceptance game of `A` on tree `T`. -/
private inductive DualVtx (n : ℕ) : Type
  | start : DualVtx n
  | node (w : List Bool) (q : Fin n) : DualVtx n
  | choice (w : List Bool) (q qL qR : Fin n) : DualVtx n

/-- The dual acceptance game of `A` on tree `T`: Adam tries to build an accepting run of `A` on `T`,
    while Eve tries to refute it by choosing a branch direction at every transition. -/
private def dualGame {α : Type} (A : NPTA α) (T : BinTree α) : PGame (DualVtx A.size) where
  owner
    | .start => false
    | .node _ _ => false
    | .choice _ _ _ _ => true
  move
    | .start, .node [] q₀ => q₀ ∈ A.init
    | .node w q, .choice w' q' qL qR => w' = w ∧ q' = q ∧ (qL, qR) ∈ A.trans q (T w)
    | .choice w _ qL qR, .node w' q' =>
        (w' = w ++ [false] ∧ q' = qL) ∨ (w' = w ++ [true] ∧ q' = qR)
    | _, _ => False
  prio
    | .start => 0
    | .node _ q => A.prio q + 1
    | .choice _ _ _ _ => 0

private theorem dualGame_finite_moves {α : Type} (A : NPTA α) (T : BinTree α) (v : DualVtx A.size) :
    {w ∈ (Set.univ : Set (DualVtx A.size)) | (dualGame A T).move v w}.Finite := by
  cases v with
  | start =>
    refine Set.Finite.subset (s := (fun q => DualVtx.node [] q) '' (Set.univ : Set (Fin A.size)))
      (Set.finite_univ.image _) ?_
    rintro w ⟨_, hw⟩
    cases w with
    | node ws q =>
      cases ws with
      | nil => exact ⟨q, trivial, rfl⟩
      | cons _ _ => exact False.elim hw
    | _ => exact False.elim hw
  | node w q =>
    refine Set.Finite.subset
      (s := (fun p : Fin A.size × Fin A.size => DualVtx.choice w q p.1 p.2) '' Set.univ)
      (Set.finite_univ.image _) ?_
    rintro u ⟨_, hu⟩
    cases u with
    | choice w' q' qL qR =>
      obtain ⟨rfl, rfl, _⟩ := hu
      exact ⟨(qL, qR), trivial, rfl⟩
    | _ => exact False.elim hu
  | choice w q qL qR =>
    refine Set.Finite.subset (s := {DualVtx.node (w ++ [false]) qL, DualVtx.node (w ++ [true]) qR})
      (by simp) ?_
    rintro u ⟨_, hu⟩
    cases u with
    | node w' q' =>
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    | _ => exact False.elim hu

private theorem dualGame_adam_iff_accepts {α : Type} (A : NPTA α) (T : BinTree α) :
    (dualGame A T).PosWin Set.univ false .start ↔ A.Accepts T := by
  classical
  constructor
  · rintro ⟨τ, W, hstrat, hstart_W⟩
    have h0 := hstrat.2.1 .start hstart_W rfl
    have hq₀_ex : ∃ q₀ ∈ A.init, τ .start = .node [] q₀ := by
      cases h : τ .start with
      | node ws q₀ =>
        cases ws with
        | nil =>
          have hmv := h0.2; rw [h] at hmv; exact ⟨q₀, hmv, rfl⟩
        | cons _ _ => have hmv := h0.2; rw [h] at hmv; exact False.elim hmv
      | _ => have hmv := h0.2; rw [h] at hmv; exact False.elim hmv
    obtain ⟨q₀, hq₀_init, hτ0⟩ := hq₀_ex
    have hq₀_W : DualVtx.node [] q₀ ∈ W := hτ0 ▸ h0.1
    have hstep_W : ∀ w q, DualVtx.node w q ∈ W →
        ∃ qL qR, (qL, qR) ∈ A.trans q (T w) ∧ τ (.node w q) = .choice w q qL qR ∧
          DualVtx.node (w ++ [false]) qL ∈ W ∧ DualVtx.node (w ++ [true]) qR ∈ W := by
      intro w q hqW
      have h1 := hstrat.2.1 (.node w q) hqW rfl
      cases h : τ (.node w q) with
      | choice w' q' qL qR =>
        have hmv := h1.2; rw [h] at hmv
        obtain ⟨hw, hq, htr⟩ := hmv
        subst w'; subst q'
        have hcW : DualVtx.choice w q qL qR ∈ W := h ▸ h1.1
        have hL := hstrat.2.2.1 _ hcW (by simp [dualGame]) (.node (w ++ [false]) qL) trivial (Or.inl ⟨rfl, rfl⟩)
        have hR := hstrat.2.2.1 _ hcW (by simp [dualGame]) (.node (w ++ [true]) qR) trivial (Or.inr ⟨rfl, rfl⟩)
        exact ⟨qL, qR, htr, rfl, hL, hR⟩
      | _ => have hmv := h1.2; rw [h] at hmv; exact False.elim hmv
    -- Build `(ρ w, hρW w)` by `List.rec` on `w.reverse`
    let buildRun : (w : List Bool) → { q : Fin A.size // DualVtx.node w.reverse q ∈ W } :=
      List.rec ⟨q₀, hq₀_W⟩ (fun b rest prev =>
        let hex := hstep_W rest.reverse prev.1 prev.2
        match b with
        | true =>
          ⟨Classical.choose (Classical.choose_spec hex),
            by simpa [List.reverse_cons] using (Classical.choose_spec (Classical.choose_spec hex)).2.2.2⟩
        | false =>
          ⟨Classical.choose hex,
            by simpa [List.reverse_cons] using (Classical.choose_spec (Classical.choose_spec hex)).2.2.1⟩)
    let ρ (w : List Bool) : Fin A.size := (buildRun w.reverse).1
    have hρW : ∀ w, DualVtx.node w (ρ w) ∈ W := fun w => by
      have := (buildRun w.reverse).2; simpa using this
    have hρ_step : ∀ w, (ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.trans (ρ w) (T w) ∧
        τ (.node w (ρ w)) = .choice w (ρ w) (ρ (w ++ [false])) (ρ (w ++ [true])) := by
      intro w
      have hrevF : (w ++ [false]).reverse = false :: w.reverse := by simp
      have hrevT : (w ++ [true]).reverse = true :: w.reverse := by simp
      have hspec := Classical.choose_spec (Classical.choose_spec (hstep_W w (ρ w) (hρW w)))
      have hF : ρ (w ++ [false]) = Classical.choose (hstep_W w (ρ w) (hρW w)) := by
        have h1 : ρ (w ++ [false]) = (buildRun (false :: w.reverse)).1 :=
          congrArg (fun x => (buildRun x).1) hrevF
        rw [h1]
        change Classical.choose (hstep_W w.reverse.reverse (buildRun w.reverse).1 (buildRun w.reverse).2) =
          Classical.choose (hstep_W w (ρ w) (hρW w))
        congr 1; simp only [List.reverse_reverse]; rfl
      have hT : ρ (w ++ [true]) = Classical.choose (Classical.choose_spec (hstep_W w (ρ w) (hρW w))) := by
        have h1 : ρ (w ++ [true]) = (buildRun (true :: w.reverse)).1 :=
          congrArg (fun x => (buildRun x).1) hrevT
        rw [h1]
        change Classical.choose (Classical.choose_spec (hstep_W w.reverse.reverse (buildRun w.reverse).1 (buildRun w.reverse).2)) =
          Classical.choose (Classical.choose_spec (hstep_W w (ρ w) (hρW w)))
        congr 1; simp only [List.reverse_reverse]; rfl
      rw [hF, hT]
      exact ⟨hspec.1, hspec.2.1⟩
    refine ⟨ρ, hq₀_init, fun w => (hρ_step w).1, fun π => ?_⟩
    -- Build the infinite play from `.node [] (ρ [])` along branch `π`!
    let play (k : ℕ) : DualVtx A.size :=
      if k % 2 = 0 then .node (branchPrefix π (k / 2)) (ρ (branchPrefix π (k / 2)))
      else .choice (branchPrefix π (k / 2)) (ρ (branchPrefix π (k / 2)))
            (ρ (branchPrefix π (k / 2) ++ [false])) (ρ (branchPrefix π (k / 2) ++ [true]))
    have hplay_W : ∀ k, play k ∈ W := fun k => by
      simp only [play]
      split_ifs with h
      · exact hρW _
      · rw [← (hρ_step (branchPrefix π (k / 2))).2]
        exact (hstrat.2.1 _ (hρW _) rfl).1
    have hplay_mv : ∀ k, (dualGame A T).move (play k) (play (k + 1)) := fun k => by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hk : k = 2 * n := by omega
        subst hk
        have hk1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        have hdiv0 : (2 * n) / 2 = n := by omega
        simp only [play, Nat.mul_mod_right, ↓reduceIte, hk1, hdiv, hdiv0]
        exact ⟨rfl, rfl, (hρ_step _).1⟩
      · subst hn
        have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hk1 : (2 * n + 1 + 1) % 2 = 0 := by omega
        have hdiv0 : (2 * n + 1) / 2 = n := by omega
        have hdiv1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
        simp only [play, hk0, hk1, ↓reduceIte, hdiv0, hdiv1, branchPrefix]
        cases π n
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hplay_τ : ∀ k, (dualGame A T).owner (play k) = false → play (k + 1) = τ (play k) := fun k hown => by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hk : k = 2 * n := by omega
        subst hk
        have hk1 : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        have hdiv0 : (2 * n) / 2 = n := by omega
        simp only [play, Nat.mul_mod_right, ↓reduceIte, hk1, hdiv, hdiv0]
        exact ((hρ_step _).2).symm
      · subst hn
        have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
        simp only [play, hk0, ↓reduceIte, dualGame] at hown
        cases hown
    have hadam := hstrat.2.2.2 play hplay_W hplay_mv hplay_τ
    simp only [Bool.false_eq_true, ↓reduceIte, PGame.AdamWinsPlay] at hadam
    exact (max_inf_often_interleave_succ_zero (fun n => A.prio (ρ (branchPrefix π n)))
      (fun k => (dualGame A T).prio (play k)) (fun n => A.prio_le _)
      (fun n => by simp [play, dualGame])
      (fun n => by
        have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [play, hodd, ↓reduceIte, hdiv, dualGame])).1 hadam
  · rintro ⟨ρ, hρ0, hρtr, hρacc⟩
    let W : Set (DualVtx A.size) :=
      {.start} ∪ {v | ∃ w, v = .node w (ρ w)} ∪
      {v | ∃ w, v = .choice w (ρ w) (ρ (w ++ [false])) (ρ (w ++ [true]))}
    let τ : DualVtx A.size → DualVtx A.size
      | .start => .node [] (ρ [])
      | .node w _ => .choice w (ρ w) (ρ (w ++ [false])) (ρ (w ++ [true]))
      | v => v
    refine ⟨τ, W, ⟨Set.subset_univ _, ?_, ?_, ?_⟩, Or.inl (Or.inl rfl)⟩
    · intro v hv hown
      rcases hv with (rfl | ⟨w, rfl⟩) | ⟨w, rfl⟩
      · exact ⟨Or.inl (Or.inr ⟨[], rfl⟩), hρ0⟩
      · exact ⟨Or.inr ⟨w, rfl⟩, ⟨rfl, rfl, hρtr w⟩⟩
      · simp [dualGame] at hown
    · intro v hv hown u _ hmv
      rcases hv with (rfl | ⟨w, rfl⟩) | ⟨w, rfl⟩
      · simp [dualGame] at hown
      · simp [dualGame] at hown
      · cases u with
        | node w' q' =>
          rcases hmv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inr ⟨w ++ [false], rfl⟩)
          · exact Or.inl (Or.inr ⟨w ++ [true], rfl⟩)
        | _ => exact False.elim hmv
    · intro play hplay_W hplay_mv hplay_τ
      simp only [Bool.false_eq_true, ↓reduceIte, PGame.AdamWinsPlay]
      -- Find a `k₀ ∈ {0, 1, 2}` where `play k₀ = .node w₀ (ρ w₀)`!
      -- Actually: if `play 0 = .start`, `play 1 = .node [] (ρ [])`;
      -- if `play 0 = .node w (ρ w)`, `k₀ = 0`; if `play 0 = .choice ...`, `play 1 = .node ...`!
      have hex_node : ∃ (k₀ : ℕ) (w₀ : List Bool), play k₀ = .node w₀ (ρ w₀) := by
        rcases hplay_W 0 with (h0 | ⟨w, h0⟩) | ⟨w, h0⟩
        · have h1 := hplay_τ 0 (by rw [h0]; rfl)
          rw [h0] at h1; exact ⟨1, [], h1⟩
        · exact ⟨0, w, h0⟩
        · have hmv := hplay_mv 0; rw [h0] at hmv
          cases h1 : play 1 with
          | node w' q' =>
            rw [h1] at hmv
            rcases hmv with ⟨hw, hq⟩ | ⟨hw, hq⟩
            · subst w'; subst q'; exact ⟨1, w ++ [false], h1⟩
            · subst w'; subst q'; exact ⟨1, w ++ [true], h1⟩
          | _ => rw [h1] at hmv; exact False.elim hmv
      obtain ⟨k₀, w₀, hk₀⟩ := hex_node
      -- From `k₀` onwards, `play (k₀ + 2 * n) = .node (w₀ ++ branchPrefix π n) (ρ ...)`!
      have hstep_node : ∀ n w, play (k₀ + 2 * n) = .node w (ρ w) →
          play (k₀ + 2 * n + 1) = .choice w (ρ w) (ρ (w ++ [false])) (ρ (w ++ [true])) ∧
          ∃ b : Bool, play (k₀ + 2 * (n + 1)) = .node (w ++ [b]) (ρ (w ++ [b])) := by
        intro n w hw
        have h1 : play (k₀ + 2 * n + 1) = .choice w (ρ w) (ρ (w ++ [false])) (ρ (w ++ [true])) := by
          have := hplay_τ (k₀ + 2 * n) (by rw [hw]; rfl)
          rw [hw] at this; exact this
        have hmv := hplay_mv (k₀ + 2 * n + 1)
        rw [h1] at hmv
        have hidx : k₀ + 2 * n + 1 + 1 = k₀ + 2 * (n + 1) := by omega
        rw [hidx] at hmv
        refine ⟨h1, ?_⟩
        cases h2 : play (k₀ + 2 * (n + 1)) with
        | node w' q' =>
          rw [h2] at hmv
          rcases hmv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
        | _ => rw [h2] at hmv; exact False.elim hmv
      let pathRec : (n : ℕ) → { w : List Bool // play (k₀ + 2 * n) = .node w (ρ w) } :=
        Nat.rec ⟨w₀, hk₀⟩ (fun n prev =>
          let hex := (hstep_node n prev.1 prev.2).2
          ⟨prev.1 ++ [Classical.choose hex], Classical.choose_spec hex⟩)
      -- Construct full branch `π : ℕ → Bool` starting with `w₀` then following `pathRec`!
      let π (i : ℕ) : Bool :=
        if h : i < w₀.length then w₀[i]
        else Classical.choose (hstep_node (i - w₀.length) (pathRec (i - w₀.length)).1
          (pathRec (i - w₀.length)).2).2
      have hpref_w₀ : ∀ j (hj : j ≤ w₀.length), branchPrefix π j = w₀.take j := by
        intro j
        induction j with
        | zero => intro _; simp [branchPrefix]
        | succ j ih =>
          intro hj
          have hjlt : j < w₀.length := by omega
          simp only [branchPrefix, ih (by omega), π, hjlt, ↓reduceDIte]
          exact (List.take_succ_eq_append_getElem hjlt).symm
      have hpref_full : ∀ n, branchPrefix π (w₀.length + n) = (pathRec n).1 := by
        intro n
        induction n with
        | zero =>
          exact (hpref_w₀ w₀.length le_rfl).trans (by simp [pathRec])
        | succ n ih =>
          have hnot : ¬ (w₀.length + n < w₀.length) := by omega
          have hsub : w₀.length + n - w₀.length = n := by omega
          have hadd : w₀.length + (n + 1) = (w₀.length + n) + 1 := by omega
          rw [hadd, branchPrefix, ih]
          simp only [π, hnot, ↓reduceDIte]
          congr 1; congr 1
          have : ∀ a b (hab : a = b),
              Classical.choose (hstep_node a (pathRec a).1 (pathRec a).2).2 =
              Classical.choose (hstep_node b (pathRec b).1 (pathRec b).2).2 := by
            intro a b hab; subst hab; rfl
          exact this _ _ hsub
      -- From `hρacc π`, get the even max-inf-often priority `p` along `branchPrefix π`, shift by `w₀.length`!
      obtain ⟨p, hpeven, hpinf, ⟨N₀, hN₀⟩⟩ := hρacc π
      have hpf_inf : ∀ N, ∃ n ≥ N, A.prio (ρ (pathRec n).1) = p := fun N => by
        obtain ⟨m, hm, hpm⟩ := hpinf (w₀.length + N)
        refine ⟨m - w₀.length, by omega, ?_⟩
        have hm_eq : w₀.length + (m - w₀.length) = m := by omega
        rw [← hpref_full (m - w₀.length), hm_eq]; exact hpm
      have hpf_bd : ∃ N, ∀ n ≥ N, A.prio (ρ (pathRec n).1) ≤ p := ⟨N₀, fun n hn => by
        rw [← hpref_full n]; exact hN₀ (w₀.length + n) (by omega)⟩
      have hshift_odd := (max_inf_often_interleave_succ_zero (fun n => A.prio (ρ (pathRec n).1))
        (fun j => (dualGame A T).prio (play (k₀ + j))) (fun n => A.prio_le _)
        (fun n => by
          have h := (pathRec n).2
          generalize (pathRec n).1 = w at h ⊢
          rw [h]; rfl)
        (fun n => by
          have h1 := (hstep_node n (pathRec n).1 (pathRec n).2).1
          have hidx : k₀ + (2 * n + 1) = k₀ + 2 * n + 1 := by omega
          rw [hidx, h1]; rfl)).2 ⟨p, hpeven, hpf_inf, hpf_bd⟩
      obtain ⟨q, hqodd, hqinf, ⟨Nq, hNq⟩⟩ := hshift_odd
      refine ⟨q, hqodd, fun N => ?_, k₀ + Nq, fun m hm => ?_⟩
      · obtain ⟨j, hj, hqj⟩ := hqinf N
        exact ⟨k₀ + j, by omega, hqj⟩
      · have h1 : m = k₀ + (m - k₀) := by omega
        rw [h1]; exact hNq (m - k₀) (by omega)

set_option maxHeartbeats 600000 in
/-- **NPTA Complementation Correctness Theorem**:
    `A.complement` accepts a binary tree `T` if and only if `A` does NOT accept `T`! -/
theorem NPTA.complement_iff {m : ℕ} (A : NPTA (Fin m)) (T : BinTree (Fin m)) :
    (A.complement).Accepts T ↔ ¬ A.Accepts T := by
  classical
  -- Since `T [] : Fin m`, we have `0 < m`, so `edgeList` is nonempty!
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (T []).isLt
  let allPairs := (List.finRange m).flatMap (eveMovesForLetter A)
  let edgeList := (allPairs.flatMap fun p => [p.1, p.2]).dedup
  have hedge_ne : edgeList.length ≠ 0 := by
    intro h0
    have hnil : edgeList = [] := List.eq_nil_of_length_eq_zero h0
    have hne_a := eveMovesForLetter_nonempty A (T [])
    cases h : eveMovesForLetter A (T []) with
    | nil => exact absurd h hne_a
    | cons p _ =>
      have hp_all : p ∈ allPairs := List.mem_flatMap.2 ⟨T [], List.mem_finRange _, h ▸ List.mem_cons_self ..⟩
      have he_mem : p.1 ∈ edgeList := by
        rw [List.mem_dedup, List.mem_flatMap]
        exact ⟨p, hp_all, List.mem_cons_self ..⟩
      rw [hnil] at he_mem; cases he_mem
  let D := nbwToDPW (npwToNBW (badBranchNPW A edgeList))
  let idxOf (E : EdgeGraph) : Fin edgeList.length :=
    let i := edgeList.idxOf E
    if h : i < edgeList.length then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hedge_ne⟩
  have hget_idxOf : ∀ a (p : EdgeGraph × EdgeGraph), p ∈ eveMovesForLetter A a →
      edgeList.get (idxOf p.1) = p.1 ∧ edgeList.get (idxOf p.2) = p.2 := by
    intro a p hp
    have hp_all : p ∈ allPairs := List.mem_flatMap.2 ⟨a, List.mem_finRange a, hp⟩
    have h1 : p.1 ∈ edgeList := by
      rw [List.mem_dedup, List.mem_flatMap]; exact ⟨p, hp_all, List.mem_cons_self ..⟩
    have h2 : p.2 ∈ edgeList := by
      rw [List.mem_dedup, List.mem_flatMap]
      exact ⟨p, hp_all, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    have hlt1 : edgeList.idxOf p.1 < edgeList.length := List.idxOf_lt_length_iff.2 h1
    have hlt2 : edgeList.idxOf p.2 < edgeList.length := List.idxOf_lt_length_iff.2 h2
    exact ⟨by simp only [idxOf, hlt1, ↓reduceDIte, List.get_eq_getElem]; exact List.getElem_idxOf hlt1,
           by simp only [idxOf, hlt2, ↓reduceDIte, List.get_eq_getElem]; exact List.getElem_idxOf hlt2⟩
  have hD_iff : ∀ w : ℕ → Fin edgeList.length, D.Accepts w ↔ (badBranchNPW A edgeList).Accepts w := fun w =>
    (nbwToDPW_iff (npwToNBW (badBranchNPW A edgeList)) w).trans (npwToNBW_iff (badBranchNPW A edgeList) w)
  -- By `dualGame_adam_iff_accepts` + `PGame.positional_determinacy`, `¬ A.Accepts T ↔ Eve wins dualGame A T`!
  have hnot_iff_eve : ¬ A.Accepts T ↔ (dualGame A T).PosWin Set.univ true .start := by
    rw [← dualGame_adam_iff_accepts A T]
    obtain ⟨W₀, W₁, σ₀, σ₁, hunion, hdisj, hS₀, hS₁⟩ :=
      (dualGame A T).positional_determinacy (A.maxPrio + 1) Set.univ
        (fun v _ => by
          cases v with
          | start => exact Nat.zero_le _
          | node _ q => exact Nat.succ_le_succ (A.prio_le q)
          | choice _ _ _ _ => exact Nat.zero_le _)
        (fun v _ => dualGame_finite_moves A T v)
    have hnot_both : ¬ ((dualGame A T).PosWin Set.univ true .start ∧
        (dualGame A T).PosWin Set.univ false .start) := by
      rintro ⟨⟨s₀, V₀, hV₀, hv₀⟩, ⟨s₁, V₁, hV₁, hv₁⟩⟩
      let next (x : DualVtx A.size) : DualVtx A.size := if (dualGame A T).owner x then s₀ x else s₁ x
      let play (k : ℕ) : DualVtx A.size := Nat.rec .start (fun _ x => next x) k
      have hplay_V : ∀ k, play k ∈ V₀ ∧ play k ∈ V₁ := fun k => by
        induction k with
        | zero => exact ⟨hv₀, hv₁⟩
        | succ k ih =>
          change next (play k) ∈ V₀ ∧ next (play k) ∈ V₁
          cases hown : (dualGame A T).owner (play k) with
          | true =>
            have h := hV₀.2.1 (play k) ih.1 hown
            exact ⟨by simp [next, hown, h.1],
              hV₁.2.2.1 (play k) ih.2 (by simp [hown]) _ trivial (by simp [next, hown, h.2])⟩
          | false =>
            have h := hV₁.2.1 (play k) ih.2 hown
            exact ⟨hV₀.2.2.1 (play k) ih.1 (by simp [hown]) _ trivial (by simp [next, hown, h.2]),
              by simp [next, hown, h.1]⟩
      have hplay_mv : ∀ k, (dualGame A T).move (play k) (play (k + 1)) := fun k => by
        change (dualGame A T).move (play k) (next (play k))
        cases hown : (dualGame A T).owner (play k) with
        | true => simp [next, hown]; exact (hV₀.2.1 (play k) (hplay_V k).1 hown).2
        | false => simp [next, hown]; exact (hV₁.2.1 (play k) (hplay_V k).2 hown).2
      have heve := hV₀.2.2.2 play (fun k => (hplay_V k).1) hplay_mv
        (fun k hown => by change next (play k) = s₀ (play k); simp [next, hown])
      have hadam := hV₁.2.2.2 play (fun k => (hplay_V k).2) hplay_mv
        (fun k hown => by change next (play k) = s₁ (play k); simp [next, hown])
      simp only [↓reduceIte, Bool.false_eq_true] at heve hadam
      exact ((dualGame A T).eveWins_iff_not_adamWins (d := A.maxPrio + 1)
        (fun v => by
          cases v with
          | start => exact Nat.zero_le _
          | node _ q => exact Nat.succ_le_succ (A.prio_le q)
          | choice _ _ _ _ => exact Nat.zero_le _) play).1 heve hadam
    constructor
    · intro hnot
      have hmem : DualVtx.start ∈ W₀ ∪ W₁ := by rw [hunion]; trivial
      rcases hmem with h0 | h1
      · exact ⟨σ₀, W₀, hS₀, h0⟩
      · exact absurd ⟨σ₁, W₁, hS₁, h1⟩ hnot
    · intro heve hadam
      exact hnot_both ⟨heve, hadam⟩
  have hcomp_eq : A.complement =
      { size := D.size
        init := [D.init]
        trans := fun q a =>
          (eveMovesForLetter A a).map fun (eL, eR) => (D.step q (idxOf eL), D.step q (idxOf eR))
        prio := fun q => D.prio q + 1
        maxPrio := D.maxPrio + 1
        prio_le := fun q => Nat.succ_le_succ (D.prio_le q) } := by
    unfold NPTA.complement
    dsimp only
    rw [dif_neg hedge_ne]
  rw [hnot_iff_eve, hcomp_eq]
  constructor
  · -- Soundness: `(A.complement).Accepts T → Eve wins dualGame A T`!
    intro hacc
    obtain ⟨ρ, hρ0, hρtr, hρacc⟩ := hacc
    have hρ0_eq : ρ [] = D.init := by simpa using hρ0
    -- At each node `w`, pick `(eL w, eR w) ∈ eveMovesForLetter A (T w)` witnessing `hρtr w`!
    have hex_e : ∀ w, ∃ p ∈ eveMovesForLetter A (T w),
        ρ (w ++ [false]) = D.step (ρ w) (idxOf p.1) ∧
        ρ (w ++ [true]) = D.step (ρ w) (idxOf p.2) := fun w => by
      have h := hρtr w
      rw [List.mem_map] at h
      obtain ⟨p, hp, hpeq⟩ := h
      exact ⟨p, hp, (Prod.mk.inj hpeq).1.symm, (Prod.mk.inj hpeq).2.symm⟩
    let E (w : List Bool) : EdgeGraph × EdgeGraph := Classical.choose (hex_e w)
    have hE : ∀ w, E w ∈ eveMovesForLetter A (T w) ∧
        ρ (w ++ [false]) = D.step (ρ w) (idxOf (E w).1) ∧
        ρ (w ++ [true]) = D.step (ρ w) (idxOf (E w).2) := fun w => Classical.choose_spec (hex_e w)
    -- Define reachability from `A.init` via `E` (recursing on `w.reverse`)
    let EReachRev : List Bool → Fin A.size → Prop :=
      List.rec (fun q => q ∈ A.init)
        (fun b rest ih q' => ∃ q, ih q ∧ eMem (if b then (E rest.reverse).2 else (E rest.reverse).1) q q' = true)
    let EReach (w : List Bool) (q : Fin A.size) : Prop := EReachRev w.reverse q
    have hEReach_nil : ∀ q, EReach [] q ↔ q ∈ A.init := fun _ => Iff.rfl
    have hEReach_snoc : ∀ (w : List Bool) (b : Bool) (q' : Fin A.size), EReach (w ++ [b]) q' ↔
        ∃ q, EReach w q ∧ eMem (if b then (E w).2 else (E w).1) q q' = true := fun w b q' => by
      have hrev : (w ++ [b]).reverse = b :: w.reverse := by simp
      simp only [EReach, hrev, EReachRev, List.reverse_reverse]
    -- Restrict `W` to vertices reachable from `.start` via `E`!
    let W : Set (DualVtx A.size) :=
      {.start} ∪ {v | ∃ w q, v = .node w q ∧ EReach w q} ∪
      {v | ∃ w q qL qR, v = .choice w q qL qR ∧ EReach w q ∧ (qL, qR) ∈ A.trans q (T w)}
    -- Define Eve's positional strategy `σ` on `W`!
    let σ : DualVtx A.size → DualVtx A.size
      | .choice w q qL qR =>
          if eMem (E w).1 q qL then .node (w ++ [false]) qL else .node (w ++ [true]) qR
      | v => v
    refine ⟨σ, W, ⟨Set.subset_univ _, ?_, ?_, ?_⟩, Or.inl (Or.inl rfl)⟩
    · intro v hv hown
      rcases hv with (rfl | ⟨w, q, rfl, _⟩) | ⟨w, q, qL, qR, rfl, hreach, htr⟩
      · simp [dualGame] at hown
      · simp [dualGame] at hown
      · simp only [σ]
        have hdisj := (eveMovesForLetter_sound A (T w) (E w) (hE w).1).2.2 q qL qR htr
        by_cases hL : eMem (E w).1 q qL = true
        · simp only [hL, ↓reduceIte]
          exact ⟨Or.inl (Or.inr ⟨w ++ [false], qL, rfl, (hEReach_snoc w false qL).2 ⟨q, hreach, hL⟩⟩),
            Or.inl ⟨rfl, rfl⟩⟩
        · have hR : eMem (E w).2 q qR = true := hdisj.resolve_left hL
          have hLf : eMem (E w).1 q qL = false := Bool.eq_false_iff.2 hL
          simp only [hLf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Or.inl (Or.inr ⟨w ++ [true], qR, rfl, (hEReach_snoc w true qR).2 ⟨q, hreach, hR⟩⟩),
            Or.inr ⟨rfl, rfl⟩⟩
    · intro v hv hown u _ hmv
      rcases hv with (rfl | ⟨w, q, rfl, hreach⟩) | ⟨w, q, qL, qR, rfl, _, _⟩
      · cases u with
        | node ws q₀ =>
          cases ws with
          | nil => exact Or.inl (Or.inr ⟨[], q₀, rfl, hmv⟩)
          | cons _ _ => exact False.elim hmv
        | _ => exact False.elim hmv
      · cases u with
        | choice w' q' qL qR =>
          obtain ⟨hw, hq, htr⟩ := hmv
          subst w'; subst q'
          exact Or.inr ⟨w, q, qL, qR, rfl, hreach, htr⟩
        | _ => exact False.elim hmv
      · simp [dualGame] at hown
    · intro play hplay_W hplay_mv hplay_σ
      simp only [↓reduceIte]
      rw [(dualGame A T).eveWins_iff_not_adamWins (d := A.maxPrio + 1)
        (fun v => by
          cases v with
          | start => exact Nat.zero_le _
          | node _ q => exact Nat.succ_le_succ (A.prio_le q)
          | choice _ _ _ _ => exact Nat.zero_le _)]
      intro hadam
      -- Find `k₀ ∈ {0, 1}` with `play k₀ = .node w₀ q₀` and `EReach w₀ q₀`!
      have hex_node : ∃ (k₀ : ℕ) (w₀ : List Bool) (q₀ : Fin A.size),
          play k₀ = .node w₀ q₀ ∧ EReach w₀ q₀ := by
        rcases hplay_W 0 with (h0 | ⟨w, q, h0, hreach⟩) | ⟨w, q, qL, qR, h0, hreach, htr⟩
        · have hmv := hplay_mv 0; rw [h0] at hmv
          cases h1 : play 1 with
          | node ws q₀ =>
            rw [h1] at hmv
            cases ws with
            | nil => exact ⟨1, [], q₀, h1, hmv⟩
            | cons _ _ => exact False.elim hmv
          | _ => rw [h1] at hmv; exact False.elim hmv
        · exact ⟨0, w, q, h0, hreach⟩
        · have h1 := hplay_σ 0 (by rw [h0]; rfl)
          rw [h0] at h1
          have hdisj := (eveMovesForLetter_sound A (T w) (E w) (hE w).1).2.2 q qL qR htr
          simp only [σ] at h1
          by_cases hL : eMem (E w).1 q qL = true
          · simp only [hL, ↓reduceIte] at h1
            exact ⟨1, w ++ [false], qL, h1, (hEReach_snoc w false qL).2 ⟨q, hreach, hL⟩⟩
          · have hR : eMem (E w).2 q qR = true := hdisj.resolve_left hL
            have hLf : eMem (E w).1 q qL = false := Bool.eq_false_iff.2 hL
            simp only [hLf, Bool.false_eq_true, ↓reduceIte] at h1
            exact ⟨1, w ++ [true], qR, h1, (hEReach_snoc w true qR).2 ⟨q, hreach, hR⟩⟩
      obtain ⟨k₀, w₀, q₀, hk₀, hreach₀⟩ := hex_node
      -- From `k₀`, each two steps advance `(w, q)` along some `b : Bool` with `eMem (E w) q q' = true`!
      have hstep_play : ∀ n w q, play (k₀ + 2 * n) = .node w q →
          (dualGame A T).prio (play (k₀ + 2 * n + 1)) = 0 ∧
          ∃ (b : Bool) (q' : Fin A.size),
            play (k₀ + 2 * (n + 1)) = .node (w ++ [b]) q' ∧
            eMem (if b then (E w).2 else (E w).1) q q' = true := by
        intro n w q hw
        have hmv := hplay_mv (k₀ + 2 * n); rw [hw] at hmv
        cases h1 : play (k₀ + 2 * n + 1) with
        | choice w' q' qL qR =>
          rw [h1] at hmv
          obtain ⟨hw, hq, htr⟩ := hmv
          subst w'; subst q'
          have h2 := hplay_σ (k₀ + 2 * n + 1) (by rw [h1]; rfl)
          have hidx : k₀ + 2 * n + 1 + 1 = k₀ + 2 * (n + 1) := by omega
          rw [hidx, h1] at h2
          have hdisj := (eveMovesForLetter_sound A (T w) (E w) (hE w).1).2.2 q qL qR htr
          refine ⟨rfl, ?_⟩
          simp only [σ] at h2
          by_cases hL : eMem (E w).1 q qL = true
          · simp only [hL, ↓reduceIte] at h2
            exact ⟨false, qL, h2, hL⟩
          · have hR : eMem (E w).2 q qR = true := hdisj.resolve_left hL
            have hLf : eMem (E w).1 q qL = false := Bool.eq_false_iff.2 hL
            simp only [hLf, Bool.false_eq_true, ↓reduceIte] at h2
            exact ⟨true, qR, h2, hR⟩
        | _ => rw [h1] at hmv; exact False.elim hmv
      -- Trace the sequence `(w_n, q_n)` from `k₀` using `Nat.rec`!
      let seqWQ : (n : ℕ) → { p : List Bool × Fin A.size // play (k₀ + 2 * n) = .node p.1 p.2 } :=
        Nat.rec ⟨(w₀, q₀), hk₀⟩
          (fun n prev =>
            let hex := (hstep_play n prev.1.1 prev.1.2 prev.2).2
            ⟨(prev.1.1 ++ [Classical.choose hex], Classical.choose (Classical.choose_spec hex)),
              (Classical.choose_spec (Classical.choose_spec hex)).1⟩)
      -- Also extract a finite prefix run `rPref : ℕ → Fin A.size` for `w₀` from `hreach₀`!
      have hpref_run : ∀ (ws : List Bool) (q : Fin A.size), EReach ws q →
          ∃ r : ℕ → Fin A.size, r 0 ∈ A.init ∧ r ws.length = q ∧
            ∀ i (hi : i < ws.length),
              eMem (if ws[i] then (E (ws.take i)).2 else (E (ws.take i)).1) (r i) (r (i + 1)) = true := by
        intro ws
        induction ws using List.reverseRecOn with
        | nil =>
          intro q hq
          exact ⟨fun _ => q, hq, rfl, fun i hi => by simp at hi⟩
        | append_singleton ws b ih =>
          intro q' hq'
          obtain ⟨q, hq, hmem⟩ := (hEReach_snoc ws b q').1 hq'
          obtain ⟨r, hr0, hrend, hrsteps⟩ := ih q hq
          refine ⟨fun i => if i ≤ ws.length then r i else q', by simp [hr0],
            by simp [show ¬ (ws.length + 1 ≤ ws.length) by omega], fun i hi => ?_⟩
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < ws.length
          · have h1 : i ≤ ws.length := le_of_lt hlt
            have h2 : i + 1 ≤ ws.length := hlt
            simp only [h1, h2, ↓reduceIte]
            have htake : (ws ++ [b]).take i = ws.take i := by
              rw [List.take_append_of_le_length (le_of_lt hlt)]
            have hget : (ws ++ [b])[i] = ws[i] := List.getElem_append_left hlt
            rw [htake, hget]; exact hrsteps i hlt
          · have heq : i = ws.length := by omega
            subst heq
            have h2 : ¬ (ws.length + 1 ≤ ws.length) := by omega
            simp only [le_rfl, h2, ↓reduceIte, hrend]
            have htake : (ws ++ [b]).take ws.length = ws := by simp
            have hget : (ws ++ [b])[ws.length] = b := by simp
            rw [htake, hget]; exact hmem
      obtain ⟨rPref, hrPref0, hrPrefEnd, hrPrefStep⟩ := hpref_run w₀ q₀ hreach₀
      -- Build the full infinite branch `π : ℕ → Bool` and full `badBranchNPW` run `rFull : ℕ → Fin A.size`!
      let π (i : ℕ) : Bool :=
        if h : i < w₀.length then w₀[i]
        else Classical.choose (hstep_play (i - w₀.length) (seqWQ (i - w₀.length)).1.1
          (seqWQ (i - w₀.length)).1.2 (seqWQ (i - w₀.length)).2).2
      let rFull (i : ℕ) : Fin A.size :=
        if i ≤ w₀.length then rPref i else (seqWQ (i - w₀.length)).1.2
      have hpref_w₀ : ∀ j (hj : j ≤ w₀.length), branchPrefix π j = w₀.take j := by
        intro j
        induction j with
        | zero => intro _; simp [branchPrefix]
        | succ j ih =>
          intro hj
          have hjlt : j < w₀.length := by omega
          simp only [branchPrefix, ih (by omega), π, hjlt, ↓reduceDIte]
          exact (List.take_succ_eq_append_getElem hjlt).symm
      have hpref_full : ∀ n, branchPrefix π (w₀.length + n) = (seqWQ n).1.1 := by
        intro n
        induction n with
        | zero => exact (hpref_w₀ w₀.length le_rfl).trans (by simp [seqWQ])
        | succ n ih =>
          have hnot : ¬ (w₀.length + n < w₀.length) := by omega
          have hsub : w₀.length + n - w₀.length = n := by omega
          have hadd : w₀.length + (n + 1) = (w₀.length + n) + 1 := by omega
          rw [hadd, branchPrefix, ih]
          simp only [π, hnot, ↓reduceDIte]
          congr 1; congr 1
          have : ∀ a b (hab : a = b),
              Classical.choose (hstep_play a (seqWQ a).1.1 (seqWQ a).1.2 (seqWQ a).2).2 =
              Classical.choose (hstep_play b (seqWQ b).1.1 (seqWQ b).1.2 (seqWQ b).2).2 := by
            intro a b hab; subst hab; rfl
          exact this _ _ hsub
      let edgeWord (i : ℕ) : Fin edgeList.length :=
        idxOf (if π i then (E (branchPrefix π i)).2 else (E (branchPrefix π i)).1)
      -- 1) `ρ (branchPrefix π i) = D.run edgeWord i` for all `i`!
      have hρ_eq_D : ∀ i, ρ (branchPrefix π i) = D.run edgeWord i := by
        intro i
        induction i with
        | zero => exact hρ0_eq
        | succ i ih =>
          simp only [branchPrefix, DPW.run, ← ih, edgeWord]
          cases hpi : π i
          · simp [(hE _).2.1]
          · simp [(hE _).2.2]
      -- 2) `badBranchNPW A edgeList` ACCEPTS `edgeWord` via `rFull`!
      have hbad_acc : (badBranchNPW A edgeList).Accepts edgeWord := by
        refine ⟨rFull, by simp only [rFull, Nat.zero_le, ↓reduceIte]; exact hrPref0, fun i => ?_, ?_⟩
        · change rFull (i + 1) ∈ (List.finRange A.size).filter fun q' =>
            eMem (edgeList.get (edgeWord i)) (rFull i) q'
          rw [List.mem_filter]
          refine ⟨List.mem_finRange _, ?_⟩
          have hget : edgeList.get (edgeWord i) =
              if π i then (E (branchPrefix π i)).2 else (E (branchPrefix π i)).1 := by
            have hgi := hget_idxOf (T (branchPrefix π i)) (E (branchPrefix π i)) (hE _).1
            cases hpi : π i
            · simp only [edgeWord, hpi, Bool.false_eq_true, ↓reduceIte]; exact hgi.1
            · simp only [edgeWord, hpi, ↓reduceIte]; exact hgi.2
          rw [hget]
          by_cases hlt : i < w₀.length
          · have h1 : i ≤ w₀.length := le_of_lt hlt
            have h2 : i + 1 ≤ w₀.length := hlt
            simp only [rFull, h1, h2, ↓reduceIte, hpref_w₀ i h1, π, hlt, ↓reduceDIte]
            exact hrPrefStep i hlt
          · have hge : w₀.length ≤ i := by omega
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hge
            have hnot1 : ¬ (w₀.length + n < w₀.length) := by omega
            have hnot2 : ¬ (w₀.length + n + 1 ≤ w₀.length) := by omega
            have hr_cur : rFull (w₀.length + n) = (seqWQ n).1.2 := by
              cases n with
              | zero => simp [rFull, hrPrefEnd]; rfl
              | succ n =>
                have hnot3 : ¬ (w₀.length + (n + 1) ≤ w₀.length) := by omega
                simp only [rFull, hnot3, ↓reduceIte]
                rw [Nat.add_sub_cancel_left]
            have hr_nxt : rFull (w₀.length + n + 1) = (seqWQ (n + 1)).1.2 := by
              have hsub : w₀.length + n + 1 - w₀.length = n + 1 := by omega
              simp only [rFull, hnot2, ↓reduceIte]
              rw [hsub]
            rw [hr_cur, hr_nxt, hpref_full n]
            have hπn : π (w₀.length + n) =
                Classical.choose (hstep_play n (seqWQ n).1.1 (seqWQ n).1.2 (seqWQ n).2).2 := by
              simp only [π, hnot1, ↓reduceDIte]
              have : ∀ a b (hab : a = b),
                  Classical.choose (hstep_play a (seqWQ a).1.1 (seqWQ a).1.2 (seqWQ a).2).2 =
                  Classical.choose (hstep_play b (seqWQ b).1.1 (seqWQ b).1.2 (seqWQ b).2).2 := by
                intro a b hab; subst hab; rfl
              exact this _ _ (Nat.add_sub_cancel_left _ _)
            rw [hπn]
            exact (Classical.choose_spec (Classical.choose_spec
              (hstep_play n (seqWQ n).1.1 (seqWQ n).1.2 (seqWQ n).2).2)).2
        · -- Parity: Adam won `play`, so `max-inf-often(A.prio (seqWQ n).1.2)` is EVEN!
          obtain ⟨q, hqodd, hqinf, ⟨Nq, hNq⟩⟩ := hadam
          have hshift_odd : ∃ p, p % 2 = 1 ∧
              (∀ N, ∃ j ≥ N, (dualGame A T).prio (play (k₀ + j)) = p) ∧
              (∃ N, ∀ j ≥ N, (dualGame A T).prio (play (k₀ + j)) ≤ p) :=
            ⟨q, hqodd, fun N => by
              obtain ⟨m, hm, hqm⟩ := hqinf (k₀ + N)
              exact ⟨m - k₀, by omega, by rwa [show k₀ + (m - k₀) = m by omega]⟩,
             Nq, fun j hj => hNq (k₀ + j) (by omega)⟩
          obtain ⟨p, hpeven, hpinf, ⟨Np, hNp⟩⟩ :=
            (max_inf_often_interleave_succ_zero (fun n => A.prio (seqWQ n).1.2)
              (fun j => (dualGame A T).prio (play (k₀ + j))) (fun n => A.prio_le _)
              (fun n => by
                have h := (seqWQ n).2
                generalize (seqWQ n).1 = p at h ⊢
                rw [h]; rfl)
              (fun n => by
                have hidx : k₀ + (2 * n + 1) = k₀ + 2 * n + 1 := by omega
                rw [hidx]; exact (hstep_play n (seqWQ n).1.1 (seqWQ n).1.2 (seqWQ n).2).1)).1 hshift_odd
          refine ⟨p, hpeven, fun N => ?_, w₀.length + 1 + Np, fun i hi => ?_⟩
          · obtain ⟨n, hn, hpn⟩ := hpinf (N + 1)
            refine ⟨w₀.length + n, by omega, ?_⟩
            have hnot : ¬ (w₀.length + n ≤ w₀.length) := by omega
            have hsub : w₀.length + n - w₀.length = n := by omega
            simp only [rFull, hnot, ↓reduceIte]
            rw [hsub]
            exact hpn
          · have hnot : ¬ (i ≤ w₀.length) := by omega
            simp only [rFull, hnot, ↓reduceIte]
            exact hNp (i - w₀.length) (by omega)
      -- 3) Contradiction with `hρacc π`!
      have hD_acc : D.Accepts edgeWord := (hD_iff edgeWord).2 hbad_acc
      have hnot_D : ¬ D.Accepts edgeWord := by
        have hπ_acc := hρacc π
        simp only [hρ_eq_D] at hπ_acc
        exact (max_inf_often_succ_iff_not (fun n => D.prio (D.run edgeWord n))
          (fun n => D.prio_le _)).1 hπ_acc
      exact hnot_D hD_acc
  · -- Completeness: `Eve wins dualGame A T → (A.complement).Accepts T`!
    rintro ⟨σ, W, hstrat, hstart_W⟩
    -- At each node `w`, define Eve's choice function `c w q qL qR` from `σ`!
    let c (w : List Bool) (q qL qR : Fin A.size) : Bool :=
      if σ (.choice w q qL qR) = .node (w ++ [false]) qL then false else true
    have hex_E : ∀ w, ∃ p ∈ eveMovesForLetter A (T w),
        (∀ q q', eMem p.1 q q' = true → ∃ qR, (q', qR) ∈ A.trans q (T w) ∧ c w q q' qR = false) ∧
        (∀ q q', eMem p.2 q q' = true → ∃ qL, (qL, q') ∈ A.trans q (T w) ∧ c w q qL q' = true) :=
      fun w => eveMovesForLetter_complete A (T w) (c w)
    let E (w : List Bool) : EdgeGraph × EdgeGraph := Classical.choose (hex_E w)
    have hE := fun w => Classical.choose_spec (hex_E w)
    -- Build `ρ : List Bool → Fin D.size` by recursion on `w.reverse`!
    let ρRev : List Bool → Fin D.size :=
      List.rec D.init (fun b rest prev =>
        D.step prev (idxOf (if b then (E rest.reverse).2 else (E rest.reverse).1)))
    let ρ (w : List Bool) : Fin D.size := ρRev w.reverse
    have hρ_nil : ρ [] = D.init := rfl
    have hρ_snoc : ∀ (w : List Bool) (b : Bool),
        ρ (w ++ [b]) = D.step (ρ w) (idxOf (if b then (E w).2 else (E w).1)) := fun w b => by
      have hrev : (w ++ [b]).reverse = b :: w.reverse := by simp
      simp only [ρ, hrev, ρRev, List.reverse_reverse]
    refine ⟨ρ, by simp [hρ_nil], fun w => ?_, fun π => ?_⟩
    · rw [List.mem_map]
      exact ⟨E w, (hE w).1, by simp [hρ_snoc w false, hρ_snoc w true]⟩
    · let edgeWord (i : ℕ) : Fin edgeList.length :=
        idxOf (if π i then (E (branchPrefix π i)).2 else (E (branchPrefix π i)).1)
      have hρ_eq_D : ∀ i, ρ (branchPrefix π i) = D.run edgeWord i := by
        intro i
        induction i with
        | zero => exact hρ_nil
        | succ i ih =>
          simp only [branchPrefix, hρ_snoc, ih, DPW.run, edgeWord]
      simp only [hρ_eq_D]
      rw [max_inf_often_succ_iff_not (fun n => D.prio (D.run edgeWord n)) (fun n => D.prio_le _)]
      change ¬ D.Accepts edgeWord
      rw [hD_iff edgeWord]
      -- Suppose for contradiction `(badBranchNPW A edgeList).Accepts edgeWord`!
      rintro ⟨q, hq0, hqstep, hqacc⟩
      -- Show `.node (branchPrefix π n) (q n) ∈ W` and extract the intermediate `.choice` vertex at each `n`!
      have hstep_W : ∀ n, DualVtx.node (branchPrefix π n) (q n) ∈ W →
          ∃ qL qR : Fin A.size,
            DualVtx.choice (branchPrefix π n) (q n) qL qR ∈ W ∧
            (qL, qR) ∈ A.trans (q n) (T (branchPrefix π n)) ∧
            σ (.choice (branchPrefix π n) (q n) qL qR) = .node (branchPrefix π (n + 1)) (q (n + 1)) ∧
            DualVtx.node (branchPrefix π (n + 1)) (q (n + 1)) ∈ W := by
        intro n hnodeW
        have hstep_n : eMem (edgeList.get (edgeWord n)) (q n) (q (n + 1)) = true :=
          (List.mem_filter.1 (hqstep n)).2
        have hget : edgeList.get (edgeWord n) =
            if π n then (E (branchPrefix π n)).2 else (E (branchPrefix π n)).1 := by
          have hgi := hget_idxOf (T (branchPrefix π n)) (E (branchPrefix π n)) (hE _).1
          cases hpi : π n
          · simp only [edgeWord, hpi, Bool.false_eq_true, ↓reduceIte]; exact hgi.1
          · simp only [edgeWord, hpi, ↓reduceIte]; exact hgi.2
        rw [hget] at hstep_n
        cases hpi : π n with
        | false =>
          simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hstep_n
          obtain ⟨qR, htr, hcF⟩ := (hE (branchPrefix π n)).2.1 (q n) (q (n + 1)) hstep_n
          have hchW : DualVtx.choice (branchPrefix π n) (q n) (q (n + 1)) qR ∈ W :=
            hstrat.2.2.1 _ hnodeW (by simp [dualGame]) _ trivial ⟨rfl, rfl, htr⟩
          have hσ_eq : σ (.choice (branchPrefix π n) (q n) (q (n + 1)) qR) =
              .node (branchPrefix π n ++ [false]) (q (n + 1)) := by
            simp only [c] at hcF
            split_ifs at hcF with h
            exact h
          have hσW : DualVtx.node (branchPrefix π n ++ [false]) (q (n + 1)) ∈ W :=
            hσ_eq ▸ (hstrat.2.1 _ hchW rfl).1
          exact ⟨q (n + 1), qR, hchW, htr, by simpa [branchPrefix, hpi] using hσ_eq,
            by simpa [branchPrefix, hpi] using hσW⟩
        | true =>
          simp only [hpi, ↓reduceIte] at hstep_n
          obtain ⟨qL, htr, hcT⟩ := (hE (branchPrefix π n)).2.2 (q n) (q (n + 1)) hstep_n
          have hchW : DualVtx.choice (branchPrefix π n) (q n) qL (q (n + 1)) ∈ W :=
            hstrat.2.2.1 _ hnodeW (by simp [dualGame]) _ trivial ⟨rfl, rfl, htr⟩
          have hσ_ne : σ (.choice (branchPrefix π n) (q n) qL (q (n + 1))) ≠
              .node (branchPrefix π n ++ [false]) qL := by
            simp only [c] at hcT
            split_ifs at hcT with h
            exact h
          have ⟨hσW, hσmv⟩ := hstrat.2.1 _ hchW rfl
          have hσ_eq : σ (.choice (branchPrefix π n) (q n) qL (q (n + 1))) =
              .node (branchPrefix π n ++ [true]) (q (n + 1)) := by
            have hmv' : (dualGame A T).move (.choice (branchPrefix π n) (q n) qL (q (n + 1)))
                (σ (.choice (branchPrefix π n) (q n) qL (q (n + 1)))) := hσmv
            cases h : σ (.choice (branchPrefix π n) (q n) qL (q (n + 1))) with
            | node w' q' =>
              rw [h] at hmv' hσ_ne
              rcases hmv' with ⟨hw, hq⟩ | ⟨hw, hq⟩
              · subst w'; subst q'; exact absurd rfl hσ_ne
              · subst w'; subst q'; rfl
            | start => rw [h] at hmv'; exact False.elim hmv'
            | choice _ _ _ _ => rw [h] at hmv'; exact False.elim hmv'
          have hσW' : DualVtx.node (branchPrefix π n ++ [true]) (q (n + 1)) ∈ W :=
            hσ_eq ▸ hσW
          exact ⟨qL, q (n + 1), hchW, htr, by simpa [branchPrefix, hpi] using hσ_eq,
            by simpa [branchPrefix, hpi] using hσW'⟩
      have hnode_W : ∀ n, DualVtx.node (branchPrefix π n) (q n) ∈ W := by
        intro n
        induction n with
        | zero =>
          exact hstrat.2.2.1 .start hstart_W (by simp [dualGame]) (.node [] (q 0)) trivial hq0
        | succ n ih =>
          obtain ⟨_, _, _, _, _, hnext⟩ := hstep_W n ih
          exact hnext
      -- Build the infinite play `play` in `W` consistent with `σ`!
      let play (k : ℕ) : DualVtx A.size :=
        if k % 2 = 0 then .node (branchPrefix π (k / 2)) (q (k / 2))
        else
          let hex := hstep_W (k / 2) (hnode_W (k / 2))
          .choice (branchPrefix π (k / 2)) (q (k / 2))
            (Classical.choose hex) (Classical.choose (Classical.choose_spec hex))
      have hplay_W : ∀ k, play k ∈ W := fun k => by
        simp only [play]
        split_ifs
        · exact hnode_W _
        · exact (Classical.choose_spec (Classical.choose_spec (hstep_W (k / 2) (hnode_W (k / 2))))).1
      have hplay_mv : ∀ k, (dualGame A T).move (play k) (play (k + 1)) := fun k => by
        rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hk : k = 2 * n := by omega
          subst hk
          have hk1 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * n + 1) / 2 = n := by omega
          have hdiv0 : (2 * n) / 2 = n := by omega
          simp only [play, Nat.mul_mod_right, ↓reduceIte, hk1, hdiv, hdiv0]
          exact ⟨rfl, rfl, (Classical.choose_spec (Classical.choose_spec (hstep_W n (hnode_W n)))).2.1⟩
        · subst hn
          have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hk1 : (2 * n + 1 + 1) % 2 = 0 := by omega
          have hdiv0 : (2 * n + 1) / 2 = n := by omega
          have hdiv1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
          simp only [play, hk0, hk1, ↓reduceIte, hdiv0, hdiv1]
          have hsp := Classical.choose_spec (Classical.choose_spec (hstep_W n (hnode_W n)))
          have hmv := (hstrat.2.1 _ hsp.1 rfl).2
          exact Eq.mp (congrArg ((dualGame A T).move _) hsp.2.2.1) hmv
      have hplay_σ : ∀ k, (dualGame A T).owner (play k) = true → play (k + 1) = σ (play k) := fun k hown => by
        rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hk : k = 2 * n := by omega
          subst hk
          simp only [play, Nat.mul_mod_right, ↓reduceIte, dualGame] at hown
          cases hown
        · subst hn
          have hk0 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hk1 : (2 * n + 1 + 1) % 2 = 0 := by omega
          have hdiv0 : (2 * n + 1) / 2 = n := by omega
          have hdiv1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
          simp only [play, hk0, hk1, ↓reduceIte, hdiv0, hdiv1]
          exact ((Classical.choose_spec (Classical.choose_spec (hstep_W n (hnode_W n)))).2.2.1).symm
      have heve := hstrat.2.2.2 play hplay_W hplay_mv hplay_σ
      simp only [↓reduceIte] at heve
      have hadam : (dualGame A T).AdamWinsPlay play :=
        (max_inf_often_interleave_succ_zero (fun n => A.prio (q n))
          (fun k => (dualGame A T).prio (play k)) (fun n => A.prio_le _)
          (fun n => by simp [play, dualGame])
          (fun n => by
            have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
            simp [play, hodd, dualGame])).2 hqacc
      exact ((dualGame A T).eveWins_iff_not_adamWins (d := A.maxPrio + 1)
        (fun v => by
          cases v with
          | start => exact Nat.zero_le _
          | node _ q => exact Nat.succ_le_succ (A.prio_le q)
          | choice _ _ _ _ => exact Nat.zero_le _) play).1 heve hadam

end TreeAutomata

/-! ## Part 3: S2S Formula Translation and Decision Procedure -/

section S2STranslation

/-- Extract the `k`-th bit of `a : Fin (2 ^ n)`. -/
def bitOf {n : ℕ} (k : Fin n) (a : Fin (2 ^ n)) : Bool :=
  a.val.testBit k.val

/-- Append a top bit `b` (at position `n`) to `a : Fin (2 ^ n)`. -/
def liftBit {n : ℕ} (a : Fin (2 ^ n)) (b : Bool) : Fin (2 ^ (n + 1)) :=
  ⟨a.val + if b then 2 ^ n else 0, by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.pow_succ]
      have := a.isLt; omega
    · simp only [↓reduceIte, Nat.pow_succ]
      have := a.isLt; omega⟩

/-- Encode a bit-vector `f : Fin n → Bool` as `Fin (2 ^ n)`. -/
def bitsToFin : {n : ℕ} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by simp⟩
  | _ + 1, f => liftBit (bitsToFin (Fin.init f)) (f (Fin.last _))

private theorem bitOf_liftBit_last {n : ℕ} (a : Fin (2 ^ n)) (b : Bool) :
    bitOf (Fin.last n) (liftBit a b) = b := by
  simp only [bitOf, liftBit, Fin.val_last]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.testBit_lt_two_pow a.isLt
  · simp only [↓reduceIte]
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow a.isLt]; rfl

private theorem bitOf_liftBit_castSucc {n : ℕ} (a : Fin (2 ^ n)) (b : Bool) (k : Fin n) :
    bitOf k.castSucc (liftBit a b) = bitOf k a := by
  simp only [bitOf, liftBit, Fin.val_castSucc]
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]

private theorem bitOf_bitsToFin : ∀ {n : ℕ} (f : Fin n → Bool) (k : Fin n),
    bitOf k (bitsToFin f) = f k
  | 0, _, k => Fin.elim0 k
  | _ + 1, f, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · exact bitOf_liftBit_last _ _
    · rw [bitsToFin, bitOf_liftBit_castSucc, bitOf_bitsToFin]; rfl

/-- Encode a tuple of subsets of `List Bool` as an infinite binary tree over `Fin (2 ^ n)`. -/
noncomputable def encTree {n : ℕ} (xs : Fin n → Set (List Bool)) : BinTree (Fin (2 ^ n)) :=
  fun w => bitsToFin fun i => @decide (w ∈ xs i) (Classical.propDecidable _)

private theorem bitOf_encTree {n : ℕ} (xs : Fin n → Set (List Bool)) (w : List Bool) (i : Fin n) :
    bitOf i (encTree xs w) = true ↔ w ∈ xs i := by
  simp [encTree, bitOf_bitsToFin]

private theorem encTree_snoc {n : ℕ} (xs : Fin n → Set (List Bool)) (X : Set (List Bool))
    (w : List Bool) :
    encTree (Fin.snoc xs X) w = liftBit (encTree xs w) (@decide (w ∈ X) (Classical.propDecidable _)) := by
  simp only [encTree, bitsToFin]
  congr 1
  · congr 1; funext j; simp [Fin.init, Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- Disjoint union of two NPTAs over the same alphabet. -/
def NPTA.union {α : Type} (A B : NPTA α) : NPTA α where
  size := A.size + B.size
  init := A.init.map (Fin.castAdd B.size) ++ B.init.map (Fin.natAdd A.size)
  trans q a :=
    if h : q.val < A.size then
      (A.trans ⟨q.val, h⟩ a).map fun (qL, qR) => (Fin.castAdd B.size qL, Fin.castAdd B.size qR)
    else
      (B.trans ⟨q.val - A.size, by omega⟩ a).map fun (qL, qR) =>
        (Fin.natAdd A.size qL, Fin.natAdd A.size qR)
  prio q :=
    if h : q.val < A.size then A.prio ⟨q.val, h⟩
    else B.prio ⟨q.val - A.size, by omega⟩
  maxPrio := max A.maxPrio B.maxPrio
  prio_le q := by
    split_ifs with h
    · exact le_trans (A.prio_le _) (le_max_left _ _)
    · exact le_trans (B.prio_le _) (le_max_right _ _)

theorem NPTA.union_iff {α : Type} (A B : NPTA α) (T : BinTree α) :
    (A.union B).Accepts T ↔ A.Accepts T ∨ B.Accepts T := by
  constructor
  · rintro ⟨ρ, hρ0, hρtr, hρacc⟩
    dsimp only [NPTA.union] at hρ0
    rcases List.mem_append.1 hρ0 with hA | hB
    · obtain ⟨q₀, hq₀, hρ0_eq⟩ := List.mem_map.1 hA
      left
      have hlt : ∀ w, (ρ w).val < A.size := by
        intro w
        induction w using List.reverseRecOn with
        | nil => rw [← hρ0_eq]; exact q₀.isLt
        | append_singleton w b ih =>
          have h := hρtr w
          dsimp only [NPTA.union] at h; rw [dif_pos ih] at h
          obtain ⟨⟨qL, qR⟩, _, hpeq⟩ := List.mem_map.1 h
          cases b
          · rw [← (Prod.mk.inj hpeq).1]; exact qL.isLt
          · rw [← (Prod.mk.inj hpeq).2]; exact qR.isLt
      refine ⟨fun w => ⟨(ρ w).val, hlt w⟩, ?_, fun w => ?_, fun π => ?_⟩
      · change (⟨(ρ []).val, hlt []⟩ : Fin A.size) ∈ A.init
        have h0 : (⟨(ρ []).val, hlt []⟩ : Fin A.size) = q₀ :=
          Fin.ext (by have := congrArg Fin.val hρ0_eq; exact this.symm)
        rw [h0]; exact hq₀
      · have h := hρtr w
        dsimp only [NPTA.union] at h; rw [dif_pos (hlt w)] at h
        obtain ⟨⟨qL, qR⟩, htr, hpeq⟩ := List.mem_map.1 h
        have hL : (⟨(ρ (w ++ [false])).val, hlt _⟩ : Fin A.size) = qL :=
          Fin.ext (by have := congrArg Fin.val (Prod.mk.inj hpeq).1; exact this.symm)
        have hR : (⟨(ρ (w ++ [true])).val, hlt _⟩ : Fin A.size) = qR :=
          Fin.ext (by have := congrArg Fin.val (Prod.mk.inj hpeq).2; exact this.symm)
        rw [← hL, ← hR] at htr; exact htr
      · obtain ⟨p, hpeven, hpinf, hpbd⟩ := hρacc π
        have hpr : ∀ n, (A.union B).prio (ρ (branchPrefix π n)) = A.prio ⟨(ρ (branchPrefix π n)).val, hlt _⟩ :=
          fun n => by simp [NPTA.union, hlt _]
        simp only [hpr] at hpinf hpbd
        exact ⟨p, hpeven, hpinf, hpbd⟩
    · obtain ⟨q₀, hq₀, hρ0_eq⟩ := List.mem_map.1 hB
      right
      have hge : ∀ w, A.size ≤ (ρ w).val := by
        intro w
        induction w using List.reverseRecOn with
        | nil => rw [← hρ0_eq]; simp
        | append_singleton w b ih =>
          have h := hρtr w
          have hnot : ¬ (ρ w).val < A.size := by omega
          dsimp only [NPTA.union] at h; rw [dif_neg hnot] at h
          obtain ⟨⟨qL, qR⟩, _, hpeq⟩ := List.mem_map.1 h
          cases b
          · rw [← (Prod.mk.inj hpeq).1]; simp
          · rw [← (Prod.mk.inj hpeq).2]; simp
      have hsub_lt : ∀ w, (ρ w).val - A.size < B.size := fun w => by
        have h1 : (ρ w).val < A.size + B.size := (ρ w).isLt
        have h2 := hge w; omega
      refine ⟨fun w => ⟨(ρ w).val - A.size, hsub_lt w⟩, ?_, fun w => ?_, fun π => ?_⟩
      · change (⟨(ρ []).val - A.size, hsub_lt []⟩ : Fin B.size) ∈ B.init
        have h0 : (⟨(ρ []).val - A.size, hsub_lt []⟩ : Fin B.size) = q₀ :=
          Fin.ext (by dsimp only; have := congrArg Fin.val hρ0_eq; simp only [Fin.val_natAdd] at this; omega)
        rw [h0]; exact hq₀
      · have h := hρtr w
        have hnot : ¬ (ρ w).val < A.size := by have := hge w; omega
        dsimp only [NPTA.union] at h; rw [dif_neg hnot] at h
        obtain ⟨⟨qL, qR⟩, htr, hpeq⟩ := List.mem_map.1 h
        have hL : (⟨(ρ (w ++ [false])).val - A.size, hsub_lt _⟩ : Fin B.size) = qL :=
          Fin.ext (by dsimp only; have := congrArg Fin.val (Prod.mk.inj hpeq).1; simp only [Fin.val_natAdd] at this; omega)
        have hR : (⟨(ρ (w ++ [true])).val - A.size, hsub_lt _⟩ : Fin B.size) = qR :=
          Fin.ext (by dsimp only; have := congrArg Fin.val (Prod.mk.inj hpeq).2; simp only [Fin.val_natAdd] at this; omega)
        rw [← hL, ← hR] at htr; exact htr
      · obtain ⟨p, hpeven, hpinf, hpbd⟩ := hρacc π
        have hpr : ∀ n, (A.union B).prio (ρ (branchPrefix π n)) =
            B.prio ⟨(ρ (branchPrefix π n)).val - A.size, hsub_lt _⟩ := fun n => by
          have hnot : ¬ (ρ (branchPrefix π n)).val < A.size := by have := hge (branchPrefix π n); omega
          dsimp only [NPTA.union]; rw [dif_neg hnot]
        simp only [hpr] at hpinf hpbd
        exact ⟨p, hpeven, hpinf, hpbd⟩
  · rintro (⟨ρ, hρ0, hρtr, hρacc⟩ | ⟨ρ, hρ0, hρtr, hρacc⟩)
    · refine ⟨fun w => Fin.castAdd B.size (ρ w), ?_, fun w => ?_, fun π => ?_⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨ρ [], hρ0, rfl⟩)
      · dsimp only [NPTA.union]
        simp only [Fin.val_castAdd, (ρ w).isLt, ↓reduceDIte]
        exact List.mem_map.2 ⟨_, hρtr w, rfl⟩
      · obtain ⟨p, hpeven, hpinf, hpbd⟩ := hρacc π
        refine ⟨p, hpeven, ?_, ?_⟩ <;> simpa [NPTA.union] using ‹_›
    · refine ⟨fun w => Fin.natAdd A.size (ρ w), ?_, fun w => ?_, fun π => ?_⟩
      · exact List.mem_append_right _ (List.mem_map.2 ⟨ρ [], hρ0, rfl⟩)
      · have hnot : ¬ (Fin.natAdd A.size (ρ w)).val < A.size := by simp
        dsimp only [NPTA.union]
        simp only [hnot, ↓reduceDIte]
        exact List.mem_map.2 ⟨_, by simpa using hρtr w, rfl⟩
      · obtain ⟨p, hpeven, hpinf, hpbd⟩ := hρacc π
        have hpr : ∀ n, (A.union B).prio (Fin.natAdd A.size (ρ (branchPrefix π n))) =
            B.prio (ρ (branchPrefix π n)) := fun n => by
          have hnot : ¬ (Fin.natAdd A.size (ρ (branchPrefix π n))).val < A.size := by simp
          simp [NPTA.union, hnot]
        simp only [hpr]
        exact ⟨p, hpeven, hpinf, hpbd⟩

/-- Project out the last (existentially quantified) variable from `A : NPTA (Fin (2 ^ (n + 1)))`. -/
def NPTA.projectLast {n : ℕ} (A : NPTA (Fin (2 ^ (n + 1)))) : NPTA (Fin (2 ^ n)) where
  size := A.size
  init := A.init
  trans q a := A.trans q (liftBit a false) ++ A.trans q (liftBit a true)
  prio := A.prio
  maxPrio := A.maxPrio
  prio_le := A.prio_le

theorem NPTA.projectLast_iff {n : ℕ} (A : NPTA (Fin (2 ^ (n + 1))))
    (xs : Fin n → Set (List Bool)) :
    A.projectLast.Accepts (encTree xs) ↔ ∃ X : Set (List Bool), A.Accepts (encTree (Fin.snoc xs X)) := by
  classical
  constructor
  · rintro ⟨ρ, hρ0, hρtr, hρacc⟩
    let X : Set (List Bool) :=
      {w | (ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.trans (ρ w) (liftBit (encTree xs w) true)}
    refine ⟨X, ρ, hρ0, fun w => ?_, hρacc⟩
    rw [encTree_snoc]
    by_cases hw : w ∈ X
    · simp only [decide_eq_true hw]; exact hw
    · simp only [decide_eq_false hw]
      rcases List.mem_append.1 (hρtr w) with hF | hT
      · exact hF
      · exact absurd hT hw
  · rintro ⟨X, ρ, hρ0, hρtr, hρacc⟩
    refine ⟨ρ, hρ0, fun w => ?_, hρacc⟩
    have h := hρtr w
    rw [encTree_snoc] at h
    cases hb : @decide (w ∈ X) (Classical.propDecidable _)
    · rw [hb] at h; exact List.mem_append_left _ h
    · rw [hb] at h; exact List.mem_append_right _ h

/-! ### Atomic NPTAs for S2S -/

def emptyNPTA {n : ℕ} : NPTA (Fin (2 ^ n)) where
  size := 0
  init := []
  trans q _ := Fin.elim0 q
  prio q := Fin.elim0 q
  maxPrio := 0
  prio_le q := Fin.elim0 q

theorem emptyNPTA_iff {n : ℕ} (T : BinTree (Fin (2 ^ n))) : ¬ emptyNPTA.Accepts T := by
  rintro ⟨ρ, h0, _, _⟩
  exact Fin.elim0 (ρ [])

def eqNPTA {n : ℕ} (i j : Fin n) : NPTA (Fin (2 ^ n)) where
  size := 1
  init := [⟨0, by omega⟩]
  trans _ a := if bitOf i a == bitOf j a then [(⟨0, by omega⟩, ⟨0, by omega⟩)] else []
  prio _ := 0
  maxPrio := 0
  prio_le _ := le_rfl

theorem eqNPTA_iff {n : ℕ} (i j : Fin n) (xs : Fin n → Set (List Bool)) :
    (eqNPTA i j).Accepts (encTree xs) ↔ xs i = xs j := by
  constructor
  · rintro ⟨ρ, _, hρtr, _⟩
    ext w
    have h := hρtr w
    simp only [eqNPTA] at h
    split_ifs at h with heq
    · rw [← bitOf_encTree, ← bitOf_encTree, beq_iff_eq.1 heq]
    · cases h
  · intro heq
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, List.mem_singleton_self _, fun w => ?_, fun _ => ?_⟩
    · dsimp only [eqNPTA]
      have hb : (bitOf i (encTree xs w) == bitOf j (encTree xs w)) = true := by
        rw [beq_iff_eq, Bool.eq_iff_iff, bitOf_encTree, bitOf_encTree, heq]
      simp only [hb, ↓reduceIte]
      exact List.mem_singleton_self _
    · exact ⟨0, rfl, fun N => ⟨N, le_rfl, rfl⟩, 0, fun _ _ => le_rfl⟩

def subsetNPTA {n : ℕ} (i j : Fin n) : NPTA (Fin (2 ^ n)) where
  size := 1
  init := [⟨0, by omega⟩]
  trans _ a := if !bitOf i a || bitOf j a then [(⟨0, by omega⟩, ⟨0, by omega⟩)] else []
  prio _ := 0
  maxPrio := 0
  prio_le _ := le_rfl

theorem subsetNPTA_iff {n : ℕ} (i j : Fin n) (xs : Fin n → Set (List Bool)) :
    (subsetNPTA i j).Accepts (encTree xs) ↔ xs i ⊆ xs j := by
  constructor
  · rintro ⟨ρ, _, hρtr, _⟩ w hw
    have h := hρtr w
    simp only [subsetNPTA] at h
    split_ifs at h with himp
    · rw [← bitOf_encTree] at hw ⊢
      simp only [hw, Bool.not_true, Bool.false_or] at himp
      exact himp
    · cases h
  · intro hsub
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, List.mem_singleton_self _, fun w => ?_, fun _ => ?_⟩
    · dsimp only [subsetNPTA]
      have hb : (!bitOf i (encTree xs w) || bitOf j (encTree xs w)) = true := by
        cases hi : bitOf i (encTree xs w)
        · simp
        · simp [(bitOf_encTree xs w j).2 (hsub ((bitOf_encTree xs w i).1 hi))]
      simp only [hb, ↓reduceIte]
      exact List.mem_singleton_self _
    · exact ⟨0, rfl, fun N => ⟨N, le_rfl, rfl⟩, 0, fun _ _ => le_rfl⟩

/-- 3-state NPTA for `succ dir X Y ↔ ∃ w, X = {w} ∧ Y = {w ++ [dir]}`:
    - state `0` (`seek`, prio `1`): searching for the unique `w ∈ X`
    - state `1` (`expectY`, prio `0`): current node is `w ++ [dir]`
    - state `2` (`done`, prio `0`): subtree disjoint from `X ∪ Y`. -/
def succNPTA {n : ℕ} (dir : Bool) (i j : Fin n) : NPTA (Fin (2 ^ n)) where
  size := 3
  init := [⟨0, by omega⟩]
  trans q a :=
    let bi := bitOf i a
    let bj := bitOf j a
    match q.val with
    | 0 =>
      if bi && !bj then
        if dir then [(⟨2, by omega⟩, ⟨1, by omega⟩)] else [(⟨1, by omega⟩, ⟨2, by omega⟩)]
      else if !bi && !bj then
        [(⟨0, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)]
      else []
    | 1 => if !bi && bj then [(⟨2, by omega⟩, ⟨2, by omega⟩)] else []
    | _ => if !bi && !bj then [(⟨2, by omega⟩, ⟨2, by omega⟩)] else []
  prio q := if q.val = 0 then 1 else 0
  maxPrio := 1
  prio_le q := by split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem succNPTA_iff {n : ℕ} (dir : Bool) (i j : Fin n) (xs : Fin n → Set (List Bool)) :
    (succNPTA dir i j).Accepts (encTree xs) ↔ ∃ w : List Bool, xs i = {w} ∧ xs j = {w ++ [dir]} := by
  classical
  constructor
  · rintro ⟨ρ, hρ0, hρtr, hρacc⟩
    have hρ0_eq : ρ [] = ⟨0, by show 0 < 3; omega⟩ := by
      dsimp only [succNPTA] at hρ0; exact List.mem_singleton.1 hρ0
    -- Helper 1: `ρ u = 2` implies every descendant `u ++ s` has `ρ = 2` and `∉ xs i, ∉ xs j`!
    have hdone : ∀ u, ρ u = ⟨2, by show 2 < 3; omega⟩ →
        ∀ s, ρ (u ++ s) = ⟨2, by show 2 < 3; omega⟩ ∧ (u ++ s) ∉ xs i ∧ (u ++ s) ∉ xs j := by
      intro u hu s
      induction s using List.reverseRecOn with
      | nil =>
        have h := hρtr u
        rw [hu] at h
        change (ρ (u ++ [false]), ρ (u ++ [true])) ∈
          (if !bitOf i (encTree xs u) && !bitOf j (encTree xs u) then [(⟨2, by show 2 < 3; omega⟩, ⟨2, by show 2 < 3; omega⟩)] else []) at h
        split_ifs at h with hcond
        · have ⟨h1, h2⟩ := Eq.mp (Bool.and_eq_true _ _) hcond
          have hni : u ∉ xs i := fun hm => by
            have := (bitOf_encTree xs u i).2 hm; simp [this] at h1
          have hnj : u ∉ xs j := fun hm => by
            have := (bitOf_encTree xs u j).2 hm; simp [this] at h2
          simpa using ⟨hu, hni, hnj⟩
        · exact absurd h (List.not_mem_nil)
      | append_singleton s b ih =>
        have h := hρtr (u ++ s)
        rw [ih.1] at h
        change (ρ (u ++ s ++ [false]), ρ (u ++ s ++ [true])) ∈
          (if !bitOf i (encTree xs (u ++ s)) && !bitOf j (encTree xs (u ++ s)) then
            [(⟨2, by show 2 < 3; omega⟩, ⟨2, by show 2 < 3; omega⟩)] else []) at h
        split_ifs at h with hcond
        · obtain ⟨hL, hR⟩ := Prod.mk.inj (List.mem_singleton.1 h)
          have hρb : ρ (u ++ (s ++ [b])) = ⟨2, by show 2 < 3; omega⟩ := by
            rw [← List.append_assoc]
            cases b
            · exact hL
            · exact hR
          have hb := hρtr (u ++ (s ++ [b]))
          rw [hρb] at hb
          change (ρ (u ++ (s ++ [b]) ++ [false]), ρ (u ++ (s ++ [b]) ++ [true])) ∈
            (if !bitOf i (encTree xs (u ++ (s ++ [b]))) && !bitOf j (encTree xs (u ++ (s ++ [b]))) then
              [(⟨2, by show 2 < 3; omega⟩, ⟨2, by show 2 < 3; omega⟩)] else []) at hb
          split_ifs at hb with hcond'
          · have ⟨h1, h2⟩ := Eq.mp (Bool.and_eq_true _ _) hcond'
            have hni : u ++ (s ++ [b]) ∉ xs i := fun hm => by
              have := (bitOf_encTree xs _ i).2 hm; simp [this] at h1
            have hnj : u ++ (s ++ [b]) ∉ xs j := fun hm => by
              have := (bitOf_encTree xs _ j).2 hm; simp [this] at h2
            exact ⟨hρb, hni, hnj⟩
          · exact absurd hb (List.not_mem_nil)
        · exact absurd h (List.not_mem_nil)
    -- Helper 2: `ρ u = 1` implies `u ∉ xs i ∧ u ∈ xs j` and both children have `ρ = 2`!
    have hexp : ∀ u, ρ u = ⟨1, by show 1 < 3; omega⟩ →
        u ∉ xs i ∧ u ∈ xs j ∧ ρ (u ++ [false]) = ⟨2, by show 2 < 3; omega⟩ ∧
        ρ (u ++ [true]) = ⟨2, by show 2 < 3; omega⟩ := by
      intro u hu
      have h := hρtr u
      rw [hu] at h
      change (ρ (u ++ [false]), ρ (u ++ [true])) ∈
        (if !bitOf i (encTree xs u) && bitOf j (encTree xs u) then
          [(⟨2, by show 2 < 3; omega⟩, ⟨2, by show 2 < 3; omega⟩)] else []) at h
      split_ifs at h with hcond
      · obtain ⟨hL, hR⟩ := Prod.mk.inj (List.mem_singleton.1 h)
        have ⟨h1, h2⟩ := Eq.mp (Bool.and_eq_true _ _) hcond
        have hni : u ∉ xs i := fun hm => by
          have := (bitOf_encTree xs u i).2 hm; simp [this] at h1
        have hj : u ∈ xs j := (bitOf_encTree xs u j).1 h2
        exact ⟨hni, hj, hL, hR⟩
      · exact absurd h (List.not_mem_nil)
    -- Helper 3: if `ρ u = 0`, then either `u` is the witness `w` (found!) or one child is `0` and the other is `2`!
    have hseek : ∀ u, ρ u = ⟨0, by show 0 < 3; omega⟩ →
        (u ∈ xs i ∧ u ∉ xs j ∧ ρ (u ++ [dir]) = ⟨1, by show 1 < 3; omega⟩ ∧
          ρ (u ++ [!dir]) = ⟨2, by show 2 < 3; omega⟩) ∨
        (u ∉ xs i ∧ u ∉ xs j ∧
          ((ρ (u ++ [false]) = ⟨0, by show 0 < 3; omega⟩ ∧ ρ (u ++ [true]) = ⟨2, by show 2 < 3; omega⟩) ∨
           (ρ (u ++ [false]) = ⟨2, by show 2 < 3; omega⟩ ∧ ρ (u ++ [true]) = ⟨0, by show 0 < 3; omega⟩))) := by
      intro u hu
      have h := hρtr u
      rw [hu] at h
      change (ρ (u ++ [false]), ρ (u ++ [true])) ∈
        (if bitOf i (encTree xs u) && !bitOf j (encTree xs u) then
          if dir then [(⟨2, by show 2 < 3; omega⟩, ⟨1, by show 1 < 3; omega⟩)]
          else [(⟨1, by show 1 < 3; omega⟩, ⟨2, by show 2 < 3; omega⟩)]
        else if !bitOf i (encTree xs u) && !bitOf j (encTree xs u) then
          [(⟨0, by show 0 < 3; omega⟩, ⟨2, by show 2 < 3; omega⟩),
           (⟨2, by show 2 < 3; omega⟩, ⟨0, by show 0 < 3; omega⟩)]
        else []) at h
      split_ifs at h with h1 hdir h2
      · obtain ⟨hL, hR⟩ := Prod.mk.inj (List.mem_singleton.1 h)
        have ⟨hi, hnj⟩ := Eq.mp (Bool.and_eq_true _ _) h1
        have hui : u ∈ xs i := (bitOf_encTree xs u i).1 hi
        have huj : u ∉ xs j := fun hm => by
          have := (bitOf_encTree xs u j).2 hm; simp [this] at hnj
        exact Or.inl ⟨hui, huj, by simp [hdir, hR], by simp [hdir, hL]⟩
      · obtain ⟨hL, hR⟩ := Prod.mk.inj (List.mem_singleton.1 h)
        have ⟨hi, hnj⟩ := Eq.mp (Bool.and_eq_true _ _) h1
        have hui : u ∈ xs i := (bitOf_encTree xs u i).1 hi
        have huj : u ∉ xs j := fun hm => by
          have := (bitOf_encTree xs u j).2 hm; simp [this] at hnj
        have hdirf : dir = false := Bool.eq_false_iff.2 hdir
        exact Or.inl ⟨hui, huj, by simp [hdirf, hL], by simp [hdirf, hR]⟩
      · have h' : (ρ (u ++ [false]) = ⟨0, by show 0 < 3; omega⟩ ∧ ρ (u ++ [true]) = ⟨2, by show 2 < 3; omega⟩) ∨
            (ρ (u ++ [false]) = ⟨2, by show 2 < 3; omega⟩ ∧ ρ (u ++ [true]) = ⟨0, by show 0 < 3; omega⟩) := by
          rcases List.mem_cons.1 h with hA | hB
          · exact Or.inl (Prod.mk.inj hA)
          · exact Or.inr (Prod.mk.inj (List.mem_singleton.1 hB))
        have ⟨hni, hnj⟩ := Eq.mp (Bool.and_eq_true _ _) h2
        have hui : u ∉ xs i := fun hm => by
          have := (bitOf_encTree xs u i).2 hm; simp [this] at hni
        have huj : u ∉ xs j := fun hm => by
          have := (bitOf_encTree xs u j).2 hm; simp [this] at hnj
        exact Or.inr ⟨hui, huj, h'⟩
      · exact absurd h (List.not_mem_nil)
    -- Show there MUST exist `w` with `ρ w = 0` and `w ∈ xs i` (otherwise we build an infinite `0`-branch!)
    have hex_w : ∃ w, ρ w = ⟨0, by show 0 < 3; omega⟩ ∧ w ∈ xs i := by
      by_contra hnone
      push_neg at hnone
      have hstep0 : ∀ u, ρ u = ⟨0, by show 0 < 3; omega⟩ →
          ∃ b : Bool, ρ (u ++ [b]) = ⟨0, by show 0 < 3; omega⟩ := fun u hu => by
        rcases hseek u hu with ⟨hui, _⟩ | ⟨_, _, ⟨hL, _⟩ | ⟨_, hR⟩⟩
        · exact absurd hui (hnone u hu)
        · exact ⟨false, hL⟩
        · exact ⟨true, hR⟩
      let walk : (k : ℕ) → { u : List Bool // ρ u = ⟨0, by show 0 < 3; omega⟩ } :=
        Nat.rec ⟨[], hρ0_eq⟩ (fun _ prev =>
          let hex := hstep0 prev.1 prev.2
          ⟨prev.1 ++ [Classical.choose hex], Classical.choose_spec hex⟩)
      let π (k : ℕ) : Bool := Classical.choose (hstep0 (walk k).1 (walk k).2)
      have hpref : ∀ k, branchPrefix π k = (walk k).1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp only [branchPrefix, ih, π]; rfl
      obtain ⟨p, hpeven, hpinf, _⟩ := hρacc π
      obtain ⟨k, _, hpk⟩ := hpinf 0
      rw [hpref k] at hpk
      have hpr0 : (succNPTA dir i j).prio (ρ (walk k).1) = 1 := by
        simp [succNPTA, (walk k).2]
      rw [hpr0] at hpk; omega
    have huniq0 : ∀ (u₁ u₂ : List Bool), u₁.length = u₂.length →
        ρ u₁ = ⟨0, by show 0 < 3; omega⟩ → ρ u₂ = ⟨0, by show 0 < 3; omega⟩ → u₁ = u₂ := by
      intro u₁
      induction u₁ using List.reverseRecOn with
      | nil =>
        intro u₂ hlen _ _
        exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
      | append_singleton u₁ b₁ ih =>
        intro u₂ hlen h1 h2
        cases u₂ using List.reverseRecOn with
        | nil => simp at hlen
        | append_singleton u₂ b₂ =>
          have hlen' : u₁.length = u₂.length := by simp at hlen; omega
          have hpar0 : ∀ u b, ρ (u ++ [b]) = ⟨0, by show 0 < 3; omega⟩ → ρ u = ⟨0, by show 0 < 3; omega⟩ := by
            intro u b hb
            have hlt : (ρ u).val < 3 := (ρ u).isLt
            match hv : (ρ u).val with
            | 0 => exact Fin.ext hv
            | 1 =>
              have h1 := hexp u (Fin.ext hv)
              cases b
              · rw [h1.2.2.1] at hb; cases hb
              · rw [h1.2.2.2] at hb; cases hb
            | 2 =>
              have h2 := (hdone u (Fin.ext hv) [b]).1
              rw [h2] at hb; cases hb
            | k + 3 => omega
          have hu_eq : u₁ = u₂ := ih u₂ hlen' (hpar0 u₁ b₁ h1) (hpar0 u₂ b₂ h2)
          subst hu_eq
          rcases hseek u₁ (hpar0 u₁ b₁ h1) with ⟨_, _, h1', h2'⟩ | ⟨_, _, ⟨hL, hR⟩ | ⟨hL, hR⟩⟩
          · cases b₁ <;> cases dir <;> simp at h1' h2' <;> first | (rw [h1'] at h1; cases h1) | (rw [h2'] at h1; cases h1)
          · cases b₁ <;> cases b₂
            · rfl
            · rw [hR] at h2; cases h2
            · rw [hR] at h1; cases h1
            · rfl
          · cases b₁ <;> cases b₂
            · rfl
            · rw [hL] at h1; cases h1
            · rw [hL] at h2; cases h2
            · rfl
    obtain ⟨w, hw0, hwi⟩ := hex_w
    have hw_spec : w ∈ xs i ∧ w ∉ xs j ∧ ρ (w ++ [dir]) = ⟨1, by show 1 < 3; omega⟩ ∧
        ρ (w ++ [!dir]) = ⟨2, by show 2 < 3; omega⟩ := by
      rcases hseek w hw0 with h | ⟨hni, _⟩
      · exact h
      · exact absurd hwi hni
    have hpar0 : ∀ u b, ρ (u ++ [b]) = ⟨0, by show 0 < 3; omega⟩ → ρ u = ⟨0, by show 0 < 3; omega⟩ := by
      intro u b hb
      have hlt : (ρ u).val < 3 := (ρ u).isLt
      match hv : (ρ u).val with
      | 0 => exact Fin.ext hv
      | 1 =>
        have h1 := hexp u (Fin.ext hv)
        cases b
        · rw [h1.2.2.1] at hb; cases hb
        · rw [h1.2.2.2] at hb; cases hb
      | 2 =>
        have h2 := (hdone u (Fin.ext hv) [b]).1
        rw [h2] at hb; cases hb
      | k + 3 => omega
    have hpref0 : ∀ k ≤ w.length, ρ (w.take k) = ⟨0, by show 0 < 3; omega⟩ := by
      intro k hk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      induction d generalizing k with
      | zero =>
        have heq : k = w.length := by omega
        subst heq; simpa using hw0
      | succ d ih =>
        have h1 : ρ (w.take (k + 1)) = ⟨0, by show 0 < 3; omega⟩ := ih (k + 1) (by omega) (by omega)
        have hlt : k < w.length := by omega
        rw [List.take_succ_eq_append_getElem hlt] at h1
        exact hpar0 _ _ h1
    have hclass : ∀ u : List Bool,
        (u = w ∨ u = w ++ [dir] ∨ (u ∉ xs i ∧ u ∉ xs j)) := by
      intro u
      have hlt : (ρ u).val < 3 := (ρ u).isLt
      match hv : (ρ u).val with
      | 0 =>
        have hu0 : ρ u = ⟨0, by show 0 < 3; omega⟩ := Fin.ext hv
        by_cases hlen : u.length < w.length
        · have heq : u = w.take u.length :=
            huniq0 u (w.take u.length) (by simp [le_of_lt hlen]) hu0 (hpref0 u.length (le_of_lt hlen))
          have hchild0 : ρ (u ++ [(w[u.length])]) = ⟨0, by show 0 < 3; omega⟩ := by
            have := hpref0 (u.length + 1) (by omega)
            rw [List.take_succ_eq_append_getElem hlen, ← heq] at this
            exact this
          rcases hseek u hu0 with ⟨_, _, h1, h2⟩ | ⟨hni, hnj, _⟩
          · cases hb : w[u.length] <;> cases hdir : dir <;> simp [hdir] at h1 h2 <;>
              (rw [hb] at hchild0; first | (rw [h1] at hchild0; cases hchild0) | (rw [h2] at hchild0; cases hchild0))
          · exact Or.inr (Or.inr ⟨hni, hnj⟩)
        · by_cases heqlen : u.length = w.length
          · exact Or.inl (huniq0 u w heqlen hu0 hw0)
          · exfalso
            have htake0 : ∀ k ≤ u.length, ρ (u.take k) = ⟨0, by show 0 < 3; omega⟩ := by
              intro k hk
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
              induction d generalizing k with
              | zero =>
                have : k = u.length := by omega
                subst this; simpa using hu0
              | succ d ih =>
                have h1 := ih (k + 1) (by omega) (by omega)
                rw [List.take_succ_eq_append_getElem (by omega)] at h1
                exact hpar0 _ _ h1
            have huw : u.take w.length = w :=
              huniq0 (u.take w.length) w (by simp; omega) (htake0 w.length (by omega)) hw0
            have hu1 := htake0 (w.length + 1) (by omega)
            rw [List.take_succ_eq_append_getElem (by omega), huw] at hu1
            cases hb : u[w.length] <;> cases hdir : dir <;> simp [hdir] at hw_spec <;>
              (rw [hb] at hu1; first | (rw [hw_spec.2.2.1] at hu1; cases hu1) | (rw [hw_spec.2.2.2] at hu1; cases hu1))
      | 1 =>
        have hu1 : ρ u = ⟨1, by show 1 < 3; omega⟩ := Fin.ext hv
        cases u using List.reverseRecOn with
        | nil => rw [hρ0_eq] at hu1; cases hu1
        | append_singleton p b =>
          have hp0 : ρ p = ⟨0, by show 0 < 3; omega⟩ := by
            have hltp : (ρ p).val < 3 := (ρ p).isLt
            match hvp : (ρ p).val with
            | 0 => exact Fin.ext hvp
            | 1 =>
              have h1 := hexp p (Fin.ext hvp)
              cases b
              · rw [h1.2.2.1] at hu1; cases hu1
              · rw [h1.2.2.2] at hu1; cases hu1
            | 2 =>
              have h2 := (hdone p (Fin.ext hvp) [b]).1
              rw [h2] at hu1; cases hu1
            | k + 3 => omega
          have hp_eq_w : p = w := by
            have hnot_lt : ¬ p.length < w.length := by
              intro hltp
              have heqp : p = w.take p.length :=
                huniq0 p (w.take p.length) (by simp [le_of_lt hltp]) hp0 (hpref0 p.length (le_of_lt hltp))
              have hchild0 : ρ (p ++ [(w[p.length])]) = ⟨0, by show 0 < 3; omega⟩ := by
                have := hpref0 (p.length + 1) (by omega)
                rw [List.take_succ_eq_append_getElem hltp, ← heqp] at this; exact this
              rcases hseek p hp0 with ⟨_, _, h1, h2⟩ | ⟨_, _, ⟨hL, hR⟩ | ⟨hL, hR⟩⟩
              · cases hb : w[p.length] <;> cases hdir : dir <;> simp [hdir] at h1 h2 <;>
                  (rw [hb] at hchild0; first | (rw [h1] at hchild0; cases hchild0) | (rw [h2] at hchild0; cases hchild0))
              · cases b
                · rw [hL] at hu1; cases hu1
                · rw [hR] at hu1; cases hu1
              · cases b
                · rw [hL] at hu1; cases hu1
                · rw [hR] at hu1; cases hu1
            have hnot_gt : ¬ w.length < p.length := by
              intro hgtp
              have htake0 : ∀ k ≤ p.length, ρ (p.take k) = ⟨0, by show 0 < 3; omega⟩ := by
                intro k hk
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
                induction d generalizing k with
                | zero =>
                  have : k = p.length := by omega
                  subst this; simpa using hp0
                | succ d ih =>
                  have h1 := ih (k + 1) (by omega) (by omega)
                  rw [List.take_succ_eq_append_getElem (by omega)] at h1
                  exact hpar0 _ _ h1
              have hpw : p.take w.length = w :=
                huniq0 (p.take w.length) w (by simp; omega) (htake0 w.length (by omega)) hw0
              have hp1 := htake0 (w.length + 1) (by omega)
              rw [List.take_succ_eq_append_getElem (by omega), hpw] at hp1
              cases hb : p[w.length] <;> cases hdir : dir <;> simp [hdir] at hw_spec <;>
                (rw [hb] at hp1; first | (rw [hw_spec.2.2.1] at hp1; cases hp1) | (rw [hw_spec.2.2.2] at hp1; cases hp1))
            exact huniq0 p w (by omega) hp0 hw0
          subst hp_eq_w
          have hb_eq : b = dir := by
            by_contra hne
            have hnotb : b = !dir := by cases b <;> cases dir <;> simp_all
            rw [hnotb, hw_spec.2.2.2] at hu1; cases hu1
          subst hb_eq
          exact Or.inr (Or.inl rfl)
      | 2 =>
        have h2 := hdone u (Fin.ext hv) []
        simp only [List.append_nil] at h2
        exact Or.inr (Or.inr ⟨h2.2.1, h2.2.2⟩)
      | k + 3 => omega
    have hwd_spec := hexp (w ++ [dir]) hw_spec.2.2.1
    refine ⟨w, ?_, ?_⟩
    · ext u
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hui
        rcases hclass u with rfl | rfl | ⟨hni, _⟩
        · rfl
        · exact absurd hui hwd_spec.1
        · exact absurd hui hni
      · rintro rfl; exact hw_spec.1
    · ext u
      simp only [Set.mem_singleton_iff]
      constructor
      · intro huj
        rcases hclass u with rfl | rfl | ⟨_, hnj⟩
        · exact absurd huj hw_spec.2.1
        · rfl
        · exact absurd huj hnj
      · rintro rfl; exact hwd_spec.2.1
  · rintro ⟨w, hwi, hwj⟩
    let ρ (u : List Bool) : Fin 3 :=
      if u <+: w then ⟨0, by omega⟩
      else if u = w ++ [dir] then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    refine ⟨ρ, by simp only [ρ, List.nil_prefix, ↓reduceIte, succNPTA]; exact List.mem_singleton_self _, fun u => ?_, fun π => ?_⟩
    · have hbi : bitOf i (encTree xs u) = decide (u = w) := by
        apply Bool.eq_iff_iff.2; simp [bitOf_encTree, hwi]
      have hbj : bitOf j (encTree xs u) = decide (u = w ++ [dir]) := by
        apply Bool.eq_iff_iff.2; simp [bitOf_encTree, hwj]
      by_cases hpref : u <+: w
      · have hρu : ρ u = ⟨0, by omega⟩ := by simp [ρ, hpref]
        have hne_wd : u ≠ w ++ [dir] := fun h => by
          have := hpref.length_le; rw [h] at this; simp at this
        by_cases heqw : u = w
        · subst heqw
          have hnotF : ¬ (u ++ [false] <+: u) := fun h => by have := h.length_le; simp at this
          have hnotT : ¬ (u ++ [true] <+: u) := fun h => by have := h.length_le; simp at this
          cases dir
          · simp [succNPTA, hρu, hbi, hbj, hne_wd, ρ, hnotF, hnotT]; exact List.mem_singleton_self _
          · simp [succNPTA, hρu, hbi, hbj, hne_wd, ρ, hnotF, hnotT]; exact List.mem_singleton_self _
        · obtain ⟨s, hs⟩ := hpref
          cases s with
          | nil => exact absurd (by simpa using hs) heqw
          | cons b rest =>
            have hpref_b : u ++ [b] <+: w := ⟨rest, by simpa [List.append_assoc] using hs⟩
            have hnot_nb : ¬ (u ++ [!b] <+: w) := by
              rintro ⟨t, ht⟩
              rw [← hs, List.append_assoc, List.singleton_append] at ht
              have h1 : (!b) :: t = b :: rest := List.append_cancel_left ht
              have h2 := List.cons.inj h1
              cases b <;> cases h2.1
            have hne_nb : u ++ [!b] ≠ w ++ [dir] := by
              intro h
              have hlen : (u ++ [!b]).length = (w ++ [dir]).length := congrArg List.length h
              rw [← hs] at hlen; simp at hlen
            cases b
            · simp only [Bool.not_false] at hnot_nb hne_nb
              have hρF : ρ (u ++ [false]) = ⟨0, by omega⟩ := by dsimp only [ρ]; rw [if_pos hpref_b]
              have hρT : ρ (u ++ [true]) = ⟨2, by omega⟩ := by
                dsimp only [ρ]; rw [if_neg hnot_nb, if_neg hne_nb]
              rw [hρu, hρF, hρT]
              simp only [succNPTA, hbi, hbj, decide_eq_false heqw, decide_eq_false hne_wd]
              exact List.mem_cons_self ..
            · simp only [Bool.not_true] at hnot_nb hne_nb
              have hρF : ρ (u ++ [false]) = ⟨2, by omega⟩ := by
                dsimp only [ρ]; rw [if_neg hnot_nb, if_neg hne_nb]
              have hρT : ρ (u ++ [true]) = ⟨0, by omega⟩ := by dsimp only [ρ]; rw [if_pos hpref_b]
              rw [hρu, hρF, hρT]
              simp only [succNPTA, hbi, hbj, decide_eq_false heqw, decide_eq_false hne_wd]
              exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      · by_cases heqwd : u = w ++ [dir]
        · have hρu : ρ u = ⟨1, by omega⟩ := by dsimp only [ρ]; rw [if_neg hpref, if_pos heqwd]
          have hne_w : u ≠ w := fun h => hpref (h ▸ List.prefix_refl w)
          have hnotF : ¬ (u ++ [false] <+: w) := fun h => by
            have := h.length_le; rw [heqwd] at this; simp at this
          have hnotT : ¬ (u ++ [true] <+: w) := fun h => by
            have := h.length_le; rw [heqwd] at this; simp at this
          have hneF : u ++ [false] ≠ w ++ [dir] := fun h => by
            have := congrArg List.length h; rw [heqwd] at this; simp at this
          have hneT : u ++ [true] ≠ w ++ [dir] := fun h => by
            have := congrArg List.length h; rw [heqwd] at this; simp at this
          have hρF : ρ (u ++ [false]) = ⟨2, by omega⟩ := by dsimp only [ρ]; rw [if_neg hnotF, if_neg hneF]
          have hρT : ρ (u ++ [true]) = ⟨2, by omega⟩ := by dsimp only [ρ]; rw [if_neg hnotT, if_neg hneT]
          rw [hρu, hρF, hρT]
          simp only [succNPTA, hbi, hbj, decide_eq_false hne_w, decide_eq_true heqwd]
          exact List.mem_singleton_self _
        · have hρu : ρ u = ⟨2, by omega⟩ := by dsimp only [ρ]; rw [if_neg hpref, if_neg heqwd]
          have hne_w : u ≠ w := fun h => hpref (h ▸ List.prefix_refl w)
          have hnot_child : ∀ b, ¬ (u ++ [b] <+: w) := fun b ⟨s, hs⟩ =>
            hpref ⟨b :: s, by simpa [List.append_assoc] using hs⟩
          have hne_child : ∀ b, u ++ [b] ≠ w ++ [dir] := fun b h => by
            have h1 := List.append_inj_left' h rfl
            exact hpref (h1 ▸ List.prefix_refl w)
          have hρF : ρ (u ++ [false]) = ⟨2, by omega⟩ := by
            dsimp only [ρ]; rw [if_neg (hnot_child false), if_neg (hne_child false)]
          have hρT : ρ (u ++ [true]) = ⟨2, by omega⟩ := by
            dsimp only [ρ]; rw [if_neg (hnot_child true), if_neg (hne_child true)]
          rw [hρu, hρF, hρT]
          simp only [succNPTA, hbi, hbj, decide_eq_false hne_w, decide_eq_false heqwd]
          exact List.mem_singleton_self _
    · -- Parity: for all `k ≥ w.length + 1`, `branchPrefix π k` is NOT a prefix of `w`, so prio = 0!
      have hlen_bp : ∀ k, (branchPrefix π k).length = k := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => simp [branchPrefix, ih]
      have hpr0 : ∀ k ≥ w.length + 1, (succNPTA dir i j).prio (ρ (branchPrefix π k)) = 0 := fun k hk => by
        have hnot : ¬ (branchPrefix π k <+: w) := fun h => by
          have := h.length_le; rw [hlen_bp k] at this; omega
        dsimp only [succNPTA, ρ]
        rw [if_neg hnot]
        by_cases h1 : branchPrefix π k = w ++ [dir]
        · rw [if_pos h1]; rfl
        · rw [if_neg h1]; rfl
      refine ⟨0, rfl, fun N => ⟨max N (w.length + 1), le_max_left _ _, hpr0 _ (le_max_right _ _)⟩,
        w.length + 1, fun k hk => by rw [hpr0 k hk]⟩

/-! ### S2S Formula Translation and Decision Procedure -/

/-- Extract the bound variable index from a term in `s2sLang` (which has no function symbols). -/
def termVar {n : ℕ} : s2sLang.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => Empty.elim f

private theorem realize_termVar {n : ℕ} (t : s2sLang.Term (Empty ⊕ Fin n))
    (xs : Fin n → Set (List Bool)) :
    t.realize (Sum.elim Empty.elim xs) = xs (termVar t) := by
  cases t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f _ => exact Empty.elim f

/-- Translate any S2S `BoundedFormula Empty n` into a computable `NPTA (Fin (2 ^ n))`. -/
def toNPTA : {n : ℕ} → s2sLang.BoundedFormula Empty n → NPTA (Fin (2 ^ n))
  | _, .falsum => emptyNPTA
  | _, .equal t₁ t₂ => eqNPTA (termVar t₁) (termVar t₂)
  | _, .rel .subset ts => subsetNPTA (termVar (ts 0)) (termVar (ts 1))
  | _, .rel (.succ b) ts => succNPTA b (termVar (ts 0)) (termVar (ts 1))
  | _, .imp (.all (.imp φ .falsum)) .falsum => (toNPTA φ).projectLast
  | _, .imp φ .falsum => (toNPTA φ).complement
  | _, .imp φ ψ => (toNPTA φ).complement.union (toNPTA ψ)
  | _, .all φ => (toNPTA φ).complement.projectLast.complement

theorem toNPTA_iff {n : ℕ} (φ : s2sLang.BoundedFormula Empty n) (xs : Fin n → Set (List Bool)) :
    (toNPTA φ).Accepts (encTree xs) ↔ φ.Realize Empty.elim xs := by
  fun_induction toNPTA φ with
  | case1 _ =>
    simp only [BoundedFormula.Realize]
    exact iff_false_intro (emptyNPTA_iff _)
  | case2 _ t₁ t₂ =>
    simp only [eqNPTA_iff, BoundedFormula.Realize, realize_termVar]
  | case3 _ ts =>
    simp only [subsetNPTA_iff, BoundedFormula.Realize, realize_termVar]
    rfl
  | case4 _ b ts =>
    simp only [succNPTA_iff, BoundedFormula.Realize, realize_termVar]
    rfl
  | case5 _ φ ih =>
    simp only [NPTA.projectLast_iff, BoundedFormula.Realize, ih, imp_false, not_forall, not_not]
  | case6 _ φ _ ih =>
    simp only [NPTA.complement_iff, ih, BoundedFormula.Realize, imp_false]
  | case7 _ φ ψ _ _ ihφ ihψ =>
    simp only [NPTA.union_iff, NPTA.complement_iff, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | case8 _ φ ih =>
    simp only [NPTA.complement_iff, NPTA.projectLast_iff, BoundedFormula.realize_all, ih]
    push Not
    rfl

/-- Evaluate an S2S sentence, avoiding a top-level complementation when possible. -/
def runSentence : s2sLang.Sentence → Bool
  | .imp (.all (.imp φ .falsum)) .falsum => (toNPTA φ).projectLast.isNonempty
  | .imp φ .falsum => !(toNPTA φ).isNonempty
  | .all φ => !(toNPTA φ).complement.projectLast.isNonempty
  | φ => (toNPTA φ).isNonempty

theorem runSentence_iff (φ : s2sLang.Sentence) : runSentence φ = true ↔ Set (List Bool) ⊨ φ := by
  have huniq_tree : ∀ T : BinTree (Fin (2 ^ 0)), T = encTree (default : Fin 0 → Set (List Bool)) := by
    intro T; funext w; apply Fin.ext
    have h1 := (T w).isLt; have h2 := (encTree (default : Fin 0 → Set (List Bool)) w).isLt
    simp at h1 h2; omega
  have hne_iff : ∀ A : NPTA (Fin (2 ^ 0)),
      A.isNonempty = true ↔ A.Accepts (encTree (default : Fin 0 → Set (List Bool))) := fun A => by
    rw [NPTA.isNonempty_iff]
    exact ⟨fun ⟨T, hT⟩ => huniq_tree T ▸ hT, fun h => ⟨_, h⟩⟩
  have hreal : ∀ ψ : s2sLang.Sentence,
      BoundedFormula.Realize ψ Empty.elim (default : Fin 0 → Set (List Bool)) ↔ Set (List Bool) ⊨ ψ :=
    fun ψ => by
      simp only [Sentence.Realize, Formula.Realize]
      convert Iff.rfl
  cases φ with
  | falsum => simp only [runSentence, hne_iff, toNPTA_iff, hreal]
  | equal t₁ t₂ => simp only [runSentence, hne_iff, toNPTA_iff, hreal]
  | rel r ts => simp only [runSentence, hne_iff, toNPTA_iff, hreal]
  | all φ =>
    simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hne_iff,
      NPTA.projectLast_iff, NPTA.complement_iff, toNPTA_iff, ← hreal]
    simp only [BoundedFormula.realize_all]
    push Not
    rfl
  | imp φ ψ =>
    cases ψ with
    | falsum =>
      cases φ with
      | all χ =>
        cases χ with
        | imp χ₁ χ₂ =>
          cases χ₂ with
          | falsum =>
            simp only [runSentence, hne_iff, NPTA.projectLast_iff, toNPTA_iff, ← hreal]
            simp only [BoundedFormula.Realize, imp_false, not_forall, not_not]
          | _ =>
            simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hne_iff,
              toNPTA_iff, ← hreal]
            simp only [BoundedFormula.Realize, imp_false]
        | _ =>
          simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hne_iff,
            toNPTA_iff, ← hreal]
          simp only [BoundedFormula.Realize, imp_false]
      | _ =>
        simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hne_iff,
          toNPTA_iff, ← hreal]
        simp only [BoundedFormula.Realize, imp_false]
    | _ => simp only [runSentence, hne_iff, toNPTA_iff, hreal]

/-- Computable decision procedure for S2S (Rabin's Tree Theorem). -/
def dp : DecisionProcedure s2sLang (Set (List Bool)) :=
  DecisionProcedure.ofBool runSentence fun φ => (runSentence_iff φ).symm

theorem dp_isComplete : dp.IsComplete := DecisionProcedure.ofBool_isComplete _ _

end S2STranslation

end FODecide.S2S
