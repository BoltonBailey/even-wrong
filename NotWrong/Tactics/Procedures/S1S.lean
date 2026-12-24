/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.Buchi

/-!
# S1S: the monadic second-order theory of `(ℕ, succ)`

A tuple of subsets of `ℕ` is an infinite word over the alphabet of bit vectors. For every formula
there is a nondeterministic Büchi automaton accepting exactly the words of the tuples satisfying it
(Büchi 1962). Disjunction is a union of automata and `∃` a projection. Complementation follows
Büchi's original argument: the *profile* of a finite word records, for each pair of states, whether
the automaton can go from one to the other reading it, and whether it can do so through an
accepting state. By Ramsey's theorem every infinite word splits as `u v₁ v₂ ⋯` with all `vᵢ` of
the same idempotent profile `t` and `u` of a profile `s` with `s t = s`; whether such a word is
accepted only depends on `s` and `t`. The complement automaton guesses such a factorization with
profiles that lead to rejection. A sentence holds when the automaton for it, over the one-letter
alphabet, has a reachable accepting state on a cycle.
-/

@[expose] public section

namespace FODecide.S1S

/-! ### Ramsey's theorem -/

theorem infinite_fiber {κ : Type*} [Finite κ] {T : Set ℕ} (hT : T.Infinite) (f : ℕ → κ) :
    ∃ c, {y ∈ T | f y = c}.Infinite := by
  by_contra h
  push Not at h
  have : T = ⋃ c, {y ∈ T | f y = c} := by ext y; simp
  rw [this] at hT
  exact hT (Set.finite_iUnion h)

/-- Ramsey's theorem for pairs: a coloring of the pairs of natural numbers with finitely many
colors has an infinite monochromatic set, enumerated by `k`. -/
theorem ramsey {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) :
    ∃ (k : ℕ → ℕ) (col : κ), StrictMono k ∧ ∀ i j, i < j → c (k i) (k j) = col := by
  have step : ∀ S : {S : Set ℕ // S.Infinite}, ∃ x : ℕ, ∃ col : κ,
      ∃ S' : {S : Set ℕ // S.Infinite}, x ∈ S.1 ∧ S'.1 ⊆ S.1 ∧ ∀ y ∈ S'.1, x < y ∧ c x y = col := by
    intro ⟨S, hS⟩
    obtain ⟨x, hx⟩ := hS.nonempty
    have hT : {y ∈ S | x < y}.Infinite := by
      refine (hS.diff (Set.finite_le_nat x)).mono ?_
      intro y hy
      exact ⟨hy.1, not_le.1 hy.2⟩
    obtain ⟨col, hcol⟩ := infinite_fiber hT (c x)
    refine ⟨x, col, ⟨_, hcol⟩, hx, fun y (hy : y ∈ {y ∈ {y ∈ S | x < y} | c x y = col}) => hy.1.1,
      fun y (hy : y ∈ {y ∈ {y ∈ S | x < y} | c x y = col}) => ⟨hy.1.2, hy.2⟩⟩
  choose X C N hX hN hXN using step
  let seq : ℕ → {S : Set ℕ // S.Infinite} := fun n =>
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ S => N S) n
  have hseq : ∀ n, seq (n + 1) = N (seq n) := fun n => rfl
  have hsub : ∀ n m, n ≤ m → (seq m).1 ⊆ (seq n).1 := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => rw [hseq]; exact (hN _).trans ih
  have key : ∀ n m, n < m → X (seq n) < X (seq m) ∧ c (X (seq n)) (X (seq m)) = C (seq n) :=
    fun n m h => hXN _ _ (by rw [← hseq]; exact hsub (n + 1) m h (hX _))
  obtain ⟨col, hcol⟩ := infinite_fiber Set.infinite_univ fun n => C (seq n)
  have hp : {n | C (seq n) = col}.Infinite := by
    simpa using hcol
  refine ⟨fun j => X (seq (Nat.nth (fun n => C (seq n) = col) j)), col, ?_, ?_⟩
  · intro i j h
    exact (key _ _ (Nat.nth_strictMono hp h)).1
  · intro i j h
    rw [(key _ _ (Nat.nth_strictMono hp h)).2]
    exact Nat.nth_mem_of_infinite hp i

/-- Ramsey's theorem for an additive coloring by a finite set with a multiplication: some infinite
set of positions has all its segments of the same idempotent color. -/
theorem ramsey_additive {M : Type*} [Finite M] (mul : M → M → M) (c : ℕ → ℕ → M)
    (hc : ∀ i j l, i ≤ j → j ≤ l → c i l = mul (c i j) (c j l)) :
    ∃ (k : ℕ → ℕ) (t : M), StrictMono k ∧ mul t t = t ∧ ∀ i j, i < j → c (k i) (k j) = t := by
  obtain ⟨k, t, hk, h⟩ := ramsey c
  refine ⟨k, t, hk, ?_, h⟩
  have := hc (k 0) (k 1) (k 2) (hk.monotone (by norm_num)) (hk.monotone (by norm_num))
  rw [h 0 2 (by norm_num), h 0 1 (by norm_num), h 1 2 (by norm_num)] at this
  exact this.symm

/-! ### Büchi automata -/

open FODecide.Buchi (Fuel)

/-- A nondeterministic Büchi automaton over the alphabet `α`, with a bound `size` on its number of
states. -/
structure NBA (α : Type) where
  /-- The states. -/
  σ : Type
  [dec : DecidableEq σ]
  [fin : Fintype σ]
  /-- A bound on the number of states. -/
  size : Fuel
  hsize : Fintype.card σ ≤ size.val
  /-- The initial states. -/
  init : Finset σ
  /-- The transitions. -/
  step : σ → α → Finset σ
  /-- The accepting states. -/
  acc : σ → Bool

attribute [instance] NBA.dec NBA.fin

namespace NBA

variable {α β : Type}

/-- An infinite run on `w`. -/
def IsRun (A : NBA α) (w : ℕ → α) (ρ : ℕ → A.σ) : Prop :=
  ρ 0 ∈ A.init ∧ ∀ m, ρ (m + 1) ∈ A.step (ρ m) (w m)

/-- `w` is accepted: some run visits accepting states infinitely often. -/
def Accepts (A : NBA α) (w : ℕ → α) : Prop :=
  ∃ ρ, A.IsRun w ρ ∧ ∀ N, ∃ m, N ≤ m ∧ A.acc (ρ m) = true

/-- `A` can go from `p` to `q` reading `w` on the positions `[i, j)`, and if `b`, through an
accepting state (not counting `p`). -/
def Path (A : NBA α) (w : ℕ → α) (i j : ℕ) (p q : A.σ) (b : Bool) : Prop :=
  ∃ ρ : ℕ → A.σ, ρ i = p ∧ ρ j = q ∧ (∀ m, i ≤ m → m < j → ρ (m + 1) ∈ A.step (ρ m) (w m)) ∧
    (b = true → ∃ m, i < m ∧ m ≤ j ∧ A.acc (ρ m) = true)

theorem Path.mono {A : NBA α} {w : ℕ → α} {i j : ℕ} {p q : A.σ} {b : Bool}
    (h : A.Path w i j p q true) : A.Path w i j p q b := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  exact ⟨ρ, h1, h2, h3, fun _ => h4 rfl⟩

theorem path_nil (A : NBA α) (w : ℕ → α) (i : ℕ) (p : A.σ) : A.Path w i i p p false :=
  ⟨fun _ => p, rfl, rfl, fun _ h h' => absurd h' (not_lt.2 h), fun h => by cases h⟩

/-- Extending a path by one letter. -/
theorem Path.snoc {A : NBA α} {w : ℕ → α} {i j : ℕ} {p q r : A.σ} {b : Bool}
    (h : A.Path w i j p q b) (hij : i ≤ j) (hr : r ∈ A.step q (w j)) :
    A.Path w i (j + 1) p r (b || A.acc r) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  refine ⟨Function.update ρ (j + 1) r, ?_, by simp, fun m hm hm' => ?_, fun hb => ?_⟩
  · rw [Function.update_of_ne (by omega), h1]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with hm' | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h3 m hm hm'
    · rw [Function.update_self, Function.update_of_ne (by omega), h2]; exact hr
  · cases hacc : A.acc r
    · rw [hacc, Bool.or_false] at hb
      obtain ⟨m, hm, hm', hm''⟩ := h4 hb
      exact ⟨m, hm, by omega, by rw [Function.update_of_ne (by omega)]; exact hm''⟩
    · exact ⟨j + 1, by omega, le_rfl, by rw [Function.update_self]; exact hacc⟩

open Classical in
/-- Splitting a path at its last letter. -/
theorem Path.unsnoc {A : NBA α} {w : ℕ → α} {i j : ℕ} {p r : A.σ} {b : Bool}
    (h : A.Path w i (j + 1) p r b) (hij : i ≤ j) :
    ∃ q b', A.Path w i j p q b' ∧ r ∈ A.step q (w j) ∧ (b = true → (b' || A.acc r) = true) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  refine ⟨ρ j, decide (∃ m, i < m ∧ m ≤ j ∧ A.acc (ρ m) = true),
    ⟨ρ, h1, rfl, fun m hm hm' => h3 m hm (by omega), fun hb => of_decide_eq_true hb⟩,
    h2 ▸ h3 j hij (by omega), fun hb => ?_⟩
  obtain ⟨m, hm, hm', hacc⟩ := h4 hb
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hm') with hm' | rfl
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨m, hm, by omega, hacc⟩
  · rw [h2] at hacc; simp [hacc]

/-- Paths compose. -/
theorem Path.trans {A : NBA α} {w : ℕ → α} {i j l : ℕ} {p q r : A.σ} {b c : Bool}
    (h : A.Path w i j p q b) (h' : A.Path w j l q r c) (hij : i ≤ j) (hjl : j ≤ l) :
    A.Path w i l p r (b || c) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  obtain ⟨ρ', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun m => if m ≤ j then ρ m else ρ' m, by simp [hij, h1], ?_, fun m hm hm' => ?_,
    fun hb => ?_⟩
  · by_cases hl : l ≤ j
    · have : l = j := le_antisymm hl hjl
      subst this
      simp only [le_refl, if_true, h2]
      exact h1'.symm.trans h2'
    · simp [hl, h2']
  · by_cases hm1 : m + 1 ≤ j
    · simp only [hm1, if_true, show m ≤ j by omega]; exact h3 m hm (by omega)
    · by_cases hmj : m = j
      · subst hmj; simp only [le_refl, if_true, hm1, if_false, h2]; rw [← h1']
        exact h3' m le_rfl hm'
      · simp only [hm1, if_false, show ¬m ≤ j by omega]; exact h3' m (by omega) hm'
  · rcases Bool.or_eq_true_iff.1 hb with hb | hb
    · obtain ⟨m, hm, hm', hacc⟩ := h4 hb
      exact ⟨m, hm, by omega, by simp [hm', hacc]⟩
    · obtain ⟨m, hm, hm', hacc⟩ := h4' hb
      exact ⟨m, by omega, hm', by simp [show ¬m ≤ j by omega, hacc]⟩

open Classical in
/-- A run restricted to a segment is a path. -/
theorem path_of_run {A : NBA α} {w : ℕ → α} {ρ : ℕ → A.σ} (h : ∀ m, ρ (m + 1) ∈ A.step (ρ m) (w m))
    (i j : ℕ) :
    A.Path w i j (ρ i) (ρ j) (decide (∃ m, i < m ∧ m ≤ j ∧ A.acc (ρ m) = true)) :=
  ⟨ρ, rfl, rfl, fun m _ _ => h m, fun hb => of_decide_eq_true hb⟩

/-- Gluing paths along infinitely many blocks into an accepting run. -/
theorem accepts_of_blocks (A : NBA α) (w : ℕ → α) (k : ℕ → ℕ) (hk : StrictMono k)
    (q₀ : A.σ) (h₀ : q₀ ∈ A.init) (q : ℕ → A.σ) (b : ℕ → Bool) (b₀ : Bool)
    (hpre : A.Path w 0 (k 0) q₀ (q 0) b₀)
    (hblk : ∀ j, A.Path w (k j) (k (j + 1)) (q j) (q (j + 1)) (b j))
    (hinf : ∀ N, ∃ j, N ≤ j ∧ b j = true) : A.Accepts w := by
  classical
  choose ρ hρ1 hρ2 hρ3 hρ4 using hblk
  obtain ⟨ρ₀, h01, h02, h03, -⟩ := hpre
  have hex : ∀ m, ∃ j, m ≤ k (j + 1) := fun m =>
    ⟨m, (hk.id_le (m + 1)).trans' (Nat.le_succ m)⟩
  let J : ℕ → ℕ := fun m => Nat.find (hex m)
  have hJspec : ∀ m, m ≤ k (J m + 1) := fun m => Nat.find_spec (hex m)
  have hJmin : ∀ m j, j < J m → ¬m ≤ k (j + 1) := fun m j h => Nat.find_min (hex m) h
  have hJle : ∀ m j, m ≤ k (j + 1) → J m ≤ j := fun m j h => Nat.find_min' (hex m) h
  have hJ : ∀ j m, k j < m → m ≤ k (j + 1) → J m = j := by
    intro j m h1 h2
    apply le_antisymm (hJle m j h2)
    by_contra hlt
    push Not at hlt
    have h3 := hJspec m
    have : k (J m + 1) ≤ k j := hk.monotone (by omega)
    omega
  let r : ℕ → A.σ := fun m => if m ≤ k 0 then ρ₀ m else ρ (J m) m
  have hr : ∀ j m, k j < m → m ≤ k (j + 1) → r m = ρ j m := by
    intro j m h1 h2
    have : ¬m ≤ k 0 := fun h => by have := hk.monotone (Nat.zero_le j); omega
    simp only [r, this, if_false, hJ j m h1 h2]
  refine ⟨r, ⟨?_, fun m => ?_⟩, fun N => ?_⟩
  · simp only [r, Nat.zero_le, if_true]
    have : ρ₀ 0 = q₀ := h01
    rw [this]; exact h₀
  · by_cases hm : m + 1 ≤ k 0
    · simp only [r, hm, if_true, show m ≤ k 0 by omega]; exact h03 m (Nat.zero_le _) hm
    · by_cases hm0 : m = k 0
      · subst hm0
        rw [hr 0 (k 0 + 1) (Nat.lt_succ_self _) (hk (Nat.lt_succ_self 0))]
        simp only [r, le_refl, if_true, h02, ← hρ1 0]
        exact hρ3 0 (k 0) le_rfl (hk (Nat.lt_succ_self 0))
      · have hm' : k 0 < m := by omega
        obtain ⟨j, hjdef⟩ : ∃ j, J m = j := ⟨_, rfl⟩
        have hj : m ≤ k (j + 1) := hjdef ▸ hJspec m
        have hjl : k j < m := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · rw [h0]; exact hm'
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            have := hJmin m j' (by omega)
            omega
        rw [hr j m hjl hj]
        rcases Nat.lt_or_ge m (k (j + 1)) with hlt | hge
        · rw [hr j (m + 1) (by omega) hlt]
          exact hρ3 j m hjl.le hlt
        · have heq : m = k (j + 1) := le_antisymm hj hge
          have hnext : m < k (j + 1 + 1) := heq ▸ hk (Nat.lt_succ_self _)
          rw [hr (j + 1) (m + 1) (by omega) (by omega)]
          have e : ρ j m = ρ (j + 1) m := by rw [heq, hρ2, hρ1]
          rw [e]
          exact hρ3 (j + 1) m (by omega) hnext
  · obtain ⟨j, hj, hbj⟩ := hinf N
    obtain ⟨m, hm1, hm2, hacc⟩ := hρ4 j hbj
    refine ⟨m, ?_, by rw [hr j m hm1 hm2]; exact hacc⟩
    have : j ≤ k j := hk.id_le j
    omega

/-- Union. -/
@[reducible] def union (A B : NBA α) : NBA α where
  σ := A.σ ⊕ B.σ
  size := A.size.add B.size
  hsize := by rw [Fintype.card_sum, Fuel.val_add]; exact Nat.add_le_add A.hsize B.hsize
  init := A.init.disjSum B.init
  step
    | .inl p, a => (A.step p a).disjSum ∅
    | .inr p, a => (∅ : Finset A.σ).disjSum (B.step p a)
  acc
    | .inl p => A.acc p
    | .inr p => B.acc p

theorem union_step_inl (A B : NBA α) (p : A.σ) (a : α) (x : (A.union B).σ) :
    x ∈ (A.union B).step (.inl p) a ↔ ∃ p', x = .inl p' ∧ p' ∈ A.step p a := by
  change x ∈ (A.step p a).disjSum ∅ ↔ _
  cases x with
  | inl p' => rw [Finset.inl_mem_disjSum]; simp
  | inr p' => rw [Finset.inr_mem_disjSum]; simp

theorem union_step_inr (A B : NBA α) (p : B.σ) (a : α) (x : (A.union B).σ) :
    x ∈ (A.union B).step (.inr p) a ↔ ∃ p', x = .inr p' ∧ p' ∈ B.step p a := by
  change x ∈ (∅ : Finset A.σ).disjSum (B.step p a) ↔ _
  cases x with
  | inl p' => rw [Finset.inl_mem_disjSum]; simp
  | inr p' => rw [Finset.inr_mem_disjSum]; simp

theorem accepts_union (A B : NBA α) (w : ℕ → α) :
    (A.union B).Accepts w ↔ A.Accepts w ∨ B.Accepts w := by
  constructor
  · rintro ⟨ρ, ⟨h0, hs⟩, hacc⟩
    cases h : ρ 0 with
    | inl p =>
      have : ∀ m, ∃ p, ρ m = Sum.inl p := by
        intro m
        induction m with
        | zero => exact ⟨p, h⟩
        | succ m ih =>
          obtain ⟨p, hp⟩ := ih
          have := hs m
          rw [hp, union_step_inl] at this
          obtain ⟨p', h', -⟩ := this
          exact ⟨p', h'⟩
      choose f hf using this
      refine Or.inl ⟨f, ⟨?_, fun m => ?_⟩, fun N => ?_⟩
      · have h0' : Sum.inl (f 0) ∈ A.init.disjSum B.init := hf 0 ▸ h0
        exact Finset.inl_mem_disjSum.1 h0'
      · have := hs m; rw [hf, hf, union_step_inl] at this
        obtain ⟨p', h', hp'⟩ := this
        rw [Sum.inl.inj h']; exact hp'
      · obtain ⟨m, hm, h⟩ := hacc N
        rw [hf] at h
        exact ⟨m, hm, h⟩
    | inr p =>
      have : ∀ m, ∃ p, ρ m = Sum.inr p := by
        intro m
        induction m with
        | zero => exact ⟨p, h⟩
        | succ m ih =>
          obtain ⟨p, hp⟩ := ih
          have := hs m
          rw [hp, union_step_inr] at this
          obtain ⟨p', h', -⟩ := this
          exact ⟨p', h'⟩
      choose f hf using this
      refine Or.inr ⟨f, ⟨?_, fun m => ?_⟩, fun N => ?_⟩
      · have h0' : Sum.inr (f 0) ∈ A.init.disjSum B.init := hf 0 ▸ h0
        exact Finset.inr_mem_disjSum.1 h0'
      · have := hs m; rw [hf, hf, union_step_inr] at this
        obtain ⟨p', h', hp'⟩ := this
        rw [Sum.inr.inj h']; exact hp'
      · obtain ⟨m, hm, h⟩ := hacc N
        rw [hf] at h
        exact ⟨m, hm, h⟩
  · rintro (⟨ρ, ⟨h0, hs⟩, hacc⟩ | ⟨ρ, ⟨h0, hs⟩, hacc⟩)
    · exact ⟨fun m => .inl (ρ m), ⟨Finset.inl_mem_disjSum.2 h0, fun m =>
        (union_step_inl A B _ _ _).2 ⟨_, rfl, hs m⟩⟩, hacc⟩
    · exact ⟨fun m => .inr (ρ m), ⟨Finset.inr_mem_disjSum.2 h0, fun m =>
        (union_step_inr A B _ _ _).2 ⟨_, rfl, hs m⟩⟩, hacc⟩

/-- Relabelling the letters. -/
@[reducible] def comap (A : NBA α) (g : β → α) : NBA β where
  σ := A.σ
  size := A.size
  hsize := A.hsize
  init := A.init
  step p b := A.step p (g b)
  acc := A.acc

theorem accepts_comap (A : NBA α) (g : β → α) (w : ℕ → β) :
    (A.comap g).Accepts w ↔ A.Accepts (g ∘ w) := Iff.rfl

/-- Projection along `π : β → α`, given the fibres `lift a` of `π`. -/
@[reducible] def proj (A : NBA β) (lift : α → Finset β) : NBA α where
  σ := A.σ
  size := A.size
  hsize := A.hsize
  init := A.init
  step p a := (lift a).biUnion (A.step p)
  acc := A.acc

theorem accepts_proj (A : NBA β) {π : β → α} {lift : α → Finset β}
    (hlift : ∀ a b, b ∈ lift a ↔ π b = a) (w : ℕ → α) :
    (A.proj lift).Accepts w ↔ ∃ w' : ℕ → β, π ∘ w' = w ∧ A.Accepts w' := by
  constructor
  · rintro ⟨ρ, ⟨h0, hs⟩, hacc⟩
    have : ∀ m, ∃ c, π c = w m ∧ ρ (m + 1) ∈ A.step (ρ m) c := fun m => by
      obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 (hs m)
      exact ⟨c, (hlift _ _).1 hc, h⟩
    choose w' hw' hs' using this
    exact ⟨w', funext hw', ρ, ⟨h0, hs'⟩, hacc⟩
  · rintro ⟨w', rfl, ρ, ⟨h0, hs⟩, hacc⟩
    exact ⟨ρ, ⟨h0, fun m => Finset.mem_biUnion.2 ⟨w' m, (hlift _ _).2 rfl, hs m⟩⟩, hacc⟩

end NBA

/-! ### Profiles -/

namespace NBA

variable {α : Type}

/-- Splitting a path. -/
theorem Path.split {A : NBA α} {w : ℕ → α} {i j l : ℕ} {p q : A.σ} {b : Bool}
    (h : A.Path w i l p q b) (hij : i ≤ j) (hjl : j ≤ l) :
    ∃ r b₁ b₂, A.Path w i j p r b₁ ∧ A.Path w j l r q b₂ ∧ (b = true → b₁ = true ∨ b₂ = true) := by
  classical
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  refine ⟨ρ j, decide (∃ m, i < m ∧ m ≤ j ∧ A.acc (ρ m) = true),
    decide (∃ m, j < m ∧ m ≤ l ∧ A.acc (ρ m) = true),
    ⟨ρ, h1, rfl, fun m hm hm' => h3 m hm (by omega), fun hb => of_decide_eq_true hb⟩,
    ⟨ρ, rfl, h2, fun m hm hm' => h3 m (by omega) hm', fun hb => of_decide_eq_true hb⟩,
    fun hb => ?_⟩
  obtain ⟨m, hm, hm', hacc⟩ := h4 hb
  by_cases hmj : m ≤ j
  · exact Or.inl (decide_eq_true ⟨m, hm, hmj, hacc⟩)
  · exact Or.inr (decide_eq_true ⟨m, by omega, hm', hacc⟩)

/-- Profiles: for each pair of states, `0` if there is no path, `1` if there is one, `2` if there
is one through an accepting state. -/
abbrev Prof (A : NBA α) := A.σ → A.σ → Fin 3

instance (A : NBA α) : DecidableEq A.Prof := fun s t =>
  decidable_of_iff (∀ p q, s p q = t p q) ⟨fun h => funext₂ h, fun h p q => congrFun₂ h p q⟩

/-- Combining two consecutive entries. -/
def seq3 (x y : Fin 3) : Fin 3 := if x = 0 ∨ y = 0 then 0 else max x y

theorem one_le_seq3 (x y : Fin 3) : 1 ≤ seq3 x y ↔ 1 ≤ x ∧ 1 ≤ y := by
  revert x y; decide

theorem seq3_eq_two (x y : Fin 3) : seq3 x y = 2 ↔ 1 ≤ x ∧ 1 ≤ y ∧ (x = 2 ∨ y = 2) := by
  revert x y; decide

/-- The profile of the empty word. -/
def idP (A : NBA α) : A.Prof := fun p q => if p = q then 1 else 0

/-- The profile of a letter. -/
def lp (A : NBA α) (a : α) : A.Prof := fun p q =>
  if q ∈ A.step p a then (if A.acc q then 2 else 1) else 0

/-- The profile of a concatenation. -/
def comp (A : NBA α) (s t : A.Prof) : A.Prof := fun p q =>
  if ∃ r, seq3 (s p r) (t r q) = 2 then 2 else if ∃ r, 1 ≤ seq3 (s p r) (t r q) then 1 else 0

theorem one_le_comp {A : NBA α} {s t : A.Prof} {p q : A.σ} :
    1 ≤ A.comp s t p q ↔ ∃ r, 1 ≤ seq3 (s p r) (t r q) := by
  unfold comp
  split_ifs with h1 h2
  · exact ⟨fun _ => let ⟨r, hr⟩ := h1; ⟨r, hr ▸ by decide⟩, fun _ => by decide⟩
  · exact ⟨fun _ => h2, fun _ => le_rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

theorem comp_eq_two {A : NBA α} {s t : A.Prof} {p q : A.σ} :
    A.comp s t p q = 2 ↔ ∃ r, seq3 (s p r) (t r q) = 2 := by
  unfold comp
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

/-- `s` is the profile of the segment `[i, j)` of `w`. -/
def Rep (A : NBA α) (w : ℕ → α) (i j : ℕ) (s : A.Prof) : Prop :=
  ∀ p q, (A.Path w i j p q false ↔ 1 ≤ s p q) ∧ (A.Path w i j p q true ↔ s p q = 2)

theorem fin3_ext {x y : Fin 3} (h1 : 1 ≤ x ↔ 1 ≤ y) (h2 : x = 2 ↔ y = 2) : x = y := by
  revert x y; decide

theorem Rep.unique {A : NBA α} {w : ℕ → α} {i j : ℕ} {s s' : A.Prof} (h : A.Rep w i j s)
    (h' : A.Rep w i j s') : s = s' := by
  funext p q
  exact fin3_ext ((h p q).1.symm.trans (h' p q).1) ((h p q).2.symm.trans (h' p q).2)

theorem rep_nil (A : NBA α) (w : ℕ → α) (i : ℕ) : A.Rep w i i A.idP := by
  intro p q
  constructor
  · constructor
    · rintro ⟨ρ, h1, h2, -, -⟩
      simp [idP, ← h1, ← h2]
    · intro h
      by_cases hpq : p = q
      · subst hpq; exact A.path_nil w i p
      · simp [idP, hpq] at h
  · constructor
    · rintro ⟨ρ, -, -, -, h4⟩
      obtain ⟨m, hm, hm', -⟩ := h4 rfl
      omega
    · intro h
      exfalso
      by_cases hpq : p = q <;> simp [idP, hpq] at h

theorem rep_letter (A : NBA α) (w : ℕ → α) (j : ℕ) : A.Rep w j (j + 1) (A.lp (w j)) := by
  intro p q
  have key : ∀ b, A.Path w j (j + 1) p q b ↔ q ∈ A.step p (w j) ∧ (b = true → A.acc q = true) := by
    intro b
    constructor
    · intro h
      obtain ⟨r, b', h1, h2, h3⟩ := h.unsnoc le_rfl
      obtain ⟨ρ, e1, e2, -, h4⟩ := h1
      have : r = p := e2.symm.trans e1
      subst this
      refine ⟨h2, fun hb => ?_⟩
      have := h3 hb
      cases b'
      · simpa using this
      · obtain ⟨m, hm, hm', -⟩ := h4 rfl; omega
    · rintro ⟨h1, h2⟩
      have := (A.path_nil w j p).snoc le_rfl h1
      cases b
      · exact ⟨_, this.choose_spec.1, this.choose_spec.2.1, this.choose_spec.2.2.1, by simp⟩
      · simpa [h2 rfl] using this
  rw [key, key]
  simp only [lp]
  by_cases hq : q ∈ A.step p (w j) <;> by_cases ha : A.acc q = true <;> simp [hq, ha]

theorem Rep.comp {A : NBA α} {w : ℕ → α} {i j l : ℕ} {s t : A.Prof} (hs : A.Rep w i j s)
    (ht : A.Rep w j l t) (hij : i ≤ j) (hjl : j ≤ l) : A.Rep w i l (A.comp s t) := by
  intro p q
  constructor
  · rw [one_le_comp]
    constructor
    · intro h
      obtain ⟨r, b₁, b₂, h1, h2, -⟩ := h.split hij hjl
      have h1' : 1 ≤ s p r := (hs p r).1.1 (by cases b₁; exact h1; exact h1.mono)
      have h2' : 1 ≤ t r q := (ht r q).1.1 (by cases b₂; exact h2; exact h2.mono)
      exact ⟨r, (one_le_seq3 _ _).2 ⟨h1', h2'⟩⟩
    · rintro ⟨r, hr⟩
      obtain ⟨h1, h2⟩ := (one_le_seq3 _ _).1 hr
      have := ((hs p r).1.2 h1).trans ((ht r q).1.2 h2) hij hjl
      simpa using this
  · rw [comp_eq_two]
    constructor
    · intro h
      obtain ⟨r, b₁, b₂, h1, h2, hb⟩ := h.split hij hjl
      have h1' : 1 ≤ s p r := (hs p r).1.1 (by cases b₁; exact h1; exact h1.mono)
      have h2' : 1 ≤ t r q := (ht r q).1.1 (by cases b₂; exact h2; exact h2.mono)
      have h3 : s p r = 2 ∨ t r q = 2 := by
        rcases hb rfl with hb | hb
        · subst hb; exact Or.inl ((hs p r).2.1 h1)
        · subst hb; exact Or.inr ((ht r q).2.1 h2)
      exact ⟨r, (seq3_eq_two _ _).2 ⟨h1', h2', h3⟩⟩
    · rintro ⟨r, hr⟩
      obtain ⟨h1, h2, h3⟩ := (seq3_eq_two _ _).1 hr
      rcases h3 with h3 | h3
      · have := ((hs p r).2.2 h3).trans ((ht r q).1.2 h2) hij hjl
        simpa using this
      · have := ((hs p r).1.2 h1).trans ((ht r q).2.2 h3) hij hjl
        simpa using this

theorem Rep.snoc {A : NBA α} {w : ℕ → α} {i j : ℕ} {s : A.Prof} (hs : A.Rep w i j s)
    (hij : i ≤ j) : A.Rep w i (j + 1) (A.comp s (A.lp (w j))) :=
  hs.comp (A.rep_letter w j) hij (Nat.le_succ j)

theorem exists_rep (A : NBA α) (w : ℕ → α) (i j : ℕ) (hij : i ≤ j) : ∃ s, A.Rep w i j s := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨_, A.rep_nil w i⟩
  | succ j hij ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, hs.snoc hij⟩

end NBA

/-! ### Complementation -/

/-- `3 ^ n`. -/
def pow3 : Fuel → Fuel
  | .zero => .succ .zero
  | .succ n => Fuel.add (pow3 n) (Fuel.add (pow3 n) (pow3 n))

@[simp] theorem val_pow3 (n : Fuel) : (pow3 n).val = 3 ^ n.val := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow3, Fuel.val_add, ih, Fuel.val, pow_succ]; ring

namespace NBA

variable {α : Type}

theorem Path.weaken {A : NBA α} {w : ℕ → α} {i j : ℕ} {p q : A.σ} {b : Bool}
    (h : A.Path w i j p q b) : A.Path w i j p q false := by
  cases b
  · exact h
  · exact h.mono

/-- Words with a factorization of profiles `s` (prefix) and `t` (blocks) are accepted. -/
def Good (A : NBA α) (s t : A.Prof) : Prop := ∃ q₀ ∈ A.init, ∃ q, 1 ≤ s q₀ q ∧ t q q = 2

instance (A : NBA α) (s t : A.Prof) : Decidable (A.Good s t) :=
  inferInstanceAs (Decidable (∃ q₀ ∈ A.init, ∃ q, 1 ≤ s q₀ q ∧ t q q = 2))

/-- The pairs of profiles of the factorizations of rejected words. -/
def Valid (A : NBA α) (s t : A.Prof) : Prop := A.comp s t = s ∧ A.comp t t = t ∧ ¬ A.Good s t

instance (A : NBA α) (s t : A.Prof) : Decidable (A.Valid s t) :=
  inferInstanceAs (Decidable (A.comp s t = s ∧ A.comp t t = t ∧ ¬ A.Good s t))

theorem not_accepts_of_factor (A : NBA α) (w : ℕ → α) {s t : A.Prof} (hG : ¬ A.Good s t)
    (K : ℕ → Prop) (hK : ∀ N, ∃ m, N ≤ m ∧ K m) (h0 : ∀ m, K m → A.Rep w 0 m s)
    (h1 : ∀ m m', K m → K m' → m < m' → A.Rep w m m' t) : ¬ A.Accepts w := by
  classical
  rintro ⟨ρ, ⟨hρ0, hρ⟩, hacc⟩
  have hKi : {m | K m}.Infinite := Set.infinite_of_forall_exists_gt fun N =>
    let ⟨m, hm, hKm⟩ := hK (N + 1); ⟨m, hKm, by omega⟩
  obtain ⟨q, hq⟩ := infinite_fiber hKi ρ
  obtain ⟨m₁, ⟨hK₁, hq₁⟩⟩ := hq.nonempty
  obtain ⟨a, ha, ha'⟩ := hacc (m₁ + 1)
  obtain ⟨m₂, ⟨hK₂, hq₂⟩, hm₂⟩ := hq.exists_gt a
  have hp := path_of_run hρ m₁ m₂
  rw [decide_eq_true ⟨a, by omega, hm₂.le, ha'⟩, hq₁, hq₂] at hp
  have hp0 := (path_of_run hρ 0 m₁).weaken
  rw [hq₁] at hp0
  exact hG ⟨ρ 0, hρ0, q, ((h0 m₁ hK₁) _ _).1.1 hp0, ((h1 m₁ m₂ hK₁ hK₂ (by omega)) _ _).2.1 hp⟩

theorem exists_factor (A : NBA α) (w : ℕ → α) (h : ¬ A.Accepts w) :
    ∃ s t, A.Valid s t ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ 0 < k 0 ∧ A.Rep w 0 (k 0) s ∧
      ∀ j, A.Rep w (k j) (k (j + 1)) t := by
  classical
  let c : ℕ → ℕ → A.Prof := fun i j =>
    if h : i ≤ j then (A.exists_rep w i j h).choose else A.idP
  have hc' : ∀ i j, i ≤ j → A.Rep w i j (c i j) := fun i j h => by
    simp only [c, dif_pos h]; exact (A.exists_rep w i j h).choose_spec
  have hc : ∀ i j l, i ≤ j → j ≤ l → c i l = A.comp (c i j) (c j l) := fun i j l h1 h2 =>
    (hc' i l (h1.trans h2)).unique ((hc' i j h1).comp (hc' j l h2) h1 h2)
  obtain ⟨k, t, hk, htt, hkt⟩ := ramsey_additive A.comp c hc
  have hk01 : k 0 ≤ k 1 := hk.monotone (by norm_num)
  have hk12 : k 1 ≤ k 2 := hk.monotone (by norm_num)
  have hst : A.comp (c 0 (k 1)) t = c 0 (k 1) := by
    rw [← hkt 1 2 (by norm_num), ← hc 0 (k 1) (k 2) (Nat.zero_le _) hk12,
      hc 0 (k 0) (k 2) (Nat.zero_le _) (hk01.trans hk12), hc 0 (k 0) (k 1) (Nat.zero_le _) hk01,
      hkt 0 1 (by norm_num), hkt 0 2 (by norm_num)]
  refine ⟨c 0 (k 1), t, ⟨hst, htt, ?_⟩, fun j => k (j + 1), fun a b hab => hk (by omega),
    (Nat.zero_le (k 0)).trans_lt (hk zero_lt_one), hc' _ _ (Nat.zero_le _), fun j => ?_⟩
  · rintro ⟨q₀, hq₀, q, h1, h2⟩
    refine h (A.accepts_of_blocks w (fun j => k (j + 1)) (fun a b hab => hk (by omega)) q₀ hq₀
      (fun _ => q) (fun _ => true) false (((hc' 0 (k 1) (Nat.zero_le _)) q₀ q).1.2 h1)
      (fun j => ?_) (fun N => ⟨N, le_rfl, rfl⟩))
    have := hc' (k (j + 1)) (k (j + 1 + 1)) (hk.monotone (by omega))
    rw [hkt _ _ (by omega)] at this
    exact ((this q q).2.2 h2)
  · have := hc' (k (j + 1)) (k (j + 1 + 1)) (hk.monotone (by omega))
    rwa [hkt _ _ (by omega)] at this

/-- The complement automaton. Its states `(s, t, ph, c, f)` hold the guessed profiles `s` of the
prefix and `t` of the blocks, whether the prefix is over, the profile `c` of what has been read
since the last cut, and whether a cut was just made. -/
@[reducible] def compl (A : NBA α) : NBA α where
  σ := A.Prof × A.Prof × Bool × A.Prof × Bool
  dec := inferInstanceAs (DecidableEq (A.Prof × A.Prof × Bool × A.Prof × Bool))
  fin := inferInstanceAs (Fintype (A.Prof × A.Prof × Bool × A.Prof × Bool))
  size := Fuel.mul (Fuel.ofNat 4) (Fuel.mul (pow3 (Fuel.mul A.size A.size))
    (Fuel.mul (pow3 (Fuel.mul A.size A.size)) (pow3 (Fuel.mul A.size A.size))))
  hsize := by
    have hP : Fintype.card A.Prof ≤ (pow3 (Fuel.mul A.size A.size)).val := by
      rw [val_pow3, Fuel.val_mul, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul A.hsize A.hsize)
    simp only [Fintype.card_prod, Fintype.card_bool, Fuel.val_mul, Fuel.val_ofNat]
    generalize Fintype.card A.Prof = P at hP
    generalize (pow3 (Fuel.mul A.size A.size)).val = Q at hP
    calc P * (P * (2 * (P * 2))) = 4 * (P * (P * P)) := by ring
      _ ≤ 4 * (Q * (Q * Q)) := by gcongr
  init := (Finset.univ.filter fun st : A.Prof × A.Prof => A.Valid st.1 st.2).image
    fun st => (st.1, st.2, false, A.idP, false)
  step x a :=
    insert (x.1, x.2.1, x.2.2.1, A.comp x.2.2.2.1 (A.lp a), false)
      (if A.comp x.2.2.2.1 (A.lp a) = (if x.2.2.1 then x.2.1 else x.1) then
        {(x.1, x.2.1, true, A.idP, true)} else ∅)
  acc x := x.2.2.2.2

theorem mem_compl_step (A : NBA α) (x x' : A.compl.σ) (a : α) :
    x' ∈ A.compl.step x a ↔ x' = (x.1, x.2.1, x.2.2.1, A.comp x.2.2.2.1 (A.lp a), false) ∨
      (A.comp x.2.2.2.1 (A.lp a) = (if x.2.2.1 then x.2.1 else x.1) ∧
        x' = (x.1, x.2.1, true, A.idP, true)) := by
  change x' ∈ insert _ (ite _ _ _) ↔ _
  rw [Finset.mem_insert]
  split_ifs with h <;> simp_all

/-- Following the guessed profiles from a cut. -/
theorem compl_segment (A : NBA α) (w : ℕ → α) (s t : A.Prof) (ph f₀ : Bool) (i j : ℕ)
    (hij : i < j) (hr : A.Rep w i j (if ph then t else s)) :
    A.compl.Path w i j (s, t, ph, A.idP, f₀) (s, t, true, A.idP, true) true := by
  have key : ∀ n, ∃ c f, A.Rep w i (i + n) c ∧
      A.compl.Path w i (i + n) (s, t, ph, A.idP, f₀) (s, t, ph, c, f) false := by
    intro n
    induction n with
    | zero => exact ⟨A.idP, f₀, A.rep_nil w i, A.compl.path_nil w i _⟩
    | succ n ih =>
      obtain ⟨c, f, hc, hp⟩ := ih
      exact ⟨_, false, hc.snoc (by omega),
        hp.snoc (by omega) ((A.mem_compl_step _ _ _).2 (Or.inl rfl))⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨c, f, hc, hp⟩ := key n
  have h := (hc.snoc (by omega)).unique hr
  exact hp.snoc (by omega) ((A.mem_compl_step _ _ _).2 (Or.inr ⟨h, rfl⟩))

theorem accepts_compl (A : NBA α) (w : ℕ → α) : A.compl.Accepts w ↔ ¬ A.Accepts w := by
  constructor
  · rintro ⟨ρ, ⟨hρ0, hρ⟩, hacc⟩
    obtain ⟨⟨s, t⟩, hst, he⟩ := Finset.mem_image.1 hρ0
    have hv : A.Valid s t := (Finset.mem_filter.1 hst).2
    let K : ℕ → Prop := fun m => (ρ m).2.2.2.2 = true
    have J : ∀ m, (ρ m).1 = s ∧ (ρ m).2.1 = t ∧
        ((ρ m).2.2.1 = false → A.Rep w 0 m (ρ m).2.2.2.1 ∧ ∀ i ≤ m, ¬ K i) ∧
        ((ρ m).2.2.1 = true → ∃ i ≤ m, K i ∧ A.Rep w i m (ρ m).2.2.2.1 ∧
          (∀ i', i < i' → i' ≤ m → ¬ K i') ∧
          ∀ i' ≤ i, K i' → A.Rep w 0 i' s ∧ (i' < i → A.Rep w i' i t)) := by
      intro m
      induction m with
      | zero =>
        rw [← he]
        refine ⟨rfl, rfl, fun _ => ⟨A.rep_nil w 0, fun i hi => ?_⟩, fun h => absurd h (by simp)⟩
        obtain rfl : i = 0 := by omega
        simp [K, ← he]
      | succ m ih =>
        obtain ⟨h1, h2, h3, h4⟩ := ih
        have hK : K (m + 1) ↔ (ρ (m + 1)).2.2.2.2 = true := Iff.rfl
        rcases (A.mem_compl_step _ _ _).1 (hρ m) with h | ⟨hc, h⟩
        · rw [h] at hK ⊢
          simp only [h1, h2, true_and] at hK ⊢
          refine ⟨fun hph => ⟨(h3 hph).1.snoc (by omega), fun i hi hKi => ?_⟩, fun hph => ?_⟩
          · rcases lt_or_eq_of_le hi with hi | rfl
            · exact (h3 hph).2 i (by omega) hKi
            · simp at hK; exact hK hKi
          · obtain ⟨i, hi, hKi, hr, hn, hc⟩ := h4 hph
            refine ⟨i, by omega, hKi, hr.snoc hi, fun i' hi' hi'' hKi' => ?_, hc⟩
            rcases lt_or_eq_of_le hi'' with hi'' | rfl
            · exact hn i' hi' (by omega) hKi'
            · simp at hK; exact hK hKi'
        · rw [h] at hK ⊢
          simp only [h1, h2, true_and] at hK hc ⊢
          refine ⟨fun h => absurd h (by simp), fun _ => ⟨m + 1, le_rfl, hK.2 trivial,
            A.rep_nil w _, fun i' h h' => by omega, fun i' hi' hKi' => ?_⟩⟩
          cases hph : (ρ m).2.2.1
          · rw [hph] at hc; simp only [Bool.false_eq_true, ite_false] at hc
            obtain ⟨hr, hn⟩ := h3 hph
            have hr' := (hr.snoc (Nat.zero_le m))
            rw [hc] at hr'
            rcases lt_or_eq_of_le hi' with hi' | rfl
            · exact absurd hKi' (hn i' (by omega))
            · exact ⟨hr', fun h => by omega⟩
          · rw [hph] at hc; simp only [ite_true] at hc
            obtain ⟨i, hi, hKi, hr, hn, hc'⟩ := h4 hph
            have hr' := (hr.snoc hi)
            rw [hc] at hr'
            have hs : A.Rep w 0 (m + 1) s := by
              have := ((hc' i le_rfl hKi).1.comp hr' (Nat.zero_le _) (by omega))
              rwa [hv.1] at this
            rcases lt_or_eq_of_le hi' with hi' | rfl
            · have hi'i : i' ≤ i := by
                by_contra hlt
                exact hn i' (by omega) (by omega) hKi'
              refine ⟨(hc' i' hi'i hKi').1, fun _ => ?_⟩
              rcases hi'i.lt_or_eq with hlt | rfl
              · have := ((hc' i' hi'i hKi').2 hlt).comp hr' hlt.le (by omega)
                rwa [hv.2.1] at this
              · exact hr'
            · exact ⟨hs, fun h => by omega⟩
    have hKm : ∀ m, K m → ∀ i' ≤ m, K i' → A.Rep w 0 i' s ∧ (i' < m → A.Rep w i' m t) := by
      intro m hm
      obtain ⟨-, -, h3, h4⟩ := J m
      cases hph : (ρ m).2.2.1
      · exact absurd hm ((h3 hph).2 m le_rfl)
      · obtain ⟨i, hi, hKi, -, hn, hc⟩ := h4 hph
        obtain rfl : i = m := by
          by_contra hne
          exact hn m (by omega) le_rfl hm
        exact hc
    exact A.not_accepts_of_factor w hv.2.2 K hacc (fun m hm => (hKm m hm m le_rfl hm).1)
      (fun m m' hm hm' hlt => (hKm m' hm' m hlt.le hm).2 hlt)
  · intro h
    obtain ⟨s, t, hv, k, hk, hk0, hs, ht⟩ := A.exists_factor w h
    refine A.compl.accepts_of_blocks w k hk (s, t, false, A.idP, false)
      (Finset.mem_image.2 ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      (fun _ => (s, t, true, A.idP, true)) (fun _ => true) true
      (A.compl_segment w s t false false 0 (k 0) hk0 hs)
      (fun j => A.compl_segment w s t true true (k j) (k (j + 1)) (hk (Nat.lt_succ_self j)) (ht j))
      (fun N => ⟨N, le_rfl, rfl⟩)

end NBA

/-! ### Emptiness of Büchi automata over `Unit` -/

namespace NBA

/-- One-step successors of a set of states on `()`. -/
def stepSet (A : NBA Unit) (S : Finset A.σ) : Finset A.σ :=
  S.biUnion fun p => A.step p ()

/-- Add one-step successors. -/
def reachStep (A : NBA Unit) (S : Finset A.σ) : Finset A.σ :=
  S ∪ A.stepSet S

/-- Iterate `reachStep` until fixpoint, bounded by `Fuel`. -/
def iterReach (A : NBA Unit) : Fuel → Finset A.σ → Finset A.σ
  | .zero, S => S
  | .succ f, S =>
    let S' := A.reachStep S
    if S' ⊆ S then S else A.iterReach f S'

/-- Whether `A` accepts the unique infinite word `fun _ => ()`. -/
def isNonempty (A : NBA Unit) : Bool :=
  decide (∃ q ∈ A.iterReach A.size A.init, A.acc q = true ∧ q ∈ A.iterReach A.size (A.step q ()))

theorem subset_iterReach (A : NBA Unit) (f : Fuel) (S : Finset A.σ) :
    S ⊆ A.iterReach f S := by
  induction f generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ f ih =>
    simp only [iterReach]
    split_ifs with h
    · exact Finset.Subset.rfl
    · exact Finset.subset_union_left.trans (ih _)

theorem iterReach_closed (A : NBA Unit) (f : Fuel) (S : Finset A.σ)
    (hf : Fintype.card A.σ ≤ S.card + f.val) :
    A.stepSet (A.iterReach f S) ⊆ A.iterReach f S := by
  induction f generalizing S with
  | zero =>
    simp only [Fuel.val, add_zero] at hf
    have hU : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hf)
    rw [iterReach, hU]
    exact Finset.subset_univ _
  | succ f ih =>
    simp only [iterReach]
    split_ifs with h
    · exact Finset.subset_union_right.trans h
    · apply ih
      have hss : S ⊂ A.reachStep S := Finset.ssubset_iff_subset_ne.2
        ⟨Finset.subset_union_left, fun heq => h (heq ▸ Finset.Subset.rfl)⟩
      have hlt : S.card < (A.reachStep S).card := Finset.card_lt_card hss
      simp only [Fuel.val] at hf
      omega

theorem mem_iterReach_imp (A : NBA Unit) (f : Fuel) (S : Finset A.σ) {q : A.σ}
    (hq : q ∈ A.iterReach f S) :
    ∃ p ∈ S, Relation.ReflTransGen (fun x y => y ∈ A.step x ()) p q := by
  induction f generalizing S with
  | zero =>
    exact ⟨q, hq, Relation.ReflTransGen.refl⟩
  | succ f ih =>
    simp only [iterReach] at hq
    split_ifs at hq with h
    · exact ⟨q, hq, Relation.ReflTransGen.refl⟩
    · obtain ⟨r, hr, hrq⟩ := ih (A.reachStep S) hq
      rcases Finset.mem_union.1 hr with hr | hr
      · exact ⟨r, hr, hrq⟩
      · obtain ⟨p, hp, hpr⟩ := Finset.mem_biUnion.1 hr
        exact ⟨p, hp, Relation.ReflTransGen.head hpr hrq⟩

theorem mem_iterReach_of_reflTransGen (A : NBA Unit) (S : Finset A.σ) {p q : A.σ}
    (hp : p ∈ S) (h : Relation.ReflTransGen (fun x y => y ∈ A.step x ()) p q) :
    q ∈ A.iterReach A.size S := by
  have hcl := A.iterReach_closed A.size S (A.hsize.trans (Nat.le_add_left _ _))
  induction h with
  | refl => exact A.subset_iterReach A.size S hp
  | tail _ hstep ih =>
    exact hcl (Finset.mem_biUnion.2 ⟨_, ih, hstep⟩)

theorem path_shift_unit (A : NBA Unit) {i j k : ℕ} {p q : A.σ} {b : Bool}
    (h : A.Path (fun _ => ()) i j p q b) :
    A.Path (fun _ => ()) (i + k) (j + k) p q b := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  refine ⟨fun m => ρ (m - k), ?_, ?_, fun m hm hm' => ?_, fun hb => ?_⟩
  · simp [h1]
  · simp [h2]
  · dsimp only
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub]
    exact h3 (m - k) (by omega) (by omega)
  · obtain ⟨m, hm1, hm2, hacc⟩ := h4 hb
    exact ⟨m + k, by omega, by omega, by simp [hacc]⟩

theorem exists_path_of_reflTransGen (A : NBA Unit) {p q : A.σ}
    (h : Relation.ReflTransGen (fun x y => y ∈ A.step x ()) p q) :
    ∃ n, A.Path (fun _ => ()) 0 n p q false := by
  induction h with
  | refl => exact ⟨0, A.path_nil _ 0 p⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, (hn.snoc (Nat.zero_le n) hstep).weaken⟩

theorem reflTransGen_of_path (A : NBA Unit) {i j : ℕ} {p q : A.σ} {b : Bool}
    (h : A.Path (fun _ => ()) i j p q b) (hij : i ≤ j) :
    Relation.ReflTransGen (fun x y => y ∈ A.step x ()) p q := by
  obtain ⟨ρ, rfl, rfl, hstep, -⟩ := h
  induction j, hij using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ j hij ih =>
    exact (ih (fun m hm hm' => hstep m hm (by omega))).tail (hstep j hij (Nat.lt_succ_self j))

theorem isNonempty_iff (A : NBA Unit) :
    A.isNonempty = true ↔ A.Accepts (fun _ => ()) := by
  simp only [isNonempty, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hacc, hcyc⟩
    obtain ⟨q₀, hq₀, hreach⟩ := A.mem_iterReach_imp A.size A.init hq
    obtain ⟨r, hr, hreach'⟩ := A.mem_iterReach_imp A.size (A.step q ()) hcyc
    obtain ⟨m, hm⟩ := A.exists_path_of_reflTransGen hreach
    obtain ⟨d, hd⟩ := A.exists_path_of_reflTransGen hreach'
    have hcycle : A.Path (fun _ => ()) 0 (d + 1) q q true := by
      have h1 : A.Path (fun _ => ()) 0 1 q r false :=
        ((A.path_nil _ 0 q).snoc le_rfl hr).weaken
      have h2 := A.path_shift_unit (k := 1) hd
      have h3 := h1.trans h2 (Nat.zero_le 1) (by omega)
      obtain ⟨ρ, e1, e2, e3, -⟩ := h3
      exact ⟨ρ, e1, e2, e3, fun _ => ⟨d + 1, Nat.succ_pos d, le_rfl, e2 ▸ hacc⟩⟩
    refine A.accepts_of_blocks (fun _ => ()) (fun j => m + j * (d + 1)) ?_ q₀ hq₀
      (fun _ => q) (fun _ => true) false (by simpa using hm) (fun j => ?_)
      (fun N => ⟨N, le_rfl, rfl⟩)
    · intro a b hab
      dsimp only
      have : a * (d + 1) < b * (d + 1) := Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos d)
      omega
    · have hsh := A.path_shift_unit (k := m + j * (d + 1)) hcycle
      have heq1 : 0 + (m + j * (d + 1)) = m + j * (d + 1) := by omega
      have heq2 : d + 1 + (m + j * (d + 1)) = m + (j + 1) * (d + 1) := by ring
      rwa [heq1, heq2] at hsh
  · rintro ⟨ρ, ⟨hρ0, hρ⟩, hacc⟩
    have hinf : {m | A.acc (ρ m) = true}.Infinite :=
      Set.infinite_of_forall_exists_gt fun N =>
        let ⟨m, hm, ha⟩ := hacc (N + 1); ⟨m, ha, by omega⟩
    obtain ⟨q, hq⟩ := infinite_fiber hinf ρ
    obtain ⟨m₁, ⟨ha₁, hq₁⟩⟩ := hq.nonempty
    obtain ⟨m₂, ⟨-, hq₂⟩, hm⟩ := hq.exists_gt m₁
    refine ⟨q, ?_, hq₁ ▸ ha₁, ?_⟩
    · have hp := (path_of_run hρ 0 m₁).weaken
      rw [hq₁] at hp
      exact A.mem_iterReach_of_reflTransGen A.init hρ0 (A.reflTransGen_of_path hp (Nat.zero_le _))
    · have hp := (path_of_run hρ (m₁ + 1) m₂).weaken
      rw [hq₂] at hp
      exact A.mem_iterReach_of_reflTransGen (A.step q ()) (hq₁ ▸ hρ m₁)
        (A.reflTransGen_of_path hp (by omega))

end NBA

/-! ### Atomic automata and formula translation for S1S -/

open FirstOrder FirstOrder.Language FODecide.Theories

/-- Encode a tuple of subsets of `ℕ` as an infinite word of bit-vectors. -/
noncomputable def enc {n : ℕ} (xs : Fin n → Set ℕ) : ℕ → (Fin n → Bool) :=
  fun m i => @decide (m ∈ xs i) (Classical.propDecidable _)

theorem enc_eq_true_iff {n : ℕ} (xs : Fin n → Set ℕ) (m : ℕ) (i : Fin n) :
    enc xs m i = true ↔ m ∈ xs i := by
  simp [enc]

/-- Automaton accepting nothing. -/
@[reducible] def emptyNBA (α : Type) : NBA α where
  σ := Unit
  size := Fuel.ofNat 1
  hsize := by simp [Fuel.val_ofNat]
  init := ∅
  step _ _ := ∅
  acc _ := false

theorem accepts_emptyNBA (α : Type) (w : ℕ → α) : ¬ (emptyNBA α).Accepts w := by
  rintro ⟨ρ, ⟨h0, -⟩, -⟩
  simp [emptyNBA] at h0

/-- Automaton over `Bool × Bool` accepting when the two tracks are equal everywhere. -/
@[reducible] def eqNBA : NBA (Bool × Bool) where
  σ := Unit
  size := Fuel.ofNat 1
  hsize := by simp [Fuel.val_ofNat]
  init := {()}
  step _ p := if p.1 = p.2 then {()} else ∅
  acc _ := true

theorem accepts_eqNBA (w : ℕ → Bool × Bool) :
    eqNBA.Accepts w ↔ ∀ m, (w m).1 = (w m).2 := by
  constructor
  · rintro ⟨ρ, ⟨-, hs⟩, -⟩ m
    have := hs m
    simp only [eqNBA] at this
    split_ifs at this with h
    · exact h
    · simp at this
  · intro h
    refine ⟨fun _ => (), ⟨Finset.mem_singleton_self (), fun m => ?_⟩, fun N => ⟨N, le_rfl, rfl⟩⟩
    simp [eqNBA, h m]

/-- Automaton over `Bool × Bool` accepting when the first track implies the second everywhere. -/
@[reducible] def subsetNBA : NBA (Bool × Bool) where
  σ := Unit
  size := Fuel.ofNat 1
  hsize := by simp [Fuel.val_ofNat]
  init := {()}
  step _ p := if !p.1 || p.2 then {()} else ∅
  acc _ := true

theorem accepts_subsetNBA (w : ℕ → Bool × Bool) :
    subsetNBA.Accepts w ↔ ∀ m, (w m).1 = true → (w m).2 = true := by
  constructor
  · rintro ⟨ρ, ⟨-, hs⟩, -⟩ m h1
    have := hs m
    simp only [subsetNBA] at this
    split_ifs at this with h
    · simpa [h1] using h
    · simp at this
  · intro h
    refine ⟨fun _ => (), ⟨Finset.mem_singleton_self (), fun m => ?_⟩, fun N => ⟨N, le_rfl, rfl⟩⟩
    have hm : (!(w m).1 || (w m).2) = true := by
      cases h1 : (w m).1
      · rfl
      · simp [h m h1]
    simp [subsetNBA, hm]

/-- Automaton over `Bool × Bool` accepting when track 1 is `{k}` and track 2 is `{k + 1}`. -/
@[reducible] def succNBA : NBA (Bool × Bool) where
  σ := Fin 3
  size := Fuel.ofNat 3
  hsize := by simp [Fuel.val_ofNat]
  init := {0}
  step q p :=
    if q = 0 then
      if p = (false, false) then {0}
      else if p = (true, false) then {1}
      else ∅
    else if q = 1 then
      if p = (false, true) then {2} else ∅
    else
      if p = (false, false) then {2} else ∅
  acc q := q == 2

theorem accepts_succNBA (w : ℕ → Bool × Bool) :
    succNBA.Accepts w ↔
      ∃ k, (∀ m, (w m).1 = true ↔ m = k) ∧ (∀ m, (w m).2 = true ↔ m = k + 1) := by
  constructor
  · rintro ⟨ρ, ⟨h0, hs⟩, hacc⟩
    have hρ0 : ρ 0 = 0 := Finset.mem_singleton.1 h0
    have step_cases : ∀ m,
        (ρ m = 0 ∧ w m = (false, false) ∧ ρ (m + 1) = 0) ∨
        (ρ m = 0 ∧ w m = (true, false) ∧ ρ (m + 1) = 1) ∨
        (ρ m = 1 ∧ w m = (false, true) ∧ ρ (m + 1) = 2) ∨
        (ρ m = 2 ∧ w m = (false, false) ∧ ρ (m + 1) = 2) := by
      intro m
      have hm := hs m
      simp only [succNBA] at hm
      have hq3 : ρ m = 0 ∨ ρ m = 1 ∨ ρ m = 2 := by
        have := (ρ m).isLt
        rcases hval : (ρ m).val with _ | _ | _ | k
        · exact Or.inl (Fin.ext hval)
        · exact Or.inr (Or.inl (Fin.ext hval))
        · exact Or.inr (Or.inr (Fin.ext hval))
        · omega
      rcases hq3 with hq | hq | hq
      · rw [hq] at hm; simp only [ite_true] at hm
        split_ifs at hm with h1 h2
        · exact Or.inl ⟨hq, h1, Finset.mem_singleton.1 hm⟩
        · exact Or.inr (Or.inl ⟨hq, h2, Finset.mem_singleton.1 hm⟩)
        · simp at hm
      · rw [hq] at hm; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true] at hm
        split_ifs at hm with h1
        · exact Or.inr (Or.inr (Or.inl ⟨hq, h1, Finset.mem_singleton.1 hm⟩))
        · simp at hm
      · rw [hq] at hm
        simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false] at hm
        split_ifs at hm with h1
        · exact Or.inr (Or.inr (Or.inr ⟨hq, h1, Finset.mem_singleton.1 hm⟩))
        · simp at hm
    have hstay2 : ∀ m, ρ m = 2 → ∀ n, m ≤ n → ρ n = 2 := by
      intro m hm n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact hm
      | succ n _ ih =>
        rcases step_cases n with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ <;>
          simp_all
    obtain ⟨N, -, hN⟩ := hacc 0
    have hN2 : ρ N = 2 := by simpa [succNBA] using hN
    have hex1 : ∃ m, ρ m = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ m, ρ m = 0 := by
        intro m
        induction m with
        | zero => exact hρ0
        | succ m ih =>
          rcases step_cases m with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact h
          · exact absurd h (hno (m + 1))
          · rw [ih] at h; exact absurd h (by decide)
          · rw [ih] at h; exact absurd h (by decide)
      have := hall0 N
      rw [hN2] at this
      exact absurd this (by decide)
    obtain ⟨m₁, hm₁⟩ := hex1
    have hm₁_pos : 0 < m₁ := by
      by_contra h0'
      have : m₁ = 0 := by omega
      subst this; rw [hρ0] at hm₁; exact absurd hm₁ (by decide)
    obtain ⟨k, rfl⟩ : ∃ k, m₁ = k + 1 := ⟨m₁ - 1, by omega⟩
    have hbef : ∀ m ≤ k, ρ m = 0 := by
      intro m hm
      by_contra hne
      have hge1 : ∀ n, m ≤ n → ρ n ≠ 0 := by
        intro n hmn
        induction n, hmn using Nat.le_induction with
        | base => exact hne
        | succ n _ ih =>
          rcases step_cases n with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact absurd h ih
          · exact absurd h ih
          · rw [h]; decide
          · rw [h]; decide
      have hk0 : ρ k = 0 := by
        rcases step_cases k with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · rw [hm₁] at h; exact absurd h (by decide)
        · exact h
        · rw [hm₁] at h; exact absurd h (by decide)
        · rw [hm₁] at h; exact absurd h (by decide)
      exact hge1 k hm hk0
    have haft : ∀ m, k + 2 ≤ m → ρ m = 2 := by
      have hk2 : ρ (k + 2) = 2 := by
        rcases step_cases (k + 1) with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
        · rw [hm₁] at h; exact absurd h (by decide)
        · rw [hm₁] at h; exact absurd h (by decide)
        · exact h
        · rw [hm₁] at h; exact absurd h (by decide)
      exact hstay2 (k + 2) hk2
    have hwk : w k = (true, false) := by
      rcases step_cases k with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rw [hm₁] at h; exact absurd h (by decide)
      · exact h
      · rw [hm₁] at h; exact absurd h (by decide)
      · rw [hm₁] at h; exact absurd h (by decide)
    have hwk1 : w (k + 1) = (false, true) := by
      rcases step_cases (k + 1) with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
      · rw [hm₁] at h; exact absurd h (by decide)
      · rw [hm₁] at h; exact absurd h (by decide)
      · exact h
      · rw [hm₁] at h; exact absurd h (by decide)
    have hw_other : ∀ m, m ≠ k → m ≠ k + 1 → w m = (false, false) := by
      intro m h1 h2
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hm0 := hbef m (by omega)
        have hm10 := hbef (m + 1) (by omega)
        rcases step_cases m with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact h
        · rw [hm10] at h; exact absurd h (by decide)
        · rw [hm0] at h; exact absurd h (by decide)
        · rw [hm0] at h; exact absurd h (by decide)
      · have hm2 := haft m (by omega)
        rcases step_cases m with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
        · rw [hm2] at h; exact absurd h (by decide)
        · rw [hm2] at h; exact absurd h (by decide)
        · rw [hm2] at h; exact absurd h (by decide)
        · exact h
    refine ⟨k, fun m => ?_, fun m => ?_⟩
    · by_cases h1 : m = k
      · subst h1; simp [hwk]
      · by_cases h2 : m = k + 1
        · subst h2; simp [hwk1]
        · simp [hw_other m h1 h2, h1]
    · by_cases h2 : m = k + 1
      · subst h2; simp [hwk1]
      · by_cases h1 : m = k
        · subst h1; simp [hwk]
        · simp [hw_other m h1 h2, h2]
  · rintro ⟨k, h1, h2⟩
    let ρ : ℕ → Fin 3 := fun m => if m ≤ k then 0 else if m = k + 1 then 1 else 2
    refine ⟨ρ, ⟨by simp [ρ], fun m => ?_⟩, fun N => ⟨max N (k + 2), le_max_left _ _, ?_⟩⟩
    · simp only [succNBA]
      by_cases hm : m < k
      · have hw : w m = (false, false) := Prod.ext
          (Bool.eq_false_iff.2 fun h => by have := (h1 m).1 h; omega)
          (Bool.eq_false_iff.2 fun h => by have := (h2 m).1 h; omega)
        have hρm : ρ m = 0 := by simp [ρ, hm.le]
        have hρm1 : ρ (m + 1) = 0 := by simp [ρ, show m + 1 ≤ k by omega]
        simp [hρm, hρm1, hw]
      · by_cases hmk : m = k
        · subst hmk
          have hw : w m = (true, false) := Prod.ext
            ((h1 m).2 rfl)
            (Bool.eq_false_iff.2 fun h => by have := (h2 m).1 h; omega)
          have hρm : ρ m = 0 := by simp [ρ]
          have hρm1 : ρ (m + 1) = 1 := by simp [ρ, show ¬ m + 1 ≤ m by omega]
          simp [hρm, hρm1, hw]
        · by_cases hmk1 : m = k + 1
          · subst hmk1
            have hw : w (k + 1) = (false, true) := Prod.ext
              (Bool.eq_false_iff.2 fun h => by have := (h1 (k + 1)).1 h; omega)
              ((h2 (k + 1)).2 rfl)
            have hρm : ρ (k + 1) = 1 := by simp [ρ, show ¬ k + 1 ≤ k by omega]
            have hρm1 : ρ (k + 2) = 2 := by simp [ρ, show ¬ k + 2 ≤ k by omega]
            simp [hρm, hρm1, hw]
          · have hw : w m = (false, false) := Prod.ext
              (Bool.eq_false_iff.2 fun h => by have := (h1 m).1 h; omega)
              (Bool.eq_false_iff.2 fun h => by have := (h2 m).1 h; omega)
            have hρm : ρ m = 2 := by simp [ρ, show ¬ m ≤ k by omega, hmk1]
            have hρm1 : ρ (m + 1) = 2 := by
              simp [ρ, show ¬ m + 1 ≤ k by omega, hmk]
            simp [hρm, hρm1, hw]
    · have hρ : ρ (max N (k + 2)) = 2 := by
        simp [ρ, show ¬ max N (k + 2) ≤ k by omega, show max N (k + 2) ≠ k + 1 by omega]
      simp [hρ]

/-- Extract the bound-variable index of a term in `s1sLang` (which has no function symbols). -/
def termVar {n : ℕ} : s1sLang.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func f _ => Empty.elim f

theorem realize_termVar {n : ℕ} (xs : Fin n → Set ℕ) (t : s1sLang.Term (Empty ⊕ Fin n)) :
    t.realize (Sum.elim Empty.elim xs) = xs (termVar t) := by
  cases t with
  | var v => cases v with | inl e => exact Empty.elim e | inr i => rfl
  | func f _ => exact Empty.elim f

/-- Fibres of `Fin.init : (Fin (n + 1) → Bool) → (Fin n → Bool)`. -/
def liftSnoc {n : ℕ} (a : Fin n → Bool) : Finset (Fin (n + 1) → Bool) :=
  {Fin.snoc a false, Fin.snoc a true}

theorem mem_liftSnoc {n : ℕ} (a : Fin n → Bool) (b : Fin (n + 1) → Bool) :
    b ∈ liftSnoc a ↔ Fin.init b = a := by
  simp only [liftSnoc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) <;> exact Fin.init_snoc _ _
  · intro h
    have hb : b = Fin.snoc a (b (Fin.last n)) := by
      rw [← h, Fin.snoc_init_self]
    cases hlast : b (Fin.last n)
    · exact Or.inl (by rwa [hlast] at hb)
    · exact Or.inr (by rwa [hlast] at hb)

/-- Translate an `s1sLang` bounded formula to a Büchi automaton over `Fin n → Bool`. -/
def toNBA : {n : ℕ} → s1sLang.BoundedFormula Empty n → NBA (Fin n → Bool)
  | _, .falsum => emptyNBA _
  | _, .equal t₁ t₂ => eqNBA.comap fun a => (a (termVar t₁), a (termVar t₂))
  | _, .rel .subset ts => subsetNBA.comap fun a => (a (termVar (ts 0)), a (termVar (ts 1)))
  | _, .rel .succ ts => succNBA.comap fun a => (a (termVar (ts 0)), a (termVar (ts 1)))
  | _, .imp (.all (.imp φ .falsum)) .falsum => (toNBA φ).proj liftSnoc
  | _, .imp φ .falsum => (toNBA φ).compl
  | _, .imp φ ψ => (toNBA φ).compl.union (toNBA ψ)
  | _, .all φ => ((toNBA φ).compl.proj liftSnoc).compl

theorem accepts_proj_liftSnoc {n : ℕ} (A : NBA (Fin (n + 1) → Bool)) (xs : Fin n → Set ℕ) :
    (A.proj liftSnoc).Accepts (enc xs) ↔ ∃ X : Set ℕ, A.Accepts (enc (Fin.snoc xs X)) := by
  rw [NBA.accepts_proj _ mem_liftSnoc]
  constructor
  · rintro ⟨w', hw', hacc⟩
    let X : Set ℕ := {m | w' m (Fin.last n) = true}
    refine ⟨X, ?_⟩
    have hw : w' = enc (Fin.snoc xs X) := by
      funext m i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [enc, X]
      · have := congrFun (congrFun hw' m) j
        simp only [Function.comp_apply, Fin.init] at this
        rw [this]
        apply Bool.eq_iff_iff.2
        simp only [enc_eq_true_iff, Fin.snoc_castSucc]
    rwa [← hw]
  · rintro ⟨X, hacc⟩
    refine ⟨enc (Fin.snoc xs X), ?_, hacc⟩
    funext m i
    simp [Fin.init, enc, Fin.snoc_castSucc]

theorem accepts_toNBA {n : ℕ} (φ : s1sLang.BoundedFormula Empty n) (xs : Fin n → Set ℕ) :
    (toNBA φ).Accepts (enc xs) ↔ φ.Realize Empty.elim xs := by
  fun_induction toNBA φ with
  | case1 _ =>
    simp only [accepts_emptyNBA, BoundedFormula.Realize]
  | case2 _ t₁ t₂ =>
    simp only [NBA.accepts_comap, accepts_eqNBA, Function.comp_apply, BoundedFormula.Realize,
      realize_termVar]
    constructor
    · intro h
      ext m
      have hm := h m
      rw [← enc_eq_true_iff, ← enc_eq_true_iff, hm]
    · intro h m
      apply Bool.eq_iff_iff.2
      simp only [enc_eq_true_iff, h]
  | case3 _ ts =>
    simp only [NBA.accepts_comap, accepts_subsetNBA, Function.comp_apply,
      BoundedFormula.Realize, realize_termVar]
    change (∀ m, enc xs m (termVar (ts 0)) = true → enc xs m (termVar (ts 1)) = true) ↔
      xs (termVar (ts 0)) ⊆ xs (termVar (ts 1))
    simp only [enc_eq_true_iff]
    rfl
  | case4 _ ts =>
    simp only [NBA.accepts_comap, accepts_succNBA, Function.comp_apply,
      BoundedFormula.Realize, realize_termVar]
    change (∃ k, (∀ m, enc xs m (termVar (ts 0)) = true ↔ m = k) ∧
        (∀ m, enc xs m (termVar (ts 1)) = true ↔ m = k + 1)) ↔
      ∃ k, xs (termVar (ts 0)) = {k} ∧ xs (termVar (ts 1)) = {k + 1}
    simp only [enc_eq_true_iff]
    constructor <;> rintro ⟨k, h1, h2⟩
    · exact ⟨k, Set.ext h1, Set.ext h2⟩
    · exact ⟨k, fun m => by rw [h1]; rfl, fun m => by rw [h2]; rfl⟩
  | case5 _ φ ih =>
    simp only [accepts_proj_liftSnoc, BoundedFormula.Realize, ih, imp_false, not_forall, not_not]
  | case6 _ φ _ ih =>
    simp only [NBA.accepts_compl, ih, BoundedFormula.Realize, imp_false]
  | case7 _ φ ψ _ _ ihφ ihψ =>
    simp only [NBA.accepts_union, NBA.accepts_compl, ihφ, ihψ, BoundedFormula.realize_imp]
    tauto
  | case8 _ φ ih =>
    simp only [NBA.accepts_compl, accepts_proj_liftSnoc, BoundedFormula.realize_all, ih]
    push Not
    rfl

/-- Evaluate an S1S sentence, avoiding a top-level complementation when possible. -/
def runSentence : s1sLang.Sentence → Bool
  | .imp (.all (.imp φ .falsum)) .falsum =>
    (((toNBA φ).proj liftSnoc).comap (fun _ : Unit => Fin.elim0)).isNonempty
  | .imp φ .falsum => !((toNBA φ).comap (fun _ : Unit => Fin.elim0)).isNonempty
  | .all φ => !(((toNBA φ).compl.proj liftSnoc).comap (fun _ : Unit => Fin.elim0)).isNonempty
  | φ => ((toNBA φ).comap (fun _ : Unit => Fin.elim0)).isNonempty

theorem runSentence_iff (φ : s1sLang.Sentence) : runSentence φ = true ↔ Set ℕ ⊨ φ := by
  have heq : ((fun _ : Unit => (Fin.elim0 : Fin 0 → Bool)) ∘ fun _ : ℕ => ()) =
      enc (default : Fin 0 → Set ℕ) := by
    funext m i; exact i.elim0
  have hreal : ∀ ψ : s1sLang.Sentence,
      BoundedFormula.Realize ψ Empty.elim (default : Fin 0 → Set ℕ) ↔ Set ℕ ⊨ ψ := fun ψ => by
    simp only [Sentence.Realize, Formula.Realize]
    convert Iff.rfl
  cases φ with
  | falsum =>
    simp only [runSentence, NBA.isNonempty_iff, NBA.accepts_comap, heq, accepts_toNBA, hreal]
  | equal t₁ t₂ =>
    simp only [runSentence, NBA.isNonempty_iff, NBA.accepts_comap, heq, accepts_toNBA, hreal]
  | rel r ts =>
    simp only [runSentence, NBA.isNonempty_iff, NBA.accepts_comap, heq, accepts_toNBA, hreal]
  | all φ =>
    simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, NBA.isNonempty_iff,
      NBA.accepts_comap, heq, accepts_proj_liftSnoc, NBA.accepts_compl, accepts_toNBA, ← hreal]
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
            simp only [runSentence, NBA.isNonempty_iff, NBA.accepts_comap, heq,
              accepts_proj_liftSnoc, accepts_toNBA, ← hreal]
            simp only [BoundedFormula.Realize, imp_false, not_forall, not_not]
          | _ =>
            simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, NBA.isNonempty_iff,
              NBA.accepts_comap, heq, accepts_toNBA, ← hreal]
            simp only [BoundedFormula.Realize, imp_false]
        | _ =>
          simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, NBA.isNonempty_iff,
            NBA.accepts_comap, heq, accepts_toNBA, ← hreal]
          simp only [BoundedFormula.Realize, imp_false]
      | _ =>
        simp only [runSentence, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, NBA.isNonempty_iff,
          NBA.accepts_comap, heq, accepts_toNBA, ← hreal]
        simp only [BoundedFormula.Realize, imp_false]
    | _ =>
      simp only [runSentence, NBA.isNonempty_iff, NBA.accepts_comap, heq, accepts_toNBA, hreal]

/-- Decision procedure for S1S. -/
def dp : DecisionProcedure s1sLang (Set ℕ) :=
  DecisionProcedure.ofBool runSentence fun φ => (runSentence_iff φ).symm

theorem dp_isComplete : dp.IsComplete := DecisionProcedure.ofBool_isComplete _ _

end FODecide.S1S
