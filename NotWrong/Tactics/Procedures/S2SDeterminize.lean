/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Computable NBW → DPW Determinization (Piterman 2006)

This module implements:
1. Lazy unary `Fuel` and worklist BFS (`bfsReachable`) to materialize the reachable states of any
   computable deterministic automaton over a finite state type `S` into a `Fin N` automaton.
2. Nondeterministic Büchi (`NBW`), Nondeterministic Parity (`NPW`), and Deterministic Parity
   (`DPW`) word automata, plus `npwToNBW`.
3. Piterman's (2006) compact Safra-tree construction `nbwToDPW` and its full soundness and
   completeness proof `nbwToDPW_iff`.
-/

@[expose] public section

namespace FODecide.S2S

/-! ### Lazy unary fuel and reachable-state BFS -/

/-- Lazy unary natural numbers for terminating fixpoint/BFS loops without forcing huge exponents
    in the Lean kernel. -/
inductive Fuel
  | zero
  | succ (f : Fuel)

namespace Fuel

def val : Fuel → ℕ
  | zero => 0
  | succ f => f.val + 1

def ofNat : ℕ → Fuel
  | 0 => zero
  | n + 1 => succ (ofNat n)

def add (a : Fuel) : Fuel → Fuel
  | zero => a
  | succ b => succ (add a b)

def mul (a : Fuel) : Fuel → Fuel
  | zero => zero
  | succ b => add (mul a b) a

def pow (a : Fuel) : ℕ → Fuel
  | 0 => succ zero
  | n + 1 => mul (pow a n) a

@[simp] theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, val, ih]

@[simp] theorem val_add (a b : Fuel) : (add a b).val = a.val + b.val := by
  induction b with
  | zero => rfl
  | succ b ih => simp [add, val, ih]; omega

@[simp] theorem val_mul (a b : Fuel) : (mul a b).val = a.val * b.val := by
  induction b with
  | zero => simp [mul, val]
  | succ b ih => simp [mul, val_add, val, ih, Nat.mul_succ]

@[simp] theorem val_pow (a : Fuel) (n : ℕ) : (pow a n).val = a.val ^ n := by
  induction n with
  | zero => simp [pow, val]
  | succ n ih => simp [pow, val_mul, ih, Nat.pow_succ]

end Fuel

/-- Worklist BFS that stops immediately when `queue` is empty, without inspecting `fuel` further. -/
def bfsAux {S : Type} [DecidableEq S] (nexts : S → List S) :
    List S → Fuel → List S → List S
  | [], _, visited => visited
  | _ :: _, .zero, visited => visited
  | q :: qs, .succ f, visited =>
    let news := ((nexts q).filter fun s => decide (s ∉ visited ∧ s ≠ q ∧ s ∉ qs)).dedup
    bfsAux nexts (qs ++ news) f (q :: visited)

/-- Reachable states from `init` under `nexts`, bounded by `fuel`. -/
def bfsReachable {S : Type} [DecidableEq S] (nexts : S → List S) (fuel : Fuel) (init : S) :
    List S :=
  bfsAux nexts [init] fuel []

/-- If every state reachable from `init` satisfies `P`, and `P` has at most `B` elements with
    `B ≤ fuel.val`, then `bfsReachable` exhausts its queue and returns a `Nodup` list containing
    `init` and closed under `nexts`! -/
theorem bfsReachable_spec {S : Type} [DecidableEq S] (nexts : S → List S) (init : S)
    (P : S → Prop) (hPinit : P init) (hPstep : ∀ s, P s → ∀ t ∈ nexts s, P t)
    (B : ℕ) (hcard : ∀ L : List S, L.Nodup → (∀ s ∈ L, P s) → L.length ≤ B)
    (fuel : Fuel) (hfuel : B ≤ fuel.val) :
    let res := bfsReachable nexts fuel init
    res.Nodup ∧ init ∈ res ∧ (∀ s ∈ res, P s) ∧ (∀ s ∈ res, ∀ t ∈ nexts s, t ∈ res) := by
  have haux : ∀ (f : Fuel) (qs vis : List S),
      vis.Nodup → qs.Nodup → (∀ x, x ∈ qs → x ∉ vis) →
      (∀ x ∈ vis, P x) → (∀ x ∈ qs, P x) →
      (∀ x ∈ vis, ∀ y ∈ nexts x, y ∈ vis ∨ y ∈ qs) →
      B ≤ vis.length + f.val →
      let res := bfsAux nexts qs f vis
      res.Nodup ∧ (∀ x ∈ vis, x ∈ res) ∧ (∀ x ∈ qs, x ∈ res) ∧
      (∀ x ∈ res, P x) ∧ (∀ x ∈ res, ∀ y ∈ nexts x, y ∈ res) := by
    intro f
    induction f with
    | zero =>
      intro qs vis hvis hqs hdisj hPvis hPqs hcl hB
      cases qs with
      | nil =>
        refine ⟨hvis, fun _ h => h, by simp, hPvis, fun x hx y hy => ?_⟩
        rcases hcl x hx y hy with h1 | h2
        · exact h1
        · cases h2
      | cons q qs =>
        exfalso
        have hqnot : q ∉ vis := hdisj q (List.mem_cons_self ..)
        have hlen := hcard (q :: vis) (List.nodup_cons.2 ⟨hqnot, hvis⟩) fun x hx => by
          rcases List.mem_cons.1 hx with hxq | hx'
          · exact hxq ▸ hPqs q (List.mem_cons_self ..)
          · exact hPvis x hx'
        simp only [List.length_cons, Fuel.val] at hlen hB
        omega
    | succ f ih =>
      intro qs vis hvis hqs hdisj hPvis hPqs hcl hB
      cases qs with
      | nil =>
        refine ⟨hvis, fun _ h => h, by simp, hPvis, fun x hx y hy => ?_⟩
        rcases hcl x hx y hy with h1 | h2
        · exact h1
        · cases h2
      | cons q qs =>
        have hqnot : q ∉ vis := hdisj q (List.mem_cons_self ..)
        have hqP : P q := hPqs q (List.mem_cons_self ..)
        have hqs_nodup : qs.Nodup := (List.nodup_cons.1 hqs).2
        have hq_not_qs : q ∉ qs := (List.nodup_cons.1 hqs).1
        let news := ((nexts q).filter fun s => decide (s ∉ vis ∧ s ≠ q ∧ s ∉ qs)).dedup
        have hnews_mem : ∀ s, s ∈ news ↔ s ∈ nexts q ∧ s ∉ vis ∧ s ≠ q ∧ s ∉ qs := fun s => by
          simp [news]
        have hnews_nodup : news.Nodup := List.nodup_dedup _
        have hqs_news_nodup : (qs ++ news).Nodup := by
          rw [List.nodup_append]
          refine ⟨hqs_nodup, hnews_nodup, fun a ha b hb hab => ?_⟩
          subst hab
          exact ((hnews_mem a).1 hb).2.2.2 ha
        have hdisj' : ∀ x, x ∈ qs ++ news → x ∉ q :: vis := by
          intro x hx hmem
          rcases List.mem_append.1 hx with h1 | h2
          · rcases List.mem_cons.1 hmem with rfl | h1'
            · exact hq_not_qs h1
            · exact hdisj x (List.mem_cons_of_mem q h1) h1'
          · have h2' := (hnews_mem x).1 h2
            rcases List.mem_cons.1 hmem with rfl | h1'
            · exact h2'.2.2.1 rfl
            · exact h2'.2.1 h1'
        have hPvis' : ∀ x ∈ q :: vis, P x := fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hqP
          · exact hPvis x hx'
        have hPqs' : ∀ x ∈ qs ++ news, P x := fun x hx => by
          rcases List.mem_append.1 hx with h1 | h2
          · exact hPqs x (List.mem_cons_of_mem q h1)
          · exact hPstep q hqP x ((hnews_mem x).1 h2).1
        have hcl' : ∀ x ∈ q :: vis, ∀ y ∈ nexts x, y ∈ q :: vis ∨ y ∈ qs ++ news := by
          intro x hx y hy
          rcases List.mem_cons.1 hx with hxq | hx'
          · rw [hxq] at hy
            by_cases hyvis : y ∈ vis
            · exact Or.inl (List.mem_cons_of_mem q hyvis)
            · by_cases hyq : y = q
              · exact Or.inl (hyq ▸ List.mem_cons_self ..)
              · by_cases hyqs : y ∈ qs
                · exact Or.inr (List.mem_append_left news hyqs)
                · exact Or.inr (List.mem_append_right qs ((hnews_mem y).2 ⟨hy, hyvis, hyq, hyqs⟩))
          · rcases hcl x hx' y hy with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem q h1)
            · rcases List.mem_cons.1 h2 with hyq | h2'
              · exact Or.inl (hyq ▸ List.mem_cons_self ..)
              · exact Or.inr (List.mem_append_left news h2')
        have hB' : B ≤ (q :: vis).length + f.val := by
          simp only [List.length_cons, Fuel.val] at hB ⊢; omega
        have hres := ih (qs ++ news) (q :: vis) (List.nodup_cons.2 ⟨hqnot, hvis⟩)
          hqs_news_nodup hdisj' hPvis' hPqs' hcl' hB'
        change (bfsAux nexts (qs ++ news) f (q :: vis)).Nodup ∧ _
        refine ⟨hres.1, fun x hx => hres.2.1 x (List.mem_cons_of_mem q hx), fun x hx => ?_,
          hres.2.2.2.1, hres.2.2.2.2⟩
        change x ∈ bfsAux nexts (qs ++ news) f (q :: vis)
        rcases List.mem_cons.1 hx with hxq | hx'
        · exact hxq ▸ hres.2.1 q (List.mem_cons_self ..)
        · exact hres.2.2.1 x (List.mem_append_left news hx')
  have h := haux fuel [init] [] List.nodup_nil (List.nodup_singleton init)
    (by simp) (by simp) (by simpa using hPinit) (by simp) (by simpa using hfuel)
  exact ⟨h.1, h.2.2.1 init (List.mem_cons_self ..), h.2.2.2.1, h.2.2.2.2⟩

/-! ### Word Automata: NBW, NPW, DPW, and `npwToNBW` -/

/-- Nondeterministic Büchi word automaton on `Fin size`. -/
structure NBW (α : Type) where
  size : ℕ
  init : List (Fin size)
  trans : Fin size → α → List (Fin size)
  acc : Fin size → Bool

/-- Acceptance of an infinite word `w : ℕ → α` by an `NBW`. -/
def NBW.Accepts {α : Type} (W : NBW α) (w : ℕ → α) : Prop :=
  ∃ ρ : ℕ → Fin W.size,
    ρ 0 ∈ W.init ∧
    (∀ t, ρ (t + 1) ∈ W.trans (ρ t) (w t)) ∧
    (∀ N, ∃ t ≥ N, W.acc (ρ t) = true)

/-- Nondeterministic Parity word automaton (max priority occurring infinitely often is even). -/
structure NPW (α : Type) where
  size : ℕ
  init : List (Fin size)
  trans : Fin size → α → List (Fin size)
  prio : Fin size → ℕ
  maxPrio : ℕ
  prio_le : ∀ q, prio q ≤ maxPrio

/-- Acceptance of an infinite word `w : ℕ → α` by an `NPW`. -/
def NPW.Accepts {α : Type} (W : NPW α) (w : ℕ → α) : Prop :=
  ∃ ρ : ℕ → Fin W.size,
    ρ 0 ∈ W.init ∧
    (∀ t, ρ (t + 1) ∈ W.trans (ρ t) (w t)) ∧
    (∃ p, p % 2 = 0 ∧ (∀ N, ∃ t ≥ N, W.prio (ρ t) = p) ∧ (∃ N, ∀ t ≥ N, W.prio (ρ t) ≤ p))

/-- Deterministic Parity word automaton (max priority occurring infinitely often is even). -/
structure DPW (α : Type) where
  size : ℕ
  init : Fin size
  step : Fin size → α → Fin size
  prio : Fin size → ℕ
  maxPrio : ℕ
  prio_le : ∀ q, prio q ≤ maxPrio

/-- The unique deterministic run of a `DPW` on `w : ℕ → α`. -/
def DPW.run {α : Type} (D : DPW α) (w : ℕ → α) : ℕ → Fin D.size
  | 0 => D.init
  | t + 1 => D.step (D.run w t) (w t)

/-- Acceptance of an infinite word `w : ℕ → α` by a `DPW`. -/
def DPW.Accepts {α : Type} (D : DPW α) (w : ℕ → α) : Prop :=
  ∃ p, p % 2 = 0 ∧ (∀ N, ∃ t ≥ N, D.prio (D.run w t) = p) ∧
    (∃ N, ∀ t ≥ N, D.prio (D.run w t) ≤ p)

/-- Convert an `NPW` to an equivalent `NBW`: nondeterministically stay in phase 0 (guessing when
    higher priorities stop) and then jump to phase `(p/2) + 1` where only states of priority `≤ p`
    are allowed and states of priority `p` are accepting! -/
def npwToNBW {α : Type} (W : NPW α) : NBW α :=
  let numEvens := W.maxPrio / 2 + 1
  let numPhases := numEvens + 1
  let total := W.size * numPhases
  -- Encode `(q : Fin W.size, ph : Fin numPhases)` as `q.val * numPhases + ph.val`
  let enc (q : Fin W.size) (ph : Fin numPhases) : Fin total :=
    ⟨q.val * numPhases + ph.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ph.isLt _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q.isLt)⟩
  { size := total
    init := W.init.map (fun q => enc q ⟨0, Nat.succ_pos _⟩)
    trans := fun s a =>
      have hpos : 0 < numPhases := Nat.succ_pos _
      let q : Fin W.size := ⟨s.val / numPhases, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact s.isLt)⟩
      let ph : ℕ := s.val % numPhases
      if ph = 0 then
        -- Stay in phase 0, OR jump to any phase `k + 1` (`p = 2 * k`) if `W.prio q' ≤ 2 * k`
        (W.trans q a).flatMap fun q' =>
          enc q' ⟨0, hpos⟩ ::
          ((List.finRange numEvens).filter (fun k => decide (W.prio q' ≤ 2 * k.val))).map
            (fun k => enc q' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      else
        let p := 2 * (ph - 1)
        ((W.trans q a).filter (fun q' => decide (W.prio q' ≤ p))).map
          (fun q' => enc q' ⟨ph, Nat.mod_lt _ hpos⟩)
    acc := fun s =>
      have hpos : 0 < numPhases := Nat.succ_pos _
      let q : Fin W.size := ⟨s.val / numPhases, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact s.isLt)⟩
      let ph : ℕ := s.val % numPhases
      if ph = 0 then false else decide (W.prio q == 2 * (ph - 1)) }

theorem npwToNBW_iff {α : Type} (W : NPW α) (w : ℕ → α) :
    (npwToNBW W).Accepts w ↔ W.Accepts w := by
  unfold NBW.Accepts npwToNBW
  dsimp only
  set numEvens := W.maxPrio / 2 + 1
  set numPhases := numEvens + 1
  have hpos : 0 < numPhases := Nat.succ_pos _
  let enc : Fin W.size → Fin numPhases → Fin (W.size * numPhases) := fun q ph =>
    ⟨q.val * numPhases + ph.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ph.isLt _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q.isLt)⟩
  have henc_div : ∀ q ph, (enc q ph).val / numPhases = q.val := fun q ph => by
    simp only [enc]
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ph.isLt, Nat.add_zero]
  have henc_mod : ∀ q ph, (enc q ph).val % numPhases = ph.val := fun q ph => by
    simp only [enc]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ph.isLt]
  constructor
  · rintro ⟨ρ, hinit, hstep, hacc⟩
    let q : ℕ → Fin W.size := fun t =>
      ⟨(ρ t).val / numPhases, Nat.div_lt_of_lt_mul (Nat.mul_comm W.size numPhases ▸ (ρ t).isLt)⟩
    let ph : ℕ → ℕ := fun t => (ρ t).val % numPhases
    obtain ⟨t₀, -, ht₀_acc⟩ := hacc 0
    have ht₀_ne : ph t₀ ≠ 0 := by
      intro h0
      change (if ph t₀ = 0 then false else _) = true at ht₀_acc
      simp only [h0, ↓reduceIte] at ht₀_acc; cases ht₀_acc
    have hstep_info : ∀ t,
        q (t + 1) ∈ W.trans (q t) (w t) ∧
        (ph t ≠ 0 → ph (t + 1) = ph t ∧ W.prio (q (t + 1)) ≤ 2 * (ph t - 1)) := by
      intro t
      have hs := hstep t
      by_cases h0 : ph t = 0
      · have h0' : (ρ t).val % (W.maxPrio / 2 + 1 + 1) = 0 := h0
        simp only [h0', ↓reduceIte, List.mem_flatMap] at hs
        obtain ⟨q', hq'mem, hmem⟩ := hs
        rcases List.mem_cons.1 hmem with heq | hmem2
        · refine ⟨?_, fun hne => absurd h0 hne⟩
          have hqv : (q (t + 1)).val = q'.val := by
            simp only [q, heq]; exact henc_div q' ⟨0, hpos⟩
          exact (Fin.ext hqv) ▸ hq'mem
        · rw [List.mem_map] at hmem2
          obtain ⟨k, _, heq⟩ := hmem2
          refine ⟨?_, fun hne => absurd h0 hne⟩
          have hqv : (q (t + 1)).val = q'.val := by
            simp only [q, ← heq]; exact henc_div q' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
          exact (Fin.ext hqv) ▸ hq'mem
      · have h0' : (ρ t).val % (W.maxPrio / 2 + 1 + 1) ≠ 0 := h0
        simp only [h0', ↓reduceIte, List.mem_map, List.mem_filter] at hs
        obtain ⟨q', ⟨hq'm, hq'p⟩, heq⟩ := hs
        have hqv : q (t + 1) = q' := Fin.ext (by
          simp only [q, ← heq]; exact henc_div q' ⟨ph t, Nat.mod_lt _ hpos⟩)
        have hphv : ph (t + 1) = ph t := by
          simp only [ph, ← heq]; exact henc_mod q' ⟨ph t, Nat.mod_lt _ hpos⟩
        exact ⟨hqv ▸ hq'm, fun _ => ⟨hphv, hqv ▸ of_decide_eq_true hq'p⟩⟩
    have hph_const : ∀ t ≥ t₀, ph t = ph t₀ := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t _ iht => exact ((hstep_info t).2 (iht ▸ ht₀_ne)).1.trans iht
    refine ⟨q, ?_, fun t => (hstep_info t).1, 2 * (ph t₀ - 1), by omega, ?_, ?_⟩
    · rw [List.mem_map] at hinit
      obtain ⟨q₀, hq₀, heq⟩ := hinit
      have hqv : q 0 = q₀ := Fin.ext (by simp only [q, ← heq]; exact henc_div q₀ ⟨0, hpos⟩)
      exact hqv ▸ hq₀
    · intro N
      obtain ⟨t, ht, ht_acc⟩ := hacc (max N t₀)
      have htph : ph t = ph t₀ := hph_const t (le_trans (le_max_right _ _) ht)
      have htne : ph t ≠ 0 := htph ▸ ht₀_ne
      change (if ph t = 0 then false else decide (W.prio (q t) == 2 * (ph t - 1))) = true at ht_acc
      simp only [htne, ↓reduceIte] at ht_acc
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      have heq : W.prio (q t) = 2 * (ph t - 1) := by simpa using ht_acc
      rw [heq, htph]
    · refine ⟨t₀ + 1, fun t ht => ?_⟩
      have hprev := hph_const (t - 1) (by omega)
      have h2 := ((hstep_info (t - 1)).2 (hprev ▸ ht₀_ne)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t), hprev] at h2
      exact h2
  · rintro ⟨q, hinit, hstep, p, hpeven, hpinf, ⟨N, hN⟩⟩
    have hp_le : p ≤ W.maxPrio := by
      obtain ⟨t, -, hpt⟩ := hpinf 0
      rw [← hpt]; exact W.prio_le (q t)
    let k : Fin numEvens := ⟨p / 2, by omega⟩
    have h2k : 2 * k.val = p := by simp only [k]; omega
    let ph_target : Fin numPhases := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    let ρ : ℕ → Fin (W.size * numPhases) := fun t =>
      if t ≤ N then enc (q t) ⟨0, hpos⟩ else enc (q t) ph_target
    refine ⟨ρ, ?_, ?_, ?_⟩
    · simp only [ρ, Nat.zero_le, ↓reduceIte, List.mem_map]
      exact ⟨q 0, hinit, rfl⟩
    · intro t
      by_cases htN : t ≤ N
      · have hdiv : (ρ t).val / (W.maxPrio / 2 + 1 + 1) = (q t).val := by
          simp only [ρ, htN, ↓reduceIte]; exact henc_div (q t) ⟨0, hpos⟩
        have hmod : (ρ t).val % (W.maxPrio / 2 + 1 + 1) = 0 := by
          simp only [ρ, htN, ↓reduceIte]; exact henc_mod (q t) ⟨0, hpos⟩
        simp only [hmod, ↓reduceIte, List.mem_flatMap]
        refine ⟨q (t + 1), by
          rw [show (⟨(ρ t).val / (W.maxPrio / 2 + 1 + 1), _⟩ : Fin W.size) = q t from Fin.ext hdiv]
          exact hstep t, ?_⟩
        by_cases ht1 : t + 1 ≤ N
        · simp only [ρ, ht1, ↓reduceIte]; exact List.mem_cons_self ..
        · simp only [ρ, ht1, ↓reduceIte]
          refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, ?_, rfl⟩)
          rw [List.mem_filter]
          exact ⟨List.mem_finRange k, decide_eq_true (h2k.symm ▸ hN (t + 1) (by omega))⟩
      · have hdiv : (ρ t).val / (W.maxPrio / 2 + 1 + 1) = (q t).val := by
          simp only [ρ, htN, ↓reduceIte]; exact henc_div (q t) ph_target
        have hmod : (ρ t).val % (W.maxPrio / 2 + 1 + 1) = ph_target.val := by
          simp only [ρ, htN, ↓reduceIte]; exact henc_mod (q t) ph_target
        have hne : ph_target.val ≠ 0 := Nat.succ_ne_zero k.val
        have ht1 : ¬ t + 1 ≤ N := by omega
        simp only [hmod, hne, ↓reduceIte, List.mem_map, List.mem_filter]
        refine ⟨q (t + 1), ⟨by
          rw [show (⟨(ρ t).val / (W.maxPrio / 2 + 1 + 1), _⟩ : Fin W.size) = q t from Fin.ext hdiv]
          exact hstep t, ?_⟩, ?_⟩
        · have hsub : ph_target.val - 1 = k.val := by simp [ph_target]
          rw [hsub, h2k]
          exact decide_eq_true (hN (t + 1) (by omega))
        · simp only [ρ, ht1, ↓reduceIte]; rfl
    · intro M
      obtain ⟨t, ht, hpt⟩ := hpinf (max M (N + 1))
      refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
      have htN : ¬ t ≤ N := by have := le_trans (le_max_right M (N + 1)) ht; omega
      have hdiv : (ρ t).val / (W.maxPrio / 2 + 1 + 1) = (q t).val := by
        simp only [ρ, htN, ↓reduceIte]; exact henc_div (q t) ph_target
      have hmod : (ρ t).val % (W.maxPrio / 2 + 1 + 1) = ph_target.val := by
        simp only [ρ, htN, ↓reduceIte]; exact henc_mod (q t) ph_target
      have hne : ph_target.val ≠ 0 := Nat.succ_ne_zero k.val
      simp only [hmod, hne, ↓reduceIte]
      have hsub : ph_target.val - 1 = k.val := by simp [ph_target]
      rw [hsub, h2k, show (⟨(ρ t).val / (W.maxPrio / 2 + 1 + 1), _⟩ : Fin W.size) = q t from Fin.ext hdiv, hpt]
      simp

/-! ### Generic DPW over a finite computable state type `S` → `DPW (Fin m)` via BFS -/

/-- A deterministic parity automaton over an arbitrary computable state type `S`. -/
structure GenDPW (S α : Type) where
  init : S
  step : S → α → S
  prio : S → ℕ
  maxPrio : ℕ
  prio_le : ∀ s, prio s ≤ maxPrio

def GenDPW.run {S α : Type} (D : GenDPW S α) (w : ℕ → α) : ℕ → S
  | 0 => D.init
  | t + 1 => D.step (D.run w t) (w t)

def GenDPW.Accepts {S α : Type} (D : GenDPW S α) (w : ℕ → α) : Prop :=
  ∃ p, p % 2 = 0 ∧ (∀ N, ∃ t ≥ N, D.prio (D.run w t) = p) ∧
    (∃ N, ∀ t ≥ N, D.prio (D.run w t) ≤ p)

/-- Materialize a `GenDPW S (Fin m)` into a `DPW (Fin m)` over `Fin states.length` using BFS! -/
def GenDPW.toDPW {S : Type} [DecidableEq S] {m : ℕ} (D : GenDPW S (Fin m)) (fuel : Fuel) :
    DPW (Fin m) :=
  let nexts (s : S) : List S := (List.finRange m).map (D.step s)
  let raw := bfsReachable nexts fuel D.init
  let states := if raw.isEmpty then [D.init] else raw
  have hpos : 0 < states.length := by
    simp only [states]; split_ifs with h
    · simp
    · exact List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 h))
  let findIdx (s : S) : Fin states.length :=
    let i := states.idxOf s
    if h : i < states.length then ⟨i, h⟩ else ⟨0, hpos⟩
  { size := states.length
    init := findIdx D.init
    step := fun q a => findIdx (D.step (states.get q) a)
    prio := fun q => D.prio (states.get q)
    maxPrio := D.maxPrio
    prio_le := fun q => D.prio_le (states.get q) }

theorem GenDPW.toDPW_iff {S : Type} [DecidableEq S] {m : ℕ} (D : GenDPW S (Fin m)) (fuel : Fuel)
    (P : S → Prop) (hPinit : P D.init) (hPstep : ∀ s, P s → ∀ a : Fin m, P (D.step s a))
    (B : ℕ) (hcard : ∀ L : List S, L.Nodup → (∀ s ∈ L, P s) → L.length ≤ B)
    (hfuel : B ≤ fuel.val) (w : ℕ → Fin m) :
    (D.toDPW fuel).Accepts w ↔ D.Accepts w := by
  let nexts (s : S) : List S := (List.finRange m).map (D.step s)
  have hPnext : ∀ s, P s → ∀ t ∈ nexts s, P t := fun s hs t ht => by
    rw [List.mem_map] at ht
    obtain ⟨a, -, rfl⟩ := ht
    exact hPstep s hs a
  have hbfs := bfsReachable_spec nexts D.init P hPinit hPnext B hcard fuel hfuel
  set raw := bfsReachable nexts fuel D.init
  have hne : raw.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro hemp; rw [hemp] at hbfs; exact List.not_mem_nil hbfs.2.1
  have hne' : (bfsReachable (fun s => (List.finRange m).map (D.step s)) fuel D.init).isEmpty = false := hne
  have hrun : ∀ t,
      D.run w t ∈ raw ∧
      (let states := if raw.isEmpty then [D.init] else raw
       states.get ((D.toDPW fuel).run w t) = D.run w t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hbfs.2.1, ?_⟩
      change (if raw.isEmpty then [D.init] else raw).get ((D.toDPW fuel).init) = D.init
      have hlt' : (bfsReachable (fun s => (List.finRange m).map (D.step s)) fuel D.init).idxOf D.init <
          (bfsReachable (fun s => (List.finRange m).map (D.step s)) fuel D.init).length :=
        List.idxOf_lt_length_iff.2 hbfs.2.1
      simp only [GenDPW.toDPW, raw, nexts, hne', Bool.false_eq_true, ↓reduceIte, hlt', ↓reduceDIte,
        List.get_eq_getElem]
      exact List.getElem_idxOf hlt'
    | succ t ih =>
      have hmem' : D.run w (t + 1) ∈ raw :=
        hbfs.2.2.2 (D.run w t) ih.1 (D.step (D.run w t) (w t))
          (List.mem_map.2 ⟨w t, List.mem_finRange _, rfl⟩)
      refine ⟨hmem', ?_⟩
      change (if raw.isEmpty then [D.init] else raw).get
        ((D.toDPW fuel).step ((D.toDPW fuel).run w t) (w t)) = D.step (D.run w t) (w t)
      have hih : (if raw.isEmpty then [D.init] else raw).get ((D.toDPW fuel).run w t) = D.run w t := ih.2
      simp only [GenDPW.toDPW, raw, nexts, hne', Bool.false_eq_true, ↓reduceIte] at hih ⊢
      rw [hih]
      have hlt' : (bfsReachable (fun s => (List.finRange m).map (D.step s)) fuel D.init).idxOf
            (D.step (D.run w t) (w t)) <
          (bfsReachable (fun s => (List.finRange m).map (D.step s)) fuel D.init).length :=
        List.idxOf_lt_length_iff.2 hmem'
      simp only [hne', Bool.false_eq_true, ↓reduceIte, hlt', ↓reduceDIte, List.get_eq_getElem]
      exact List.getElem_idxOf hlt'
  have hprio_eq : ∀ t, (D.toDPW fuel).prio ((D.toDPW fuel).run w t) = D.prio (D.run w t) := fun t => by
    simp only [GenDPW.toDPW]
    exact congrArg D.prio (hrun t).2
  simp only [DPW.Accepts, GenDPW.Accepts, hprio_eq]

/-! ### Piterman's (2006) Compact Safra-Tree Construction -/

/-- A subset of `Fin n`, represented computably as a `List Bool` of length `n`. -/
abbrev StateSet := List Bool

def sMem (L : StateSet) (q : ℕ) : Bool := L.getD q false
def sEmpty (n : ℕ) : StateSet := List.replicate n false
def sIsEmpty (L : StateSet) : Bool := L.all (! ·)
def sUnion (L₁ L₂ : StateSet) : StateSet := List.zipWith (· || ·) L₁ L₂
def sDiff (L₁ L₂ : StateSet) : StateSet := List.zipWith (fun a b => a && !b) L₁ L₂
def sSub (L₁ L₂ : StateSet) : Bool := (List.zipWith (fun a b => !a || b) L₁ L₂).all id
def sCount (L : StateSet) : ℕ := L.countP id

def sOfList (n : ℕ) (qs : List (Fin n)) : StateSet :=
  (List.finRange n).map fun q => decide (q ∈ qs)

def sPost {α : Type} (W : NBW α) (L : StateSet) (a : α) : StateSet :=
  (List.finRange W.size).map fun q' =>
    (List.finRange W.size).any fun q => sMem L q.val && decide (q' ∈ W.trans q a)

def sAcc {α : Type} (W : NBW α) (L : StateSet) : StateSet :=
  (List.finRange W.size).map fun q => sMem L q.val && W.acc q

@[simp] theorem length_sEmpty (n : ℕ) : (sEmpty n).length = n := List.length_replicate
@[simp] theorem length_sOfList (n : ℕ) (qs : List (Fin n)) : (sOfList n qs).length = n := by
  simp [sOfList]
@[simp] theorem length_sPost {α : Type} (W : NBW α) (L : StateSet) (a : α) :
    (sPost W L a).length = W.size := by simp [sPost]
@[simp] theorem length_sAcc {α : Type} (W : NBW α) (L : StateSet) :
    (sAcc W L).length = W.size := by simp [sAcc]
@[simp] theorem length_sUnion (L₁ L₂ : StateSet) :
    (sUnion L₁ L₂).length = min L₁.length L₂.length := List.length_zipWith
@[simp] theorem length_sDiff (L₁ L₂ : StateSet) :
    (sDiff L₁ L₂).length = min L₁.length L₂.length := List.length_zipWith

theorem sMem_eq_getElem {L : StateSet} {q : ℕ} (hq : q < L.length) :
    sMem L q = L[q] := by
  simp [sMem, List.getD_eq_getElem?_getD, hq]

theorem sMem_sEmpty (n q : ℕ) : sMem (sEmpty n) q = false := by
  by_cases hq : q < n
  · rw [sMem_eq_getElem (by simp [hq])]; simp [sEmpty]
  · simp [sMem, sEmpty, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show (List.replicate n false).length ≤ q by simp; omega)]

theorem sMem_sOfList {n : ℕ} (qs : List (Fin n)) (q : Fin n) :
    sMem (sOfList n qs) q.val = true ↔ q ∈ qs := by
  have hlt : q.val < (sOfList n qs).length := by simp [q.isLt]
  rw [sMem_eq_getElem hlt]
  simp [sOfList]

theorem sMem_sPost {α : Type} (W : NBW α) (L : StateSet) (a : α) (q' : Fin W.size) :
    sMem (sPost W L a) q'.val = true ↔ ∃ q : Fin W.size, sMem L q.val = true ∧ q' ∈ W.trans q a := by
  have hlt : q'.val < (sPost W L a).length := by simp [q'.isLt]
  rw [sMem_eq_getElem hlt]
  simp [sPost]

theorem sMem_sAcc {α : Type} (W : NBW α) (L : StateSet) (q : Fin W.size) :
    sMem (sAcc W L) q.val = true ↔ sMem L q.val = true ∧ W.acc q = true := by
  have hlt : q.val < (sAcc W L).length := by simp [q.isLt]
  rw [sMem_eq_getElem hlt]
  simp [sAcc]

theorem sMem_sUnion {n : ℕ} {L₁ L₂ : StateSet} (h₁ : L₁.length = n) (h₂ : L₂.length = n)
    {q : ℕ} (hq : q < n) :
    sMem (sUnion L₁ L₂) q = (sMem L₁ q || sMem L₂ q) := by
  have hlt : q < (sUnion L₁ L₂).length := by simp [h₁, h₂, hq]
  rw [sMem_eq_getElem hlt, sMem_eq_getElem (h₁ ▸ hq), sMem_eq_getElem (h₂ ▸ hq)]
  simp [sUnion]

theorem sMem_sDiff {n : ℕ} {L₁ L₂ : StateSet} (h₁ : L₁.length = n) (h₂ : L₂.length = n)
    {q : ℕ} (hq : q < n) :
    sMem (sDiff L₁ L₂) q = (sMem L₁ q && !sMem L₂ q) := by
  have hlt : q < (sDiff L₁ L₂).length := by simp [h₁, h₂, hq]
  rw [sMem_eq_getElem hlt, sMem_eq_getElem (h₁ ▸ hq), sMem_eq_getElem (h₂ ▸ hq)]
  simp [sDiff]

theorem sIsEmpty_iff {n : ℕ} {L : StateSet} (hL : L.length = n) :
    sIsEmpty L = true ↔ ∀ q < n, sMem L q = false := by
  simp only [sIsEmpty, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h q hq
    rw [sMem_eq_getElem (hL ▸ hq)]
    exact h L[q] (List.getElem_mem _)
  · intro h b hb
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    rw [← sMem_eq_getElem hq]
    exact h q (hL ▸ hq)

theorem sSub_iff {n : ℕ} {L₁ L₂ : StateSet} (h₁ : L₁.length = n) (h₂ : L₂.length = n) :
    sSub L₁ L₂ = true ↔ ∀ q < n, sMem L₁ q = true → sMem L₂ q = true := by
  simp only [sSub, List.all_eq_true, id_eq]
  constructor
  · intro h q hq hq1
    have hlt : q < (List.zipWith (fun a b => !a || b) L₁ L₂).length := by simp [h₁, h₂, hq]
    have hmem := h _ (List.getElem_mem hlt)
    rw [List.getElem_zipWith] at hmem
    rw [sMem_eq_getElem (h₁ ▸ hq)] at hq1
    rw [sMem_eq_getElem (h₂ ▸ hq)]
    simp [hq1] at hmem
    exact hmem
  · intro h b hb
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    have hqn : q < n := by simp [h₁, h₂] at hq; exact hq
    rw [List.getElem_zipWith]
    cases h1 : L₁[q]'(h₁ ▸ hqn)
    · simp
    · have h2 := h q hqn (by rwa [sMem_eq_getElem (h₁ ▸ hqn)])
      rw [sMem_eq_getElem (h₂ ▸ hqn)] at h2
      simp [h2]

theorem sCount_eq_card {n : ℕ} {L : StateSet} (hL : L.length = n) :
    sCount L = (Finset.univ.filter fun q : Fin n => sMem L q.val = true).card := by
  -- Prove by induction on `n` and `L`
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp [sCount]
    | cons _ _ => simp at hL
  | succ n ih =>
    cases L with
    | nil => simp at hL
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      rw [sCount, List.countP_cons, ← sCount, ih hL]
      have hcard : (Finset.univ.filter fun q : Fin (n + 1) => sMem (b :: bs) q.val = true).card =
          (if b = true then 1 else 0) +
          (Finset.univ.filter fun q : Fin n => sMem bs q.val = true).card := by
        let S := Finset.univ.filter fun q : Fin (n + 1) => sMem (b :: bs) q.val = true
        let S0 := S.filter fun q => q = 0
        let S1 := S.filter fun q => q ≠ 0
        have hpart : S.card = S0.card + S1.card :=
          (Finset.card_filter_add_card_filter_not (s := S) (p := fun q => q = 0)).symm
        have hS0 : S0.card = if b = true then 1 else 0 := by
          cases hb : b
          · have : S0 = ∅ := by
              ext q; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              rintro hq rfl
              simp [sMem, hb] at hq
            simp [this]
          · have : S0 = {0} := by
              ext q; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro rfl; exact ⟨by simp [sMem, hb], rfl⟩
            simp [this]
        have hS1 : S1.card = (Finset.univ.filter fun q : Fin n => sMem bs q.val = true).card := by
          refine Finset.card_bij (fun q hq => q.pred (Finset.mem_filter.1 hq).2) ?_ ?_ ?_
          · intro q hq
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            have hval : q.val = (q.pred hq.2).val + 1 := by
              simp [Fin.val_pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hq.2))]
            have hm := hq.1
            rw [hval] at hm
            simpa [sMem] using hm
          · intro a ha b' hb' heq
            have ha0 := (Finset.mem_filter.1 ha).2
            have hb0 := (Finset.mem_filter.1 hb').2
            exact Fin.ext (by
              have h1 := congrArg Fin.val heq
              simp only [Fin.val_pred] at h1
              have h2 : a.val ≠ 0 := by simpa using Fin.val_ne_of_ne ha0
              have h3 : b'.val ≠ 0 := by simpa using Fin.val_ne_of_ne hb0
              omega)
          · intro q hq
            refine ⟨q.succ, ?_, by simp⟩
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            exact ⟨by simpa [sMem] using hq, Fin.succ_ne_zero q⟩
        rw [hpart, hS0, hS1]
      rw [hcard]
      cases b <;> simp <;> omega

/-- A Safra–Piterman tree node: unique `id`, nonempty `label : StateSet`, and ordered `children`. -/
inductive STree where
  | node (id : ℕ) (label : StateSet) (children : List STree)

def STree.id : STree → ℕ | .node id _ _ => id
def STree.label : STree → StateSet | .node _ L _ => L
def STree.children : STree → List STree | .node _ _ cs => cs

mutual
def STree.beq : STree → STree → Bool
  | .node id1 L1 cs1, .node id2 L2 cs2 => id1 == id2 && L1 == L2 && STree.beqList cs1 cs2

def STree.beqList : List STree → List STree → Bool
  | [], [] => true
  | t1 :: ts1, t2 :: ts2 => STree.beq t1 t2 && STree.beqList ts1 ts2
  | _, _ => false
end

mutual
theorem STree.beq_iff_eq : ∀ t1 t2 : STree, STree.beq t1 t2 = true ↔ t1 = t2
  | .node id1 L1 cs1, .node id2 L2 cs2 => by
    simp [STree.beq, STree.beqList_iff_eq, and_assoc]

theorem STree.beqList_iff_eq : ∀ ts1 ts2 : List STree, STree.beqList ts1 ts2 = true ↔ ts1 = ts2
  | [], [] => by simp [STree.beqList]
  | [], _ :: _ => by simp [STree.beqList]
  | _ :: _, [] => by simp [STree.beqList]
  | t1 :: ts1, t2 :: ts2 => by
    simp only [STree.beqList, Bool.and_eq_true, STree.beq_iff_eq, STree.beqList_iff_eq,
      List.cons.injEq]
end

instance : DecidableEq STree := fun t1 t2 =>
  if h : STree.beq t1 t2 = true then isTrue ((STree.beq_iff_eq t1 t2).1 h)
  else isFalse (fun heq => h ((STree.beq_iff_eq t1 t2).2 heq))

mutual
def STree.ids : STree → List ℕ
  | .node id _ cs => id :: STree.idsList cs

def STree.idsList : List STree → List ℕ
  | [] => []
  | c :: cs => c.ids ++ STree.idsList cs
end

@[simp] theorem STree.idsList_eq : ∀ cs : List STree, STree.idsList cs = cs.flatMap STree.ids
  | [] => rfl
  | c :: cs => by simp [STree.idsList, STree.idsList_eq cs]

mutual
def STree.nodeCount : STree → ℕ
  | .node _ _ cs => 1 + STree.nodeCountList cs

def STree.nodeCountList : List STree → ℕ
  | [] => 0
  | c :: cs => c.nodeCount + STree.nodeCountList cs
end

@[simp] theorem STree.nodeCountList_eq :
    ∀ cs : List STree, STree.nodeCountList cs = (cs.map STree.nodeCount).sum
  | [] => rfl
  | c :: cs => by simp [STree.nodeCountList, STree.nodeCountList_eq cs]

theorem STree.length_ids : ∀ t : STree, t.ids.length = t.nodeCount
  | .node id L cs => by
    simp only [STree.ids, STree.idsList_eq, STree.nodeCount, STree.nodeCountList_eq,
      List.length_cons, List.length_flatMap]
    suffices h : (cs.map (fun c => c.ids.length)).sum = (cs.map STree.nodeCount).sum by omega
    congr 1
    exact List.map_congr_left fun c _ => STree.length_ids c

/-! #### The 5 Piterman transition steps -/

mutual
/-- Steps 1 & 2: apply `sPost` to every label and spawn a rightmost child `L' ∩ F` (temp ID `n`). -/
def STree.macroSpawn {α : Type} (W : NBW α) (a : α) : STree → STree
  | .node id L cs =>
    let L' := sPost W L a
    let cs' := STree.macroSpawnList W a cs
    let F' := sAcc W L'
    let cs'' := if sIsEmpty F' then cs' else cs' ++ [.node W.size F' []]
    .node id L' cs''

def STree.macroSpawnList {α : Type} (W : NBW α) (a : α) : List STree → List STree
  | [] => []
  | c :: cs => c.macroSpawn W a :: STree.macroSpawnList W a cs
end

@[simp] theorem STree.macroSpawnList_eq {α : Type} (W : NBW α) (a : α) :
    ∀ cs : List STree, STree.macroSpawnList W a cs = cs.map (STree.macroSpawn W a)
  | [] => rfl
  | c :: cs => by simp [STree.macroSpawnList, STree.macroSpawnList_eq W a cs]

mutual
/-- Step 3 (Horizontal merge): subtract `mask` from every node's label, and for each child
    accumulate older (left) siblings' labels into `mask` for younger (right) siblings. -/
def STree.horizMergeAux (n : ℕ) (mask : StateSet) : STree → STree
  | .node id L cs =>
    .node id (sDiff L mask) (STree.horizMergeAux.go n mask (sEmpty n) cs)

def STree.horizMergeAux.go (n : ℕ) (mask seen : StateSet) : List STree → List STree
  | [] => []
  | c :: rest =>
    c.horizMergeAux n (sUnion mask seen) :: STree.horizMergeAux.go n mask (sUnion seen c.label) rest
end

def STree.horizMerge (n : ℕ) (t : STree) : STree :=
  t.horizMergeAux n (sEmpty n)

mutual
/-- Step 4 (Prune empty): remove all nodes with empty labels. -/
def STree.pruneEmpty : STree → Option STree
  | .node id L cs =>
    if sIsEmpty L then none
    else some (.node id L (STree.pruneEmptyList cs))

def STree.pruneEmptyList : List STree → List STree
  | [] => []
  | c :: cs =>
    match c.pruneEmpty with
    | none => STree.pruneEmptyList cs
    | some c' => c' :: STree.pruneEmptyList cs
end

@[simp] theorem STree.pruneEmptyList_eq :
    ∀ cs : List STree, STree.pruneEmptyList cs = cs.filterMap STree.pruneEmpty
  | [] => rfl
  | c :: cs => by
    simp only [STree.pruneEmptyList, List.filterMap_cons]
    cases c.pruneEmpty <;> simp [STree.pruneEmptyList_eq cs]

mutual
/-- Step 5 (Vertical merge / Green check): if a node's label equals the union of its children's
    labels, delete all its children and record its old ID as green. -/
def STree.vertMerge (n : ℕ) : STree → STree × List ℕ
  | .node id L cs =>
    let unionKids := cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)
    if sSub L unionKids then
      (.node id L [], if id < n then [id] else [])
    else
      let (cs', gs) := STree.vertMerge.go n cs
      (.node id L cs', gs)

def STree.vertMerge.go (n : ℕ) : List STree → List STree × List ℕ
  | [] => ([], [])
  | c :: rest =>
    let (c', g1) := c.vertMerge n
    let (rest', g2) := STree.vertMerge.go n rest
    (c' :: rest', g1 ++ g2)
end

mutual
/-- Step 6 (Compaction): compress surviving old IDs `< n` in order-preserving fashion to
    `{0, ..., kept.length - 1}`, and assign newly spawned nodes (`id ≥ n`) fresh IDs starting at
    `kept.length`. -/
def STree.compact (n : ℕ) (kept : List ℕ) : ℕ → STree → STree × ℕ
  | fresh, .node id L cs =>
    let (newId, fresh1) :=
      if id < n then ((kept.filter (· < id)).length, fresh)
      else (fresh, fresh + 1)
    let (cs', fresh2) := STree.compact.go n kept fresh1 cs
    (.node newId L cs', fresh2)

def STree.compact.go (n : ℕ) (kept : List ℕ) (fr : ℕ) : List STree → List STree × ℕ
  | [] => ([], fr)
  | c :: rest =>
    let (c', fr1) := c.compact n kept fr
    let (rest', fr2) := STree.compact.go n kept fr1 rest
    (c' :: rest', fr2)
end

/-- Full Piterman transition on `(T : Option STree, a : α)`, returning `(T', minPrio)` with
    `1 ≤ minPrio ≤ 2 * W.size + 1`. -/
def pitermanStep {α : Type} (W : NBW α) : Option STree → α → Option STree × ℕ
  | none, _ => (none, 2 * W.size + 1)
  | some t, a =>
    let oldCount := t.nodeCount
    let t1 := t.macroSpawn W a
    let t2 := t1.horizMerge W.size
    match t2.pruneEmpty with
    | none => (none, 1)
    | some t3 =>
      let (t4, greens) := t3.vertMerge W.size
      let kept := t4.ids.filter (· < W.size)
      let e := greens.foldl min W.size
      let deleted := (List.range oldCount).filter fun i => decide (i ∉ kept)
      let f := deleted.foldl min W.size
      let minPrio := min (2 * e + 2) (2 * f + 1)
      let t5 := (t4.compact W.size kept kept.length).1
      (some t5, minPrio)

/-- The Piterman `GenDPW` over `(Option STree × ℕ)` (storing `(tree, minPrio)`). -/
def pitermanGenDPW {α : Type} (W : NBW α) : GenDPW (Option STree × ℕ) α where
  init :=
    let L0 := sOfList W.size W.init
    (if sIsEmpty L0 then none else some (.node 0 L0 []), 2 * W.size + 1)
  step := fun (T, _) a => pitermanStep W T a
  prio := fun (_, p) => (2 * W.size + 2) - p
  maxPrio := 2 * W.size + 2
  prio_le := fun _ => Nat.sub_le _ _

/-- Lazy fuel bound on the number of valid `(Option STree × ℕ)` states for an `n`-state `NBW`:
    `(n + 1) * (2 ^ (n * n)) * (n + 1) ^ n * n ^ n * (2 * n + 3) + 1`. -/
def pitermanFuel (n : ℕ) : Fuel :=
  let fN1 := Fuel.ofNat (n + 1)
  let fN := Fuel.ofNat (n + 1) -- use `n + 1` instead of `n` so it's always ≥ 1
  let f2 := Fuel.ofNat 2
  let fP := Fuel.ofNat (2 * n + 3)
  Fuel.succ (Fuel.mul (Fuel.mul (Fuel.mul (Fuel.mul fN1 (Fuel.pow f2 (n * n))) (Fuel.pow fN1 n)) (Fuel.pow fN n)) fP)

/-- Computable NBW → DPW determinization (Piterman 2006) over `Fin m`. -/
def nbwToDPW {m : ℕ} (W : NBW (Fin m)) : DPW (Fin m) :=
  (pitermanGenDPW W).toDPW (pitermanFuel W.size)

/-! ### Invariants and Finite Cardinality Bound for Piterman Trees -/

/-- Structural validity of a Safra–Piterman tree (labels of length `n`, nonempty, children subsets
    of parent, siblings pairwise disjoint, strict coverage by children). -/
@[simp] def STree.Valid (n : ℕ) : STree → Prop
  | .node _ L cs =>
    L.length = n ∧
    (∃ q < n, sMem L q = true) ∧
    (∀ c ∈ cs, c.Valid n) ∧
    (∀ c ∈ cs, ∀ q < n, sMem c.label q = true → sMem L q = true) ∧
    (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ q < n, ¬(sMem cs[i].label q = true ∧ sMem cs[j].label q = true)) ∧
    (∃ q < n, sMem L q = true ∧ ∀ c ∈ cs, sMem c.label q = false)

/-- Pre-validity before `pruneEmpty` / `vertMerge`: all labels have length `n`, and children labels
    are subsets of parent labels. -/
@[simp] def STree.PreValid (n : ℕ) : STree → Prop
  | .node _ L cs =>
    L.length = n ∧
    (∀ c ∈ cs, c.PreValid n) ∧
    (∀ c ∈ cs, ∀ q < n, sMem c.label q = true → sMem L q = true)

/-- Disjointness of sibling labels (holds after `horizMerge`). -/
@[simp] def STree.DisjSibs (n : ℕ) : STree → Prop
  | .node _ _ cs =>
    (∀ c ∈ cs, c.DisjSibs n) ∧
    (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ q < n, ¬(sMem cs[i].label q = true ∧ sMem cs[j].label q = true))

/-- Key size bound: any `Valid n` tree has `nodeCount ≤ sCount label ≤ n`! -/
theorem STree.nodeCount_le_sCount (n : ℕ) :
    ∀ t : STree, t.Valid n → t.nodeCount ≤ sCount t.label
  | .node id L cs, hv => by
    obtain ⟨hL, _, hcv, hcsub, hdisj, ⟨q₀, hq₀lt, hq₀L, hq₀cs⟩⟩ := (by simpa using hv :
      L.length = n ∧ (∃ q < n, sMem L q = true) ∧ (∀ c ∈ cs, c.Valid n) ∧
      (∀ c ∈ cs, ∀ q < n, sMem c.label q = true → sMem L q = true) ∧
      (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        ∀ q < n, ¬(sMem cs[i].label q = true ∧ sMem cs[j].label q = true)) ∧
      (∃ q < n, sMem L q = true ∧ ∀ c ∈ cs, sMem c.label q = false))
    simp only [STree.nodeCount, STree.label]
    rw [sCount_eq_card hL]
    let S : Finset (Fin n) := Finset.univ.filter fun q : Fin n => sMem L q.val = true
    let Sc (i : Fin cs.length) : Finset (Fin n) :=
      Finset.univ.filter fun q : Fin n => sMem cs[i.val].label q.val = true
    have hsum_le : (cs.map STree.nodeCount).sum ≤ Finset.univ.sum (fun i : Fin cs.length => (Sc i).card) := by
      have h1 : ∀ (l : List STree), (l.map STree.nodeCount).sum =
          Finset.univ.sum (fun i : Fin l.length => l[i.val].nodeCount) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
            Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
      rw [h1 cs]
      refine Finset.sum_le_sum fun i _ => ?_
      have hci := hcv cs[i.val] (List.getElem_mem i.isLt)
      have hle := STree.nodeCount_le_sCount n cs[i.val] hci
      have hciL : cs[i.val].label.length = n := by
        cases h : cs[i.val] with
        | node _ _ _ => rw [h] at hci; simp only [STree.Valid] at hci; exact hci.1
      rwa [sCount_eq_card hciL] at hle
    have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin cs.length))) Sc := by
      intro i _ j _ hij
      change Disjoint (Sc i) (Sc j)
      rw [Finset.disjoint_left]
      intro q hqi hqj
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
      exact hdisj i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h)) q.val q.isLt ⟨hqi, hqj⟩
    have hbiUnion_card : (Finset.univ.biUnion Sc).card = Finset.univ.sum (fun i : Fin cs.length => (Sc i).card) :=
      Finset.card_biUnion hdisj_fin
    have hsub_erase : Finset.univ.biUnion Sc ⊆ S.erase ⟨q₀, hq₀lt⟩ := by
      intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨i, -, hqi⟩ := hq
      simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hqi
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro heq
        have hq0 := hq₀cs cs[i.val] (List.getElem_mem i.isLt)
        rw [heq] at hqi
        simp [hq0] at hqi
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcsub cs[i.val] (List.getElem_mem i.isLt) q.val q.isLt hqi
    have hq₀S : (⟨q₀, hq₀lt⟩ : Fin n) ∈ S := by
      simp [S, hq₀L]
    have hcard_lt : (Finset.univ.biUnion Sc).card + 1 ≤ S.card := by
      have h1 := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem hq₀S] at h1
      have hpos : 0 < S.card := Finset.card_pos.2 ⟨⟨q₀, hq₀lt⟩, hq₀S⟩
      omega
    change 1 + STree.nodeCountList cs ≤ S.card
    rw [STree.nodeCountList_eq]
    omega
termination_by t _ => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  simp_wf; omega

theorem STree.nodeCount_le (n : ℕ) (t : STree) (h : t.Valid n) : t.nodeCount ≤ n := by
  have h1 := t.nodeCount_le_sCount n h
  have hL : t.label.length = n := by
    cases t with | node _ _ _ => simp only [STree.Valid] at h; exact h.1
  rw [sCount_eq_card hL] at h1
  have h2 : (Finset.univ.filter fun q : Fin n => sMem t.label q.val = true).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun q : Fin n => sMem t.label q.val = true)
  omega

/-- Well-formed IDs: distinct and forming `{0, ..., nodeCount - 1}`. -/
def STree.GoodIds (t : STree) : Prop :=
  t.ids.Nodup ∧ ∀ i ∈ t.ids, i < t.nodeCount

/-- Well-formedness of a `pitermanGenDPW` state. -/
def StateWF (n : ℕ) (s : Option STree × ℕ) : Prop :=
  (∀ t, s.1 = some t → t.Valid n ∧ t.GoodIds) ∧ s.2 ≤ 2 * n + 1

/-! #### Preservation of `Valid` and `GoodIds` through the 5 Piterman steps -/

theorem STree.macroSpawn_label {α : Type} (W : NBW α) (a : α) :
    ∀ t : STree, (t.macroSpawn W a).label = sPost W t.label a
  | .node _ _ _ => by simp [STree.macroSpawn, STree.label]

theorem STree.macroSpawn_preValid {α : Type} (W : NBW α) (a : α) :
    ∀ t : STree, t.PreValid W.size → (t.macroSpawn W a).PreValid W.size
  | .node id L cs, hpv => by
    simp only [STree.PreValid] at hpv
    obtain ⟨hL, hcv, hcsub⟩ := hpv
    simp only [STree.macroSpawn, STree.macroSpawnList_eq, STree.PreValid]
    refine ⟨length_sPost W L a, ?_, ?_⟩
    · intro c hc
      by_cases hemp : sIsEmpty (sAcc W (sPost W L a)) = true
      · simp only [hemp, ↓reduceIte, List.mem_map] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        exact STree.macroSpawn_preValid W a c0 (hcv c0 hc0)
      · have hempf : sIsEmpty (sAcc W (sPost W L a)) = false := Bool.eq_false_iff.2 hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hc
        rcases hc with ⟨c0, hc0, rfl⟩ | rfl
        · exact STree.macroSpawn_preValid W a c0 (hcv c0 hc0)
        · simp only [STree.PreValid]
          exact ⟨length_sAcc W _, by simp, by simp⟩
    · intro c hc q hq hqc
      by_cases hemp : sIsEmpty (sAcc W (sPost W L a)) = true
      · simp only [hemp, ↓reduceIte, List.mem_map] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        rw [STree.macroSpawn_label] at hqc
        obtain ⟨q0, hq0, htr⟩ := (sMem_sPost W c0.label a ⟨q, hq⟩).1 hqc
        exact (sMem_sPost W L a ⟨q, hq⟩).2 ⟨q0, hcsub c0 hc0 q0.val q0.isLt hq0, htr⟩
      · have hempf : sIsEmpty (sAcc W (sPost W L a)) = false := Bool.eq_false_iff.2 hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
          List.mem_singleton] at hc
        rcases hc with ⟨c0, hc0, rfl⟩ | rfl
        · rw [STree.macroSpawn_label] at hqc
          obtain ⟨q0, hq0, htr⟩ := (sMem_sPost W c0.label a ⟨q, hq⟩).1 hqc
          exact (sMem_sPost W L a ⟨q, hq⟩).2 ⟨q0, hcsub c0 hc0 q0.val q0.isLt hq0, htr⟩
        · exact ((sMem_sAcc W (sPost W L a) ⟨q, hq⟩).1 hqc).1

theorem STree.Valid.toPreValid {n : ℕ} : ∀ t : STree, t.Valid n → t.PreValid n
  | .node _ _ cs, hv => by
    simp only [STree.Valid, STree.PreValid] at hv ⊢
    exact ⟨hv.1, fun c hc => (hv.2.2.1 c hc).toPreValid, hv.2.2.2.1⟩

theorem STree.horizMergeAux_label (n : ℕ) (mask : StateSet) :
    ∀ t : STree, (t.horizMergeAux n mask).label = sDiff t.label mask
  | .node _ _ _ => rfl

theorem STree.horizMergeAux_preValid_disj (n : ℕ) :
    ∀ (t : STree) (mask : StateSet), t.PreValid n → mask.length = n →
      (t.horizMergeAux n mask).PreValid n ∧ (t.horizMergeAux n mask).DisjSibs n
  | .node id L cs, mask, hpv, hmask => by
    simp only [STree.PreValid] at hpv
    obtain ⟨hL, hcv, hcsub⟩ := hpv
    have hgo : ∀ (xs : List STree) (seen : StateSet),
        seen.length = n →
        (∀ c ∈ xs, c.PreValid n) →
        (∀ c ∈ xs, ∀ m, m.length = n → (c.horizMergeAux n m).PreValid n ∧ (c.horizMergeAux n m).DisjSibs n) →
        (∀ c ∈ xs, ∀ q < n, sMem c.label q = true → sMem L q = true) →
        let res := STree.horizMergeAux.go n mask seen xs
        (∀ c' ∈ res, c'.PreValid n ∧ c'.DisjSibs n) ∧
        (∀ c' ∈ res, ∀ q < n, sMem c'.label q = true →
          sMem L q = true ∧ sMem mask q = false ∧ sMem seen q = false) ∧
        (∀ i j (hi : i < res.length) (hj : j < res.length), i ≠ j →
          ∀ q < n, ¬(sMem res[i].label q = true ∧ sMem res[j].label q = true)) := by
      intro xs
      induction xs with
      | nil =>
        intro seen _ _ _ _
        simp [STree.horizMergeAux.go]
      | cons c rest ih =>
        intro seen hseen hcv' hrec' hcsub'
        have hc_pv := hcv' c (List.mem_cons_self ..)
        have hcL : c.label.length = n := by
          cases c with | node _ _ _ => simp only [STree.PreValid] at hc_pv; exact hc_pv.1
        have hms_len : (sUnion mask seen).length = n := by simp [hmask, hseen]
        have hsc_len : (sUnion seen c.label).length = n := by simp [hseen, hcL]
        have hhead := hrec' c (List.mem_cons_self ..) (sUnion mask seen) hms_len
        have htail := ih (sUnion seen c.label) hsc_len
          (fun x hx => hcv' x (List.mem_cons_of_mem c hx))
          (fun x hx => hrec' x (List.mem_cons_of_mem c hx))
          (fun x hx => hcsub' x (List.mem_cons_of_mem c hx))
        simp only [STree.horizMergeAux.go]
        refine ⟨?_, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | hrest
          · exact hhead
          · exact htail.1 c' hrest
        · intro c' hc' q hq hqc'
          rcases List.mem_cons.1 hc' with rfl | hrest
          · rw [STree.horizMergeAux_label, sMem_sDiff hcL hms_len hq,
              sMem_sUnion hmask hseen hq] at hqc'
            have h1 := Eq.mp (Bool.and_eq_true _ _) hqc'
            have h2 : (sMem mask q || sMem seen q) = false := by simpa using h1.2
            simp only [Bool.or_eq_false_iff] at h2
            exact ⟨hcsub' c (List.mem_cons_self ..) q hq h1.1, h2.1, h2.2⟩
          · have ht := htail.2.1 c' hrest q hq hqc'
            rw [sMem_sUnion hseen hcL hq] at ht
            simp only [Bool.or_eq_false_iff] at ht
            exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
        · intro i j hi hj hij q hq ⟨hqi, hqj⟩
          cases i with
          | zero =>
            cases j with
            | zero => exact hij rfl
            | succ j =>
              simp only [List.getElem_cons_zero] at hqi
              simp only [List.getElem_cons_succ] at hqj
              rw [STree.horizMergeAux_label, sMem_sDiff hcL hms_len hq] at hqi
              have hqc := (Eq.mp (Bool.and_eq_true _ _) hqi).1
              have ht := htail.2.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) q hq hqj
              rw [sMem_sUnion hseen hcL hq] at ht
              simp [hqc] at ht
          | succ i =>
            cases j with
            | zero =>
              simp only [List.getElem_cons_succ] at hqi
              simp only [List.getElem_cons_zero] at hqj
              rw [STree.horizMergeAux_label, sMem_sDiff hcL hms_len hq] at hqj
              have hqc := (Eq.mp (Bool.and_eq_true _ _) hqj).1
              have ht := htail.2.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) q hq hqi
              rw [sMem_sUnion hseen hcL hq] at ht
              simp [hqc] at ht
            | succ j =>
              exact htail.2.2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                (fun h => hij (congrArg Nat.succ h)) q hq ⟨hqi, hqj⟩
    have hres := hgo cs (sEmpty n) (length_sEmpty n) hcv
      (fun c hc m hm => STree.horizMergeAux_preValid_disj n c m (hcv c hc) hm) hcsub
    simp only [STree.horizMergeAux, STree.PreValid, STree.DisjSibs]
    refine ⟨⟨by simp [hL, hmask], fun c' hc' => (hres.1 c' hc').1, fun c' hc' q hq hqc' => ?_⟩,
      ⟨fun c' hc' => (hres.1 c' hc').2, hres.2.2⟩⟩
    have h1 := hres.2.1 c' hc' q hq hqc'
    rw [sMem_sDiff hL hmask hq]
    simp [h1.1, h1.2.1]

/-- Nonempty labels throughout a tree (holds after `pruneEmpty`). -/
@[simp] def STree.AllNonempty (n : ℕ) : STree → Prop
  | .node _ L cs => (∃ q < n, sMem L q = true) ∧ ∀ c ∈ cs, c.AllNonempty n

theorem STree.pruneEmpty_label :
    ∀ (t t' : STree), t.pruneEmpty = some t' → t'.label = t.label
  | .node _ L _, t', h => by
    by_cases hemp : sIsEmpty L = true <;> simp [STree.pruneEmpty, hemp] at h
    subst h; rfl

theorem STree.pruneEmpty_props (n : ℕ) :
    ∀ (t t' : STree), t.PreValid n → t.DisjSibs n → t.pruneEmpty = some t' →
      t'.PreValid n ∧ t'.DisjSibs n ∧ t'.AllNonempty n
  | .node id L cs, t', hpv, hd, hpr => by
    simp only [STree.PreValid] at hpv
    simp only [STree.DisjSibs] at hd
    obtain ⟨hL, hcv, hcsub⟩ := hpv
    obtain ⟨hcd, hdisj⟩ := hd
    by_cases hemp : sIsEmpty L = true
    · simp [STree.pruneEmpty, hemp] at hpr
    · have hempf : sIsEmpty L = false := Bool.eq_false_iff.2 hemp
      simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpr
      subst hpr
      have hne : ∃ q < n, sMem L q = true := by
        by_contra hall
        push Not at hall
        have : sIsEmpty L = true := (sIsEmpty_iff hL).2 fun q hq => Bool.eq_false_iff.2 (hall q hq)
        exact hemp this
      have hfm_sub : ∀ (xs : List STree) (i : ℕ) (hi : i < (xs.filterMap STree.pruneEmpty).length),
            ∃ (k : ℕ) (hk : k < xs.length), xs[k].pruneEmpty = some (xs.filterMap STree.pruneEmpty)[i] := by
        intro xs
        induction xs with
        | nil => intro i hi; simp at hi
        | cons x rest ih =>
          intro i hi
          cases hx : x.pruneEmpty with
          | none =>
            simp only [List.filterMap_cons_none hx] at hi ⊢
            obtain ⟨k, hk, hkeq⟩ := ih i hi
            exact ⟨k + 1, Nat.succ_lt_succ hk, hkeq⟩
          | some x' =>
            simp only [List.filterMap_cons_some hx] at hi ⊢
            cases i with
            | zero => exact ⟨0, Nat.succ_pos _, hx⟩
            | succ i =>
              obtain ⟨k, hk, hkeq⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
              exact ⟨k + 1, Nat.succ_lt_succ hk, hkeq⟩
      have hfm_inj : ∀ (xs : List STree) (i j : ℕ)
          (hi : i < (xs.filterMap STree.pruneEmpty).length)
          (hj : j < (xs.filterMap STree.pruneEmpty).length), i ≠ j →
          ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ < xs.length) (hk₂ : k₂ < xs.length),
            k₁ ≠ k₂ ∧
            xs[k₁].pruneEmpty = some (xs.filterMap STree.pruneEmpty)[i] ∧
            xs[k₂].pruneEmpty = some (xs.filterMap STree.pruneEmpty)[j] := by
        intro xs
        induction xs with
        | nil => intro i _ hi; simp at hi
        | cons x rest ih =>
          intro i j hi hj hij
          cases hx : x.pruneEmpty with
          | none =>
            simp only [List.filterMap_cons_none hx] at hi hj ⊢
            obtain ⟨k₁, k₂, hk₁, hk₂, hne', h1, h2⟩ := ih i j hi hj hij
            exact ⟨k₁ + 1, k₂ + 1, Nat.succ_lt_succ hk₁, Nat.succ_lt_succ hk₂,
              fun h => hne' (Nat.succ.inj h), h1, h2⟩
          | some x' =>
            simp only [List.filterMap_cons_some hx] at hi hj ⊢
            cases i with
            | zero =>
              cases j with
              | zero => exact absurd rfl hij
              | succ j =>
                obtain ⟨k₂, hk₂, h2⟩ := hfm_sub rest j (Nat.lt_of_succ_lt_succ hj)
                exact ⟨0, k₂ + 1, Nat.succ_pos _, Nat.succ_lt_succ hk₂, Nat.zero_ne_add_one _, hx, h2⟩
            | succ i =>
              cases j with
              | zero =>
                obtain ⟨k₁, hk₁, h1⟩ := hfm_sub rest i (Nat.lt_of_succ_lt_succ hi)
                exact ⟨k₁ + 1, 0, Nat.succ_lt_succ hk₁, Nat.succ_pos _, Nat.add_one_ne_zero _, h1, hx⟩
              | succ j =>
                obtain ⟨k₁, k₂, hk₁, hk₂, hne', h1, h2⟩ := ih i j
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h))
                exact ⟨k₁ + 1, k₂ + 1, Nat.succ_lt_succ hk₁, Nat.succ_lt_succ hk₂,
                  fun h => hne' (Nat.succ.inj h), h1, h2⟩
      have hchild : ∀ c' ∈ cs.filterMap STree.pruneEmpty,
          c'.PreValid n ∧ c'.DisjSibs n ∧ c'.AllNonempty n ∧
          (∀ q < n, sMem c'.label q = true → sMem L q = true) := by
        intro c' hc'
        rw [List.mem_filterMap] at hc'
        obtain ⟨c, hc, hcp⟩ := hc'
        have hp := STree.pruneEmpty_props n c c' (hcv c hc) (hcd c hc) hcp
        have hlab := STree.pruneEmpty_label c c' hcp
        exact ⟨hp.1, hp.2.1, hp.2.2, fun q hq hqc' => hcsub c hc q hq (hlab ▸ hqc')⟩
      simp only [STree.PreValid, STree.DisjSibs, STree.AllNonempty, STree.pruneEmptyList_eq]
      refine ⟨⟨hL, fun c' hc' => (hchild c' hc').1, fun c' hc' => (hchild c' hc').2.2.2⟩,
        ⟨fun c' hc' => (hchild c' hc').2.1, ?_⟩, ⟨hne, fun c' hc' => (hchild c' hc').2.2.1⟩⟩
      intro i j hi hj hij q hq ⟨hqi, hqj⟩
      obtain ⟨k₁, k₂, hk₁, hk₂, hne', h1, h2⟩ := hfm_inj cs i j hi hj hij
      rw [STree.pruneEmpty_label _ _ h1] at hqi
      rw [STree.pruneEmpty_label _ _ h2] at hqj
      exact hdisj k₁ k₂ hk₁ hk₂ hne' q hq ⟨hqi, hqj⟩

theorem foldl_sUnion_length (n : ℕ) (xs : List STree) (acc : StateSet)
    (hacc : acc.length = n) (hxs : ∀ c ∈ xs, c.label.length = n) :
    (xs.foldl (fun a c => sUnion a c.label) acc).length = n := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact ih (sUnion acc c.label) (by simp [hacc, hxs c (List.mem_cons_self ..)])
      (fun x hx => hxs x (List.mem_cons_of_mem c hx))

theorem sMem_foldl_sUnion (n : ℕ) (xs : List STree) (acc : StateSet)
    (hacc : acc.length = n) (hxs : ∀ c ∈ xs, c.label.length = n)
    (q : ℕ) (hq : q < n) :
    sMem (xs.foldl (fun a c => sUnion a c.label) acc) q = true ↔
      sMem acc q = true ∨ ∃ c ∈ xs, sMem c.label q = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons]
    have hcL := hxs c (List.mem_cons_self ..)
    have h1 := ih (sUnion acc c.label) (by simp [hacc, hcL])
      (fun x hx => hxs x (List.mem_cons_of_mem c hx))
    rw [h1, sMem_sUnion hacc hcL hq, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨x, hx, hxq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem c hx, hxq⟩
    · rintro (h | ⟨x, hx, hxq⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact Or.inl (Or.inr hxq)
        · exact Or.inr ⟨x, hx', hxq⟩

theorem STree.vertMerge_label (n : ℕ) : ∀ t : STree, (t.vertMerge n).1.label = t.label
  | .node id L cs => by
    simp only [STree.vertMerge]
    split_ifs <;> rfl

theorem STree.vertMerge_valid (n : ℕ) :
    ∀ t : STree, t.PreValid n → t.DisjSibs n → t.AllNonempty n → (t.vertMerge n).1.Valid n
  | .node id L cs, hpv, hd, hne_all => by
    simp only [STree.PreValid] at hpv; obtain ⟨hL, hcv, hcsub⟩ := hpv
    simp only [STree.DisjSibs] at hd; obtain ⟨hcd, hdisj⟩ := hd
    simp only [STree.AllNonempty] at hne_all; obtain ⟨hne, hcne⟩ := hne_all
    simp only [STree.vertMerge]
    by_cases hsub : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = true
    · simp only [hsub, ↓reduceIte, STree.Valid]
      refine ⟨hL, hne, by simp, by simp, by simp, ?_⟩
      obtain ⟨q, hq, hqL⟩ := hne
      exact ⟨q, hq, hqL, by simp⟩
    · have hsubf : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = false :=
        Bool.eq_false_iff.2 hsub
      simp only [hsubf, Bool.false_eq_true, ↓reduceIte, STree.Valid]
      have hgo_eq : ∀ (xs : List STree),
          (STree.vertMerge.go n xs).1 = xs.map fun c => (c.vertMerge n).1 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons c rest ih =>
          simp only [STree.vertMerge.go, List.map_cons, ← ih]
      rw [hgo_eq]
      have hc_len : ∀ c ∈ cs, c.label.length = n := fun c hc => by
        have hv := hcv c hc; cases c with | node _ _ _ => simp only [STree.PreValid] at hv; exact hv.1
      have hu_len : (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)).length = n :=
        foldl_sUnion_length n cs (sEmpty n) (length_sEmpty n) hc_len
      have hstrict : ∃ q < n, sMem L q = true ∧ ∀ c ∈ cs, sMem c.label q = false := by
        by_contra hall
        push Not at hall
        apply hsub
        rw [sSub_iff hL hu_len]
        intro q hq hqL
        rw [sMem_foldl_sUnion n cs (sEmpty n) (length_sEmpty n) hc_len q hq]
        obtain ⟨c, hc, hqc⟩ := hall q hq hqL
        exact Or.inr ⟨c, hc, Bool.eq_true_of_not_eq_false hqc⟩
      refine ⟨hL, hne, ?_, ?_, ?_, ?_⟩
      · intro c' hc'
        rw [List.mem_map] at hc'
        obtain ⟨c, hc, rfl⟩ := hc'
        exact STree.vertMerge_valid n c (hcv c hc) (hcd c hc) (hcne c hc)
      · intro c' hc' q hq hqc'
        rw [List.mem_map] at hc'
        obtain ⟨c, hc, rfl⟩ := hc'
        rw [STree.vertMerge_label] at hqc'
        exact hcsub c hc q hq hqc'
      · intro i j hi hj hij q hq ⟨hqi, hqj⟩
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map, STree.vertMerge_label] at hqi hqj
        exact hdisj i j hi hj hij q hq ⟨hqi, hqj⟩
      · obtain ⟨q, hq, hqL, hqcs⟩ := hstrict
        refine ⟨q, hq, hqL, fun c' hc' => ?_⟩
        rw [List.mem_map] at hc'
        obtain ⟨c, hc, rfl⟩ := hc'
        rw [STree.vertMerge_label]
        exact hqcs c hc

/-- `compact` preserves labels and tree shape (hence `Valid n`), and produces `GoodIds`! -/
theorem STree.compact_label (n : ℕ) (kept : List ℕ) (fr : ℕ) :
    ∀ t : STree, (t.compact n kept fr).1.label = t.label
  | .node _ _ _ => rfl

theorem STree.compact_valid (n : ℕ) (kept : List ℕ) :
    ∀ (t : STree) (fr : ℕ), t.Valid n → (t.compact n kept fr).1.Valid n
  | .node id L cs, fr, hv => by
    simp only [STree.Valid] at hv
    obtain ⟨hL, hne, hcv, hcsub, hdisj, hstrict⟩ := hv
    have hgo : ∀ (xs : List STree) (f0 : ℕ),
        (∀ c ∈ xs, c.Valid n) →
        (∀ c ∈ xs, ∀ f1, (c.compact n kept f1).1.Valid n) →
        let res := (STree.compact.go n kept f0 xs).1
        res.length = xs.length ∧
        (∀ (i : ℕ) (hi : i < xs.length) (hi' : i < res.length), res[i].label = xs[i].label) ∧
        (∀ c' ∈ res, c'.Valid n) := by
      intro xs
      induction xs with
      | nil => intro f0 _ _; simp [STree.compact.go]
      | cons c rest ih =>
        intro f0 hcv' hrec'
        have hc := hrec' c (List.mem_cons_self ..) f0
        have htail := ih (c.compact n kept f0).2
          (fun x hx => hcv' x (List.mem_cons_of_mem c hx))
          (fun x hx => hrec' x (List.mem_cons_of_mem c hx))
        simp only [STree.compact.go]
        refine ⟨by simp [htail.1], ?_, ?_⟩
        · intro i hi hi'
          cases i with
          | zero => exact STree.compact_label n kept f0 c
          | succ i => exact htail.2.1 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | hrest
          · exact hc
          · exact htail.2.2 c' hrest
    by_cases hid : id < n <;> simp only [STree.compact, hid, ↓reduceIte, STree.Valid]
    · have hres := hgo cs fr hcv (fun c hc f1 => STree.compact_valid n kept c f1 (hcv c hc))
      refine ⟨hL, hne, hres.2.2, ?_, ?_, ?_⟩
      · intro c' hc' q hq hqc'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
        have hi' : i < cs.length := hres.1 ▸ hi
        rw [hres.2.1 i hi' hi] at hqc'
        exact hcsub cs[i] (List.getElem_mem hi') q hq hqc'
      · intro i j hi hj hij q hq ⟨hqi, hqj⟩
        have hi' : i < cs.length := hres.1 ▸ hi
        have hj' : j < cs.length := hres.1 ▸ hj
        rw [hres.2.1 i hi' hi] at hqi
        rw [hres.2.1 j hj' hj] at hqj
        exact hdisj i j hi' hj' hij q hq ⟨hqi, hqj⟩
      · obtain ⟨q, hq, hqL, hqcs⟩ := hstrict
        refine ⟨q, hq, hqL, fun c' hc' => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
        have hi' : i < cs.length := hres.1 ▸ hi
        rw [hres.2.1 i hi' hi]
        exact hqcs cs[i] (List.getElem_mem hi')
    · have hres := hgo cs (fr + 1) hcv (fun c hc f1 => STree.compact_valid n kept c f1 (hcv c hc))
      refine ⟨hL, hne, hres.2.2, ?_, ?_, ?_⟩
      · intro c' hc' q hq hqc'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
        have hi' : i < cs.length := hres.1 ▸ hi
        rw [hres.2.1 i hi' hi] at hqc'
        exact hcsub cs[i] (List.getElem_mem hi') q hq hqc'
      · intro i j hi hj hij q hq ⟨hqi, hqj⟩
        have hi' : i < cs.length := hres.1 ▸ hi
        have hj' : j < cs.length := hres.1 ▸ hj
        rw [hres.2.1 i hi' hi] at hqi
        rw [hres.2.1 j hj' hj] at hqj
        exact hdisj i j hi' hj' hij q hq ⟨hqi, hqj⟩
      · obtain ⟨q, hq, hqL, hqcs⟩ := hstrict
        refine ⟨q, hq, hqL, fun c' hc' => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
        have hi' : i < cs.length := hres.1 ▸ hi
        rw [hres.2.1 i hi' hi]
        exact hqcs cs[i] (List.getElem_mem hi')

/-- Old IDs stay `Nodup` across `macroSpawn`, `horizMerge`, `pruneEmpty`, `vertMerge`. -/
theorem STree.ids_filter_lt_nodup_macroSpawn {α : Type} (W : NBW α) (a : α) :
    ∀ t : STree, (t.ids.filter (· < W.size)) = ((t.macroSpawn W a).ids.filter (· < W.size))
  | .node id L cs => by
    simp only [STree.macroSpawn, STree.ids, List.filter_cons]
    have hrec : (cs.flatMap STree.ids).filter (· < W.size) =
        ((cs.map (STree.macroSpawn W a)).flatMap STree.ids).filter (· < W.size) := by
      rw [List.filter_flatMap, List.filter_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun c _ => STree.ids_filter_lt_nodup_macroSpawn W a c
    have hrec2 : ((cs.map (STree.macroSpawn W a) ++ [STree.node W.size (sAcc W (sPost W L a)) []]).flatMap STree.ids).filter (· < W.size) =
        ((cs.map (STree.macroSpawn W a)).flatMap STree.ids).filter (· < W.size) := by
      rw [List.flatMap_append, List.filter_append]
      simp [STree.ids]
    by_cases hemp : sIsEmpty (sAcc W (sPost W L a)) = true
    · simp only [hemp, ↓reduceIte, List.filter_cons]
      by_cases hid : id < W.size
      · simp [decide_eq_true hid, hrec]
      · simp [decide_eq_false hid, hrec]
    · have hempf : sIsEmpty (sAcc W (sPost W L a)) = false := Bool.eq_false_iff.2 hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hid : id < W.size
      · simp [decide_eq_true hid, hrec, STree.ids]
      · simp [decide_eq_false hid, hrec, STree.ids]

theorem STree.ids_horizMergeAux (n : ℕ) :
    ∀ (t : STree) (mask : StateSet), (t.horizMergeAux n mask).ids = t.ids
  | .node id L cs, mask => by
    have hgo : ∀ (xs : List STree) (seen : StateSet),
        (∀ c ∈ xs, ∀ m, (c.horizMergeAux n m).ids = c.ids) →
        (STree.horizMergeAux.go n mask seen xs).flatMap STree.ids = xs.flatMap STree.ids := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons c rest ih =>
        intro seen hrec
        simp only [STree.horizMergeAux.go, List.flatMap_cons,
          hrec c (List.mem_cons_self ..),
          ih (sUnion seen c.label) (fun x hx => hrec x (List.mem_cons_of_mem c hx))]
    simp only [STree.horizMergeAux, STree.ids, STree.idsList_eq]
    congr 1
    exact hgo cs (sEmpty n) (fun c _ m => STree.ids_horizMergeAux n c m)

theorem STree.ids_sublist_pruneEmpty :
    ∀ (t t' : STree), t.pruneEmpty = some t' → t'.ids.Sublist t.ids
  | .node id L cs, t', hpr => by
    by_cases hemp : sIsEmpty L = true
    · simp [STree.pruneEmpty, hemp] at hpr
    · have hempf : sIsEmpty L = false := Bool.eq_false_iff.2 hemp
      simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpr
      subst hpr
      simp only [STree.ids, STree.idsList_eq, STree.pruneEmptyList_eq]
      refine List.Sublist.cons_cons id ?_
      have hfm : ∀ (xs : List STree),
          (∀ x ∈ xs, ∀ x', x.pruneEmpty = some x' → x'.ids.Sublist x.ids) →
          ((xs.filterMap STree.pruneEmpty).flatMap STree.ids).Sublist (xs.flatMap STree.ids) := by
        intro xs
        induction xs with
        | nil => intro _; exact List.Sublist.refl _
        | cons x rest ih =>
          intro hrec
          cases hx : x.pruneEmpty with
          | none =>
            simp only [List.filterMap_cons_none hx, List.flatMap_cons]
            exact (ih fun y hy => hrec y (List.mem_cons_of_mem x hy)).trans (List.sublist_append_right _ _)
          | some x' =>
            simp only [List.filterMap_cons_some hx, List.flatMap_cons]
            exact (hrec x (List.mem_cons_self ..) x' hx).append
              (ih fun y hy => hrec y (List.mem_cons_of_mem x hy))
      exact hfm cs fun x _ x' hx => STree.ids_sublist_pruneEmpty x x' hx

theorem STree.ids_sublist_vertMerge (n : ℕ) :
    ∀ t : STree, (t.vertMerge n).1.ids.Sublist t.ids
  | .node id L cs => by
    simp only [STree.vertMerge]
    by_cases hsub : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = true
    · simp only [hsub, ↓reduceIte, STree.ids, List.flatMap_nil]
      exact List.Sublist.cons_cons id (List.nil_sublist _)
    · have hsubf : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = false :=
        Bool.eq_false_iff.2 hsub
      simp only [hsubf, Bool.false_eq_true, ↓reduceIte, STree.ids, STree.idsList_eq]
      refine List.Sublist.cons_cons id ?_
      have hgo : ∀ (xs : List STree),
          (∀ x ∈ xs, (x.vertMerge n).1.ids.Sublist x.ids) →
          ((STree.vertMerge.go n xs).1.flatMap STree.ids).Sublist (xs.flatMap STree.ids) := by
        intro xs
        induction xs with
        | nil => intro _; exact List.Sublist.refl _
        | cons x rest ih =>
          intro hrec
          simp only [STree.vertMerge.go, List.flatMap_cons]
          exact (hrec x (List.mem_cons_self ..)).append (ih fun y hy => hrec y (List.mem_cons_of_mem x hy))
      exact hgo cs fun x _ => STree.ids_sublist_vertMerge n x

theorem sublist_length_lt_of_ne {α : Type*} {l₁ l₂ : List α} (hsub : l₁.Sublist l₂) (hne : l₁ ≠ l₂) :
    l₁.length < l₂.length := by
  have hle := hsub.length_le
  by_contra hge
  exact hne (hsub.eq_of_length (by omega))

/-- `compact` produces `GoodIds` whenever `kept = t.ids.filter (· < n)` is `Nodup`! -/
theorem STree.compact_goodIds (n : ℕ) (kept : List ℕ) (hkept_nd : kept.Nodup) :
    ∀ (t : STree) (fr : ℕ),
      (t.ids.filter (· < n)).Nodup →
      (∀ i ∈ t.ids, i < n → i ∈ kept) →
      kept.length ≤ fr →
      let (t', fr') := t.compact n kept fr
      t'.ids.Nodup ∧
      fr' = fr + (t.ids.filter (fun i => decide (¬ i < n))).length ∧
      (∀ j ∈ t'.ids, (j < kept.length ∧ ∃ i ∈ t.ids, i < n ∧ j = (kept.filter (· < i)).length) ∨
        (fr ≤ j ∧ j < fr'))
  | .node id L cs, fr, hnd, hsub, hfr => by
    have hrank_lt : ∀ i ∈ kept, (kept.filter (· < i)).length < kept.length := fun i hi => by
      refine sublist_length_lt_of_ne List.filter_sublist fun heq => ?_
      have hmem : i ∈ kept.filter (· < i) := by rw [heq]; exact hi
      rw [List.mem_filter] at hmem
      exact Nat.lt_irrefl i (of_decide_eq_true hmem.2)
    have hfilter_sub : ∀ (l : List ℕ) (a b : ℕ), a < b → (l.filter (· < a)).Sublist (l.filter (· < b)) := by
      intro l a b hab
      induction l with
      | nil => exact List.Sublist.refl _
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hx1 : x < a
        · have hx2 : x < b := lt_trans hx1 hab
          simp only [decide_eq_true hx1, decide_eq_true hx2, ↓reduceIte]
          exact List.Sublist.cons_cons x ih
        · have hx1f : decide (x < a) = false := decide_eq_false hx1
          simp only [hx1f, Bool.false_eq_true, ↓reduceIte]
          by_cases hx2 : x < b
          · simp only [decide_eq_true hx2, ↓reduceIte]
            exact List.Sublist.cons x ih
          · have hx2f : decide (x < b) = false := decide_eq_false hx2
            simp only [hx2f, Bool.false_eq_true, ↓reduceIte]
            exact ih
    have hrank_inj : ∀ i₁ ∈ kept, ∀ i₂ ∈ kept,
        (kept.filter (· < i₁)).length = (kept.filter (· < i₂)).length → i₁ = i₂ := by
      intro i₁ h₁ i₂ h₂ heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hlen_lt : (kept.filter (· < i₁)).length < (kept.filter (· < i₂)).length := by
          refine sublist_length_lt_of_ne (hfilter_sub kept i₁ i₂ hlt) fun heq' => ?_
          have hmem : i₁ ∈ kept.filter (· < i₁) := heq' ▸ List.mem_filter.2 ⟨h₁, decide_eq_true hlt⟩
          exact Nat.lt_irrefl i₁ (of_decide_eq_true (List.mem_filter.1 hmem).2)
        omega
      · rfl
      · exfalso
        have hlen_lt : (kept.filter (· < i₂)).length < (kept.filter (· < i₁)).length := by
          refine sublist_length_lt_of_ne (hfilter_sub kept i₂ i₁ hgt) fun heq' => ?_
          have hmem : i₂ ∈ kept.filter (· < i₂) := heq' ▸ List.mem_filter.2 ⟨h₂, decide_eq_true hgt⟩
          exact Nat.lt_irrefl i₂ (of_decide_eq_true (List.mem_filter.1 hmem).2)
        omega
    have hgo : ∀ (xs : List STree) (f0 : ℕ),
        (∀ c ∈ xs, ∀ f1, (c.ids.filter (· < n)).Nodup → (∀ i ∈ c.ids, i < n → i ∈ kept) →
          kept.length ≤ f1 →
          let (c', f2) := c.compact n kept f1
          c'.ids.Nodup ∧ f2 = f1 + (c.ids.filter (fun i => decide (¬ i < n))).length ∧
          (∀ j ∈ c'.ids, (j < kept.length ∧ ∃ i ∈ c.ids, i < n ∧ j = (kept.filter (· < i)).length) ∨
            (f1 ≤ j ∧ j < f2))) →
        ((xs.flatMap STree.ids).filter (· < n)).Nodup →
        (∀ i ∈ xs.flatMap STree.ids, i < n → i ∈ kept) →
        kept.length ≤ f0 →
        let (xs', f1) := STree.compact.go n kept f0 xs
        (xs'.flatMap STree.ids).Nodup ∧
        f1 = f0 + ((xs.flatMap STree.ids).filter (fun i => decide (¬ i < n))).length ∧
        (∀ j ∈ xs'.flatMap STree.ids,
          (j < kept.length ∧ ∃ i ∈ xs.flatMap STree.ids, i < n ∧ j = (kept.filter (· < i)).length) ∨
          (f0 ≤ j ∧ j < f1)) := by
      intro xs
      induction xs with
      | nil =>
        intro f0 _ _ _ _
        simp [STree.compact.go]
      | cons c rest ih =>
        intro f0 hrec hnd' hsub' hf0
        simp only [List.flatMap_cons, List.filter_append, List.nodup_append] at hnd'
        have hc := hrec c (List.mem_cons_self ..) f0 hnd'.1
          (fun i hi => hsub' i (List.mem_append_left _ hi)) hf0
        have hf1_ge : kept.length ≤ (c.compact n kept f0).2 := by omega
        have htail := ih (c.compact n kept f0).2
          (fun x hx => hrec x (List.mem_cons_of_mem c hx)) hnd'.2.1
          (fun i hi => hsub' i (List.mem_append_right _ hi)) hf1_ge
        simp only [STree.compact.go, List.flatMap_cons, List.nodup_append, List.filter_append,
          List.length_append]
        refine ⟨⟨hc.1, htail.1, ?_⟩, by omega, ?_⟩
        · intro a ha b hb hab
          subst hab
          rcases hc.2.2 a ha with ⟨ha_lt, i1, hi1, hi1n, rfl⟩ | ⟨_, ha_lt⟩
          · rcases htail.2.2 _ hb with ⟨_, i2, hi2, hi2n, heq⟩ | ⟨hb_ge, _⟩
            · have hi1k := hsub' i1 (List.mem_append_left _ hi1) hi1n
              have hi2k := hsub' i2 (List.mem_append_right _ hi2) hi2n
              have := hrank_inj i1 hi1k i2 hi2k heq
              subst this
              exact hnd'.2.2 i1 (List.mem_filter.2 ⟨hi1, decide_eq_true hi1n⟩)
                i1 (List.mem_filter.2 ⟨hi2, decide_eq_true hi2n⟩) rfl
            · omega
          · rcases htail.2.2 a hb with ⟨hb_lt, _⟩ | ⟨hb_ge, _⟩ <;> omega
        · intro j hj
          rcases List.mem_append.1 hj with hj1 | hj2
          · rcases hc.2.2 j hj1 with ⟨hlt, i, hi, hin, rfl⟩ | ⟨hge, hlt⟩
            · exact Or.inl ⟨hlt, i, List.mem_append_left _ hi, hin, rfl⟩
            · exact Or.inr ⟨hge, by omega⟩
          · rcases htail.2.2 j hj2 with ⟨hlt, i, hi, hin, rfl⟩ | ⟨hge, hlt⟩
            · exact Or.inl ⟨hlt, i, List.mem_append_right _ hi, hin, rfl⟩
            · exact Or.inr ⟨by omega, hlt⟩
    simp only [STree.ids, STree.idsList_eq] at hsub hnd
    by_cases hid : id < n
    · simp only [List.filter_cons, decide_eq_true hid, ↓reduceIte, List.nodup_cons] at hnd
      have hres := hgo cs fr (fun c _ f1 => STree.compact_goodIds n kept hkept_nd c f1) hnd.2
        (fun i hi => hsub i (List.mem_cons_of_mem id hi)) hfr
      have hidk : id ∈ kept := hsub id (List.mem_cons_self ..) hid
      have hid_lt : (kept.filter (· < id)).length < kept.length := hrank_lt id hidk
      simp only [STree.compact, hid, ↓reduceIte, STree.ids, STree.idsList_eq]
      refine ⟨List.nodup_cons.2 ⟨?_, hres.1⟩, ?_, ?_⟩
      · intro hmem
        rcases hres.2.2 _ hmem with ⟨_, i, hi, hin, heq⟩ | ⟨hge, _⟩
        · have hik := hsub i (List.mem_cons_of_mem id hi) hin
          have := hrank_inj id hidk i hik heq
          subst this
          exact hnd.1 (List.mem_filter.2 ⟨hi, decide_eq_true hid⟩)
        · omega
      · have hnot : decide (¬ id < n) = false := decide_eq_false (not_not.2 hid)
        simp only [List.filter_cons, hnot, Bool.false_eq_true, ↓reduceIte]
        exact hres.2.1
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj'
        · exact Or.inl ⟨hid_lt, id, List.mem_cons_self .., hid, rfl⟩
        · rcases hres.2.2 j hj' with ⟨hlt, i, hi, hin, rfl⟩ | ⟨hge, hlt⟩
          · exact Or.inl ⟨hlt, i, List.mem_cons_of_mem id hi, hin, rfl⟩
          · exact Or.inr ⟨hge, hlt⟩
    · simp only [List.filter_cons, decide_eq_false hid, Bool.false_eq_true, ↓reduceIte] at hnd
      have hres := hgo cs (fr + 1) (fun c _ f1 => STree.compact_goodIds n kept hkept_nd c f1) hnd
        (fun i hi => hsub i (List.mem_cons_of_mem id hi)) (by omega)
      simp only [STree.compact, hid, ↓reduceIte, STree.ids, STree.idsList_eq]
      refine ⟨List.nodup_cons.2 ⟨?_, hres.1⟩, ?_, ?_⟩
      · intro hmem
        rcases hres.2.2 fr hmem with ⟨hlt, _⟩ | ⟨hge, _⟩ <;> omega
      · simp only [List.filter_cons, hid, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        omega
      · intro j hj
        rcases List.mem_cons.1 hj with rfl | hj'
        · exact Or.inr ⟨le_rfl, by omega⟩
        · rcases hres.2.2 j hj' with ⟨hlt, i, hi, hin, rfl⟩ | ⟨hge, hlt⟩
          · exact Or.inl ⟨hlt, i, List.mem_cons_of_mem id hi, hin, rfl⟩
          · exact Or.inr ⟨by omega, hlt⟩

theorem piterman_stateWF_init {α : Type} (W : NBW α) :
    StateWF W.size (pitermanGenDPW W).init := by
  refine ⟨fun t ht => ?_, le_rfl⟩
  simp only [pitermanGenDPW] at ht
  by_cases hemp : sIsEmpty (sOfList W.size W.init) = true
  · simp [hemp] at ht
  · have hempf : sIsEmpty (sOfList W.size W.init) = false := Bool.eq_false_iff.2 hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ht
    subst ht
    have hne : ∃ q < W.size, sMem (sOfList W.size W.init) q = true := by
      by_contra hall; push Not at hall
      exact hemp ((sIsEmpty_iff (length_sOfList W.size W.init)).2 fun q hq =>
        Bool.eq_false_iff.2 (hall q hq))
    simp only [STree.Valid]
    refine ⟨⟨length_sOfList W.size W.init, hne, by simp, by simp, by simp, ?_⟩, ?_⟩
    · obtain ⟨q, hq, hqm⟩ := hne; exact ⟨q, hq, hqm, by simp⟩
    · simp [STree.GoodIds, STree.ids, STree.nodeCount]

theorem STree.compact_nodeCount (n : ℕ) (kept : List ℕ) :
    ∀ (u : STree) (f0 : ℕ), (u.compact n kept f0).1.nodeCount = u.nodeCount
  | .node _ _ cs, f0 => by
    simp only [STree.compact, STree.nodeCount, STree.nodeCountList_eq]
    congr 1
    have hgo_nc : ∀ (xs : List STree) (f1 : ℕ),
        (∀ c ∈ xs, ∀ fr, (c.compact n kept fr).1.nodeCount = c.nodeCount) →
        ((STree.compact.go n kept f1 xs).1.map STree.nodeCount).sum =
        (xs.map STree.nodeCount).sum := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons c rest ih =>
        intro f1 hrec
        simp only [STree.compact.go, List.map_cons, List.sum_cons,
          hrec c (List.mem_cons_self ..) f1,
          ih _ (fun x hx => hrec x (List.mem_cons_of_mem c hx))]
    exact hgo_nc cs _ fun c _ fr => STree.compact_nodeCount n kept c fr

theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem piterman_stateWF_step {α : Type} (W : NBW α) (s : Option STree × ℕ) (a : α)
    (hs : StateWF W.size s) : StateWF W.size ((pitermanGenDPW W).step s a) := by
  rcases s with ⟨ot, p⟩
  cases ot with
  | none =>
    simp only [StateWF, pitermanGenDPW, pitermanStep]
    exact ⟨fun _ h => by simp at h, le_rfl⟩
  | some t =>
    obtain ⟨hval, hgood⟩ := hs.1 t rfl
    simp only [StateWF, pitermanGenDPW, pitermanStep]
    set t1 := t.macroSpawn W a
    set t2 := t1.horizMerge W.size
    cases hpr : t2.pruneEmpty with
    | none =>
      exact ⟨fun _ h => by simp at h, by simp⟩
    | some t3 =>
      have ht1_pv : t1.PreValid W.size := STree.macroSpawn_preValid W a t hval.toPreValid
      have ht2_pd := STree.horizMergeAux_preValid_disj W.size t1 (sEmpty W.size) ht1_pv (length_sEmpty W.size)
      have ht3_p := STree.pruneEmpty_props W.size t2 t3 ht2_pd.1 ht2_pd.2 hpr
      set vg := t3.vertMerge W.size
      set t4 := vg.1
      have ht4_val : t4.Valid W.size := STree.vertMerge_valid W.size t3 ht3_p.1 ht3_p.2.1 ht3_p.2.2
      set kept := t4.ids.filter (· < W.size)
      have ht_lt : t.ids.filter (· < W.size) = t.ids :=
        List.filter_eq_self.2 fun i hi => decide_eq_true (lt_of_lt_of_le (hgood.2 i hi) (t.nodeCount_le W.size hval))
      have ht1_nd : (t1.ids.filter (· < W.size)).Nodup := by
        rw [← STree.ids_filter_lt_nodup_macroSpawn W a t, ht_lt]; exact hgood.1
      have ht2_nd : (t2.ids.filter (· < W.size)).Nodup := by
        simpa [t2, STree.horizMerge, STree.ids_horizMergeAux] using ht1_nd
      have ht3_sub : t3.ids.Sublist t2.ids := STree.ids_sublist_pruneEmpty t2 t3 hpr
      have ht4_sub : t4.ids.Sublist t3.ids := STree.ids_sublist_vertMerge W.size t3
      have hkept_nd : kept.Nodup :=
        ht2_nd.sublist ((ht4_sub.trans ht3_sub).filter (· < W.size))
      have hcomp_val : (t4.compact W.size kept kept.length).1.Valid W.size :=
        STree.compact_valid W.size kept t4 kept.length ht4_val
      have hcomp_gid := STree.compact_goodIds W.size kept hkept_nd t4 kept.length hkept_nd
        (fun i hi hin => List.mem_filter.2 ⟨hi, decide_eq_true hin⟩) le_rfl
      have hlen_sum : kept.length + (t4.ids.filter (fun i => decide (¬ i < W.size))).length = t4.ids.length := by
        have h1 := length_filter_add_not t4.ids (fun i => decide (i < W.size))
        have h2 : (fun i => !decide (i < W.size)) = (fun i => decide (¬ i < W.size)) := by
          funext i; by_cases h : i < W.size <;> simp [h]
        rwa [h2] at h1
      have hlen_t5 : (t4.compact W.size kept kept.length).1.nodeCount = t4.nodeCount :=
        STree.compact_nodeCount W.size kept t4 kept.length
      refine ⟨fun t5 ht5 => ?_, ?_⟩
      · injection ht5 with h5; subst h5
        refine ⟨hcomp_val, hcomp_gid.1, fun j hj => ?_⟩
        rw [hlen_t5, ← t4.length_ids, ← hlen_sum]
        rcases hcomp_gid.2.2 j hj with ⟨hlt, _⟩ | ⟨_, hlt⟩
        · omega
        · rw [hcomp_gid.2.1] at hlt; exact hlt
      · have hf_le : (((List.range t.nodeCount).filter fun i => decide (i ∉ kept)).foldl min W.size) ≤ W.size := by
          have hfold : ∀ (xs : List ℕ) (init : ℕ), xs.foldl min init ≤ init := by
            intro xs
            induction xs with
            | nil => intro _; exact le_rfl
            | cons x rest ih =>
              intro init; simp only [List.foldl_cons]
              exact le_trans (ih _) (Nat.min_le_left init x)
          exact hfold _ W.size
        have hmin := Nat.min_le_right (2 * (vg.2.foldl min W.size) + 2)
          (2 * (((List.range t.nodeCount).filter fun i => decide (i ∉ kept)).foldl min W.size) + 1)
        exact le_trans hmin (by omega)

/-! #### Finite Cardinality Bound for `StateWF n` -/

/-- Flat encoding of a `StateWF n` state into a finite type of cardinality `≤ (pitermanFuel n).val`. -/
abbrev FlatState (n : ℕ) :=
  Option (Fin n) × (Fin n → Fin n → Bool) × (Fin n → Option (Fin n)) ×
    (Fin n → Fin (n + 1)) × Fin (2 * n + 3)

def STree.findSub (id : ℕ) : STree → Option STree
  | t@(.node i _ cs) =>
    let rec go : List STree → Option STree
      | [] => none
      | c :: rest => (c.findSub id).or (go rest)
    if i = id then some t else go cs

def STree.findParent (id : ℕ) : STree → Option ℕ
  | .node i _ cs =>
    let rec go : List STree → Option ℕ
      | [] => none
      | c :: rest => (c.findParent id).or (go rest)
    if cs.any (fun c => c.id == id) then some i else go cs

def STree.findSibRank (id : ℕ) : STree → ℕ
  | .node _ _ cs =>
    let rec go : List STree → Option ℕ
      | [] => none
      | c :: rest => (if id ∈ c.ids then some (c.findSibRank id) else none).or (go rest)
    match cs.findIdx? (fun c => c.id == id) with
    | some k => k
    | none => (go cs).getD 0

theorem STree.findSub_go_eq (id : ℕ) (cs : List STree) :
    STree.findSub.go id cs = cs.findSome? (STree.findSub id) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [STree.findSub.go, List.findSome?_cons, ih]
    cases c.findSub id <;> rfl

theorem STree.findParent_go_eq (id : ℕ) (cs : List STree) :
    STree.findParent.go id cs = cs.findSome? (STree.findParent id) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [STree.findParent.go, List.findSome?_cons, ih]
    cases c.findParent id <;> rfl

theorem STree.findSibRank_go_eq (id : ℕ) (cs : List STree) :
    STree.findSibRank.go id cs = cs.findSome? (fun c => if id ∈ c.ids then some (c.findSibRank id) else none) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [STree.findSibRank.go, List.findSome?_cons, ih]
    split_ifs <;> rfl

theorem STree.findSub_eq (id : ℕ) (i : ℕ) (L : StateSet) (cs : List STree) :
    (STree.node i L cs).findSub id = if i = id then some (.node i L cs) else cs.findSome? (STree.findSub id) := by
  simp [STree.findSub, STree.findSub_go_eq]

theorem STree.findParent_eq (id : ℕ) (i : ℕ) (L : StateSet) (cs : List STree) :
    (STree.node i L cs).findParent id = if cs.any (fun c => c.id == id) then some i else cs.findSome? (STree.findParent id) := by
  simp [STree.findParent, STree.findParent_go_eq]

theorem STree.findSibRank_eq (id : ℕ) (i : ℕ) (L : StateSet) (cs : List STree) :
    (STree.node i L cs).findSibRank id =
      match cs.findIdx? (fun c => c.id == id) with
      | some k => k
      | none => (cs.findSome? fun c => if id ∈ c.ids then some (c.findSibRank id) else none).getD 0 := by
  simp [STree.findSibRank, STree.findSibRank_go_eq]

theorem list_le_sum_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · have := ih hx'; omega

theorem STree.findSub_some_iff (id : ℕ) :
    ∀ (t : STree), (∃ u, t.findSub id = some u) ↔ id ∈ t.ids
  | .node i L cs => by
    simp only [STree.findSub_eq, STree.ids, STree.idsList_eq, List.mem_cons]
    by_cases hi : i = id
    · subst hi; simp
    · simp only [hi, ↓reduceIte]
      constructor
      · rintro ⟨u, hu⟩
        rw [List.findSome?_eq_some_iff] at hu
        obtain ⟨l₁, c, l₂, heq, hcu, _⟩ := hu
        have hcmem : c ∈ cs := heq ▸ List.mem_append_right _ (List.mem_cons_self ..)
        exact Or.inr (List.mem_flatMap.2 ⟨c, hcmem, (STree.findSub_some_iff id c).1 ⟨u, hcu⟩⟩)
      · rintro (rfl | hmem)
        · exact absurd rfl hi
        · rw [List.mem_flatMap] at hmem
          obtain ⟨c, hcmem, hidc⟩ := hmem
          obtain ⟨u, hu⟩ := (STree.findSub_some_iff id c).2 hidc
          have hne : cs.findSome? (STree.findSub id) ≠ none := by
            intro hnone
            have := (List.findSome?_eq_none_iff.1 hnone) c hcmem
            rw [hu] at this; cases this
          exact Option.ne_none_iff_exists'.1 hne

theorem STree.id_mem_ids : ∀ t : STree, t.id ∈ t.ids
  | .node _ _ _ => by simp [STree.id, STree.ids]

theorem STree.findParent_mem_ids (k : ℕ) :
    ∀ (z : STree) (w : ℕ), z.findParent k = some w → k ∈ z.ids
  | .node zi zL zcs, w, hzw => by
    simp only [STree.findParent_eq, STree.ids, STree.idsList_eq, List.mem_cons] at hzw ⊢
    by_cases hany : zcs.any (fun c => c.id == k) = true
    · rw [List.any_eq_true] at hany
      obtain ⟨c, hc, hcid⟩ := hany
      exact Or.inr (List.mem_flatMap.2 ⟨c, hc, (_root_.beq_iff_eq.1 hcid) ▸ c.id_mem_ids⟩)
    · have hanyf : zcs.any (fun c => c.id == k) = false := Bool.eq_false_iff.2 hany
      simp only [hanyf, Bool.false_eq_true, ↓reduceIte] at hzw
      rw [List.findSome?_eq_some_iff] at hzw
      obtain ⟨_, c, _, heq, hcw, _⟩ := hzw
      have hcmem : c ∈ zcs := heq ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node zi zL zcs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      exact Or.inr (List.mem_flatMap.2 ⟨c, hcmem, STree.findParent_mem_ids k c w hcw⟩)
termination_by z _ _ => sizeOf z

theorem STree.findParent_parent_mem_ids (k : ℕ) :
    ∀ (z : STree) (p : ℕ), z.findParent k = some p → p ∈ z.ids
  | .node zi zL zcs, p, hzp => by
    simp only [STree.findParent_eq, STree.ids, STree.idsList_eq, List.mem_cons] at hzp ⊢
    by_cases ha : zcs.any (fun c => c.id == k) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at hzp; exact Or.inl hzp.symm
    · have haf : zcs.any (fun c => c.id == k) = false := Bool.eq_false_iff.2 ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at hzp
      rw [List.findSome?_eq_some_iff] at hzp
      obtain ⟨_, c, _, heq, hcp, _⟩ := hzp
      have hcmem : c ∈ zcs := heq ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node zi zL zcs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      exact Or.inr (List.mem_flatMap.2 ⟨c, hcmem, STree.findParent_parent_mem_ids k c p hcp⟩)
termination_by z _ _ => sizeOf z

theorem STree.findSub_valid (n id : ℕ) :
    ∀ (t : STree), t.Valid n → ∀ (u : STree), t.findSub id = some u → u.Valid n
  | .node i L cs, hv, u, hu => by
    simp only [STree.Valid] at hv
    simp only [STree.findSub_eq] at hu
    by_cases hi : i = id
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hu; simpa [STree.Valid] using hv
    · simp only [hi, ↓reduceIte] at hu
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨_, c, _, hce, hcu, _⟩ := hu
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      exact STree.findSub_valid n id c (hv.2.2.1 c hcmem) u hcu
termination_by t _ _ _ => sizeOf t

theorem STree.findSibRank_le_nodeCount (id : ℕ) :
    ∀ (z : STree), z.findSibRank id ≤ z.nodeCount
  | .node zi zL zcs => by
    simp only [STree.findSibRank_eq, STree.nodeCount, STree.nodeCountList_eq]
    cases hfi : zcs.findIdx? (fun c => c.id == id) with
    | some k =>
      simp only
      have hklt : k < zcs.length := (List.findIdx?_eq_some_iff_getElem.1 hfi).1
      have hlen_le : zcs.length ≤ (zcs.map STree.nodeCount).sum := by
        clear hfi hklt
        induction zcs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hxpos : 1 ≤ x.nodeCount := by cases x; simp [STree.nodeCount]
          omega
      omega
    | none =>
      simp only
      cases hfs : zcs.findSome? (fun c => if id ∈ c.ids then some (c.findSibRank id) else none) with
      | none => simp
      | some k =>
        simp only [Option.getD_some]
        rw [List.findSome?_eq_some_iff] at hfs
        obtain ⟨_, c, _, hce, hck, _⟩ := hfs
        by_cases hmem : id ∈ c.ids
        · simp only [hmem, ↓reduceIte, Option.some.injEq] at hck
          subst hck
          have hcmem : c ∈ zcs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
          have hle1 := STree.findSibRank_le_nodeCount id c
          have hle2 : c.nodeCount ≤ (zcs.map STree.nodeCount).sum :=
            list_le_sum_of_mem (List.mem_map.2 ⟨c, hcmem, rfl⟩)
          omega
        · simp [hmem] at hck

theorem STree.findSub_props :
    ∀ (t : STree), t.ids.Nodup →
      ∀ (u : STree), t.findSub u.id = some u →
        (∀ c ∈ u.children, t.findSub c.id = some c ∧ t.findParent c.id = some u.id) ∧
        (∀ k, t.findParent k = some u.id → ∃ c ∈ u.children, c.id = k) ∧
        (∀ (idx : ℕ) (hidx : idx < u.children.length), t.findSibRank u.children[idx].id = idx)
  | .node r L cs, hnd, u, hu => by
    simp only [STree.ids, STree.idsList_eq] at hnd
    have hnd_cs : (cs.flatMap STree.ids).Nodup := (List.nodup_cons.1 hnd).2
    have hr_not_cs : r ∉ cs.flatMap STree.ids := (List.nodup_cons.1 hnd).1
    have hcs_disj : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ k, k ∈ c₁.ids → k ∉ c₂.ids := by
      intro c₁ hc₁ c₂ hc₂ hne k hk₁ hk₂
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hc₁
      rw [heq] at hnd_cs hc₂
      have hc₂' : c₂ ∈ l₁ ∨ c₂ ∈ l₂ := by
        rcases List.mem_append.1 hc₂ with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.1 h2 with rfl | h2'
          · exact absurd rfl hne
          · exact Or.inr h2'
      rw [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd_cs
      rcases hc₂' with h1 | h2
      · exact hnd_cs.2.2 k (List.mem_flatMap.2 ⟨c₂, h1, hk₂⟩) k (List.mem_append_left _ hk₁) rfl
      · exact hnd_cs.2.1.2.2 k hk₁ k (List.mem_flatMap.2 ⟨c₂, h2, hk₂⟩) rfl
    have hfindSub_none : ∀ (xs : List STree) (k : ℕ),
        (∀ x ∈ xs, k ∉ x.ids) → xs.findSome? (STree.findSub k) = none := by
      intro xs k hall
      rw [List.findSome?_eq_none_iff]
      intro x hx
      by_contra hne
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
      exact hall x hx ((STree.findSub_some_iff k x).1 ⟨w, hw⟩)
    have hfindParent_none : ∀ (xs : List STree) (k : ℕ),
        (∀ x ∈ xs, k ∉ x.ids) → xs.findSome? (STree.findParent k) = none := by
      intro xs k hall
      rw [List.findSome?_eq_none_iff]
      intro x hx
      by_contra hne
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
      exact hall x hx (STree.findParent_mem_ids k x w hw)
    simp only [STree.findSub_eq] at hu
    by_cases hr_eq : r = u.id
    · simp only [hr_eq, ↓reduceIte, Option.some.injEq] at hu
      cases u with
      | node ui uL ucs =>
        simp only [STree.id, STree.node.injEq] at hr_eq hu
        subst hr_eq
        obtain ⟨_, rfl, rfl⟩ := hu
        change (∀ c ∈ cs, (STree.node r L cs).findSub c.id = some c ∧ (STree.node r L cs).findParent c.id = some r) ∧
          (∀ k, (STree.node r L cs).findParent k = some r → ∃ c ∈ cs, c.id = k) ∧
          (∀ (idx : ℕ) (hidx : idx < cs.length), (STree.node r L cs).findSibRank cs[idx].id = idx)
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          have hcid_ne : r ≠ c.id := fun heq => hr_not_cs (List.mem_flatMap.2 ⟨c, hc, heq ▸ c.id_mem_ids⟩)
          refine ⟨?_, ?_⟩
          · simp only [STree.findSub_eq, hcid_ne, ↓reduceIte]
            obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hc
            rw [heq, List.findSome?_append]
            have hl₁ : l₁.findSome? (STree.findSub c.id) = none :=
              hfindSub_none l₁ c.id fun x hx hmem => by
                have hxcs : x ∈ cs := heq ▸ List.mem_append_left _ hx
                have hne : x ≠ c := by
                  intro hxc; subst hxc
                  rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_cs
                  exact hnd_cs.2.2 x.id (List.mem_flatMap.2 ⟨x, hx, x.id_mem_ids⟩) x.id
                    (List.mem_append_left _ x.id_mem_ids) rfl
                exact hcs_disj c hc x hxcs hne.symm c.id c.id_mem_ids hmem
            rw [hl₁]
            simp only [Option.none_or, List.findSome?_cons]
            have hcself : c.findSub c.id = some c := by cases c with | node _ _ _ => simp [STree.findSub_eq, STree.id]
            rw [hcself]
          · simp only [STree.findParent_eq]
            have hany : cs.any (fun x => x.id == c.id) = true :=
              List.any_eq_true.2 ⟨c, hc, beq_self_eq_true _⟩
            simp [hany]
        · intro k hk
          simp only [STree.findParent_eq] at hk
          by_cases hany : cs.any (fun x => x.id == k) = true
          · rw [List.any_eq_true] at hany
            obtain ⟨c, hc, hcid⟩ := hany
            exact ⟨c, hc, _root_.beq_iff_eq.1 hcid⟩
          · exfalso
            have hanyf : cs.any (fun x => x.id == k) = false := Bool.eq_false_iff.2 hany
            simp only [hanyf, Bool.false_eq_true, ↓reduceIte] at hk
            rw [List.findSome?_eq_some_iff] at hk
            obtain ⟨_, c, _, heq, hcr, _⟩ := hk
            exact hr_not_cs (List.mem_flatMap.2 ⟨c, heq ▸ List.mem_append_right _ (List.mem_cons_self ..),
              STree.findParent_parent_mem_ids k c r hcr⟩)
        · intro idx hidx
          simp only [STree.findSibRank_eq]
          have hfi : cs.findIdx? (fun c => c.id == cs[idx].id) = some idx := by
            rw [List.findIdx?_eq_some_iff_getElem]
            refine ⟨hidx, beq_self_eq_true _, fun j hj => ?_⟩
            simp only [_root_.beq_iff_eq]
            intro heq
            have hne : j ≠ idx := Nat.ne_of_lt hj
            have hnd_ids : (cs.map STree.id).Nodup := by
              have hsub : ∀ l : List STree, (l.map STree.id).Sublist (l.flatMap STree.ids) := by
                intro l
                induction l with
                | nil => exact List.Sublist.refl _
                | cons x xs ih =>
                  simp only [List.map_cons, List.flatMap_cons]
                  cases x with | node xi xL xcs =>
                  simp only [STree.id, STree.ids, List.cons_append]
                  exact List.Sublist.cons_cons xi (ih.trans (List.sublist_append_right _ _))
              exact hnd_cs.sublist (hsub cs)
            have hfin := (List.nodup_iff_injective_getElem.1 hnd_ids)
              (a₁ := ⟨j, by simp [Nat.lt_trans hj hidx]⟩) (a₂ := ⟨idx, by simp [hidx]⟩)
              (by simpa using heq)
            exact hne (congrArg Fin.val hfin)
          rw [hfi]
    · simp only [hr_eq, ↓reduceIte] at hu
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨l₁, c₀, l₂, heq, hc₀u, _⟩ := hu
      have hc₀mem : c₀ ∈ cs := heq ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have hndc₀ : c₀.ids.Nodup := by
        rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd_cs
        exact hnd_cs.2.1.1
      have hih := STree.findSub_props c₀ hndc₀ u hc₀u
      have hu_in_c₀ : u.id ∈ c₀.ids := (STree.findSub_some_iff u.id c₀).1 ⟨u, hc₀u⟩
      have hdisj_l₁ : ∀ x ∈ l₁, ∀ k ∈ c₀.ids, k ∉ x.ids := fun x hx k hk hkx => by
        rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_cs
        exact hnd_cs.2.2 k (List.mem_flatMap.2 ⟨x, hx, hkx⟩) k (List.mem_append_left _ hk) rfl
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        have hsub_c := hih.1 c hc
        have hcid_in_c₀ : c.id ∈ c₀.ids := (STree.findSub_some_iff c.id c₀).1 ⟨c, hsub_c.1⟩
        have hrc : r ≠ c.id := fun h => hr_not_cs (List.mem_flatMap.2 ⟨c₀, hc₀mem, h ▸ hcid_in_c₀⟩)
        have hnot_direct : cs.any (fun x => x.id == c.id) = false := by
          rw [List.any_eq_false]
          intro x hx
          simp only [_root_.beq_iff_eq]
          intro hxeq
          by_cases hxc₀ : x = c₀
          · subst hxc₀
            cases x with
            | node c0i c0L c0cs =>
              simp only [STree.id] at hxeq
              simp only [STree.ids, STree.idsList_eq, STree.pruneEmptyList_eq] at hndc₀
              have hnd0 := List.nodup_cons.1 hndc₀
              have hp := hsub_c.2
              have hc_in_c0cs : c.id ∈ c0cs.flatMap STree.ids := by
                simp only [STree.findParent_eq] at hp
                by_cases hany : c0cs.any (fun y => y.id == c.id) = true
                · rw [List.any_eq_true] at hany
                  obtain ⟨y, hy, hyid⟩ := hany
                  exact List.mem_flatMap.2 ⟨y, hy, (_root_.beq_iff_eq.1 hyid) ▸ y.id_mem_ids⟩
                · have hanyf : c0cs.any (fun y => y.id == c.id) = false := Bool.eq_false_iff.2 hany
                  simp only [hanyf, Bool.false_eq_true, ↓reduceIte] at hp
                  rw [List.findSome?_eq_some_iff] at hp
                  obtain ⟨_, y, _, hyq, hyp, _⟩ := hp
                  exact List.mem_flatMap.2 ⟨y, hyq ▸ List.mem_append_right _ (List.mem_cons_self ..),
                    STree.findParent_mem_ids c.id y u.id hyp⟩
              exact hnd0.1 (hxeq ▸ hc_in_c0cs)
          · exact hcs_disj c₀ hc₀mem x hx (Ne.symm hxc₀) c.id hcid_in_c₀ (hxeq ▸ x.id_mem_ids)
        refine ⟨?_, ?_⟩
        · simp only [STree.findSub_eq, hrc, ↓reduceIte]
          rw [heq, List.findSome?_append, hfindSub_none l₁ c.id (fun x hx => hdisj_l₁ x hx c.id hcid_in_c₀)]
          simp only [Option.none_or, List.findSome?_cons, hsub_c.1]
        · simp only [STree.findParent_eq, hnot_direct, Bool.false_eq_true, ↓reduceIte]
          rw [heq, List.findSome?_append, hfindParent_none l₁ c.id (fun x hx => hdisj_l₁ x hx c.id hcid_in_c₀)]
          simp only [Option.none_or, List.findSome?_cons, hsub_c.2]
      · intro k hk
        simp only [STree.findParent_eq] at hk
        by_cases hany : cs.any (fun x => x.id == k) = true
        · simp only [hany, ↓reduceIte, Option.some.injEq] at hk
          exact absurd hk hr_eq
        · have hanyf : cs.any (fun x => x.id == k) = false := Bool.eq_false_iff.2 hany
          simp only [hanyf, Bool.false_eq_true, ↓reduceIte] at hk
          rw [List.findSome?_eq_some_iff] at hk
          obtain ⟨_, x, _, hxq, hxk, _⟩ := hk
          have hxcs : x ∈ cs := hxq ▸ List.mem_append_right _ (List.mem_cons_self ..)
          have hxc₀ : x = c₀ := by
            by_contra hne
            exact hcs_disj x hxcs c₀ hc₀mem hne u.id (STree.findParent_parent_mem_ids k x u.id hxk) hu_in_c₀
          subst hxc₀
          exact hih.2.1 k hxk
      · intro idx hidx
        have hsub_c := hih.1 u.children[idx] (List.getElem_mem hidx)
        have hcid_in_c₀ : u.children[idx].id ∈ c₀.ids :=
          (STree.findSub_some_iff _ c₀).1 ⟨_, hsub_c.1⟩
        have hnot_direct : cs.findIdx? (fun x => x.id == u.children[idx].id) = none := by
          rw [List.findIdx?_eq_none_iff]
          intro x hx
          simp only [beq_eq_false_iff_ne]
          intro hxeq
          by_cases hxc₀ : x = c₀
          · subst hxc₀
            cases x with | node c0i c0L c0cs =>
            simp only [STree.id] at hxeq
            simp only [STree.ids, STree.idsList_eq, STree.pruneEmptyList_eq] at hndc₀
            have hnd0 := List.nodup_cons.1 hndc₀
            have hp := hsub_c.2
            have hmk : u.children[idx].id ∈ c0cs.flatMap STree.ids := by
              simp only [STree.findParent_eq] at hp
              by_cases hany : c0cs.any (fun y => y.id == u.children[idx].id) = true
              · rw [List.any_eq_true] at hany; obtain ⟨y, hy, hyid⟩ := hany
                exact List.mem_flatMap.2 ⟨y, hy, (_root_.beq_iff_eq.1 hyid) ▸ y.id_mem_ids⟩
              · have hanyf : c0cs.any (fun y => y.id == u.children[idx].id) = false := Bool.eq_false_iff.2 hany
                simp only [hanyf, Bool.false_eq_true, ↓reduceIte] at hp
                rw [List.findSome?_eq_some_iff] at hp; obtain ⟨_, y, _, hyq, hyp, _⟩ := hp
                exact List.mem_flatMap.2 ⟨y, hyq ▸ List.mem_append_right _ (List.mem_cons_self ..),
                  STree.findParent_mem_ids _ y u.id hyp⟩
            exact hnd0.1 (hxeq ▸ hmk)
          · exact hcs_disj c₀ hc₀mem x hx (Ne.symm hxc₀) _ hcid_in_c₀ (hxeq ▸ x.id_mem_ids)
        simp only [STree.findSibRank_eq, hnot_direct]
        rw [heq, List.findSome?_append]
        have hl₁ : l₁.findSome? (fun c => if u.children[idx].id ∈ c.ids then some (c.findSibRank u.children[idx].id) else none) = none := by
          rw [List.findSome?_eq_none_iff]
          intro x hx
          simp [hdisj_l₁ x hx _ hcid_in_c₀]
        rw [hl₁]
        simp only [Option.none_or, List.findSome?_cons, hcid_in_c₀, ↓reduceIte, Option.getD_some]
        exact hih.2.2 idx hidx

/-- Two `Valid n ∧ GoodIds` trees with the same root ID, same labels for all IDs, same parent for
    all IDs, and same sibling rank for all IDs must be EQUAL! -/
theorem STree.eq_of_flat_eq (n : ℕ) (t₁ t₂ : STree)
    (hv₁ : t₁.Valid n) (hg₁ : t₁.GoodIds) (hv₂ : t₂.Valid n) (hg₂ : t₂.GoodIds)
    (hroot : t₁.id = t₂.id)
    (hlab : ∀ id < n, (t₁.findSub id).map STree.label = (t₂.findSub id).map STree.label)
    (hpar : ∀ id < n, t₁.findParent id = t₂.findParent id)
    (hrank : ∀ id < n, t₁.findSibRank id = t₂.findSibRank id) :
    t₁ = t₂ := by
  have heq_sub : ∀ (k : ℕ) (u₁ u₂ : STree), u₁.nodeCount ≤ k →
      t₁.findSub u₁.id = some u₁ → t₂.findSub u₂.id = some u₂ → u₁.id = u₂.id → u₁ = u₂ := by
    intro k
    induction k with
    | zero => intro u₁ _ hle; cases u₁ with | node _ _ _ => simp [STree.nodeCount] at hle
    | succ k ih =>
      intro u₁ u₂ hle hu₁ hu₂ hid
      have hu₁_lt : u₁.id < n := by
        have hmem := (STree.findSub_some_iff u₁.id t₁).1 ⟨u₁, hu₁⟩
        exact lt_of_lt_of_le (hg₁.2 _ hmem) (t₁.nodeCount_le n hv₁)
      have hL : u₁.label = u₂.label := by
        have h1 := hlab u₁.id hu₁_lt
        rw [hu₁, hid, hu₂] at h1
        simpa using h1
      have hp₁ := STree.findSub_props t₁ hg₁.1 u₁ hu₁
      have hp₂ := STree.findSub_props t₂ hg₂.1 u₂ hu₂
      have hchild_match : ∀ (i : ℕ) (hi : i < u₁.children.length),
          ∃ (j : ℕ) (hj : j < u₂.children.length), u₁.children[i].id = u₂.children[j].id ∧ i = j := by
        intro i hi
        have hc₁ := hp₁.1 u₁.children[i] (List.getElem_mem hi)
        have hcid_lt : u₁.children[i].id < n := by
          have hmem := (STree.findSub_some_iff _ t₁).1 ⟨_, hc₁.1⟩
          exact lt_of_lt_of_le (hg₁.2 _ hmem) (t₁.nodeCount_le n hv₁)
        have hpar₂ : t₂.findParent u₁.children[i].id = some u₂.id := by
          rw [← hpar _ hcid_lt, hc₁.2, hid]
        obtain ⟨c₂, hc₂mem, hc₂id⟩ := hp₂.2.1 _ hpar₂
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂mem
        have hr1 := hp₁.2.2 i hi
        have hr2 := hp₂.2.2 j hj
        have hreq := hrank _ hcid_lt
        rw [hr1, ← hc₂id, hr2] at hreq
        exact ⟨j, hj, hc₂id.symm, hreq⟩
      have hchild_match_rev : ∀ (j : ℕ) (hj : j < u₂.children.length),
          ∃ (i : ℕ) (hi : i < u₁.children.length), i = j := by
        intro j hj
        have hc₂ := hp₂.1 u₂.children[j] (List.getElem_mem hj)
        have hcid_lt : u₂.children[j].id < n := by
          have hmem := (STree.findSub_some_iff _ t₂).1 ⟨_, hc₂.1⟩
          exact lt_of_lt_of_le (hg₂.2 _ hmem) (t₂.nodeCount_le n hv₂)
        have hpar₁ : t₁.findParent u₂.children[j].id = some u₁.id := by
          rw [hpar _ hcid_lt, hc₂.2, ← hid]
        obtain ⟨c₁, hc₁mem, hc₁id⟩ := hp₁.2.1 _ hpar₁
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁mem
        have hr1 := hp₁.2.2 i hi
        have hr2 := hp₂.2.2 j hj
        have hreq := hrank _ hcid_lt
        rw [hr2] at hreq
        rw [← hc₁id, hr1] at hreq
        exact ⟨i, hi, hreq⟩
      have hlen_eq : u₁.children.length = u₂.children.length := by
        refine le_antisymm ?_ ?_
        · by_cases h0 : u₁.children.length = 0
          · omega
          · obtain ⟨j, hj, _, hij⟩ := hchild_match (u₁.children.length - 1) (by omega)
            omega
        · by_cases h0 : u₂.children.length = 0
          · omega
          · obtain ⟨i, hi, hij⟩ := hchild_match_rev (u₂.children.length - 1) (by omega)
            omega
      have hcs_eq : u₁.children = u₂.children := by
        refine List.ext_getElem hlen_eq fun i hi₁ hi₂ => ?_
        obtain ⟨j, hj, hid_eq, rfl⟩ := hchild_match i hi₁
        have hnc_le : u₁.children[i].nodeCount ≤ k := by
          cases u₁ with
          | node _ _ cs =>
            simp only [STree.nodeCount, STree.nodeCountList_eq, STree.children] at hle hi₁ ⊢
            have hmem_le : cs[i].nodeCount ≤ (cs.map STree.nodeCount).sum :=
              list_le_sum_of_mem (List.mem_map.2 ⟨cs[i], List.getElem_mem hi₁, rfl⟩)
            omega
        exact ih u₁.children[i] u₂.children[i] hnc_le
          (hp₁.1 _ (List.getElem_mem hi₁)).1 (hp₂.1 _ (List.getElem_mem hi₂)).1 hid_eq
      cases u₁ with | node i1 L1 cs1 =>
      cases u₂ with | node i2 L2 cs2 =>
      simp only [STree.id, STree.label, STree.children] at hid hL hcs_eq
      rw [hid, hL, hcs_eq]
  have hr₁ : t₁.findSub t₁.id = some t₁ := by cases t₁ with | node _ _ _ => simp [STree.findSub_eq, STree.id]
  have hr₂ : t₂.findSub t₂.id = some t₂ := by cases t₂ with | node _ _ _ => simp [STree.findSub_eq, STree.id]
  exact heq_sub t₁.nodeCount t₁ t₂ le_rfl hr₁ hr₂ hroot

/-- Cardinality bound on `StateWF n` for `bfsReachable_spec` / `GenDPW.toDPW_iff`! -/
theorem piterman_card_bound (n : ℕ) (L : List (Option STree × ℕ))
    (hnd : L.Nodup) (hwf : ∀ s ∈ L, StateWF n s) :
    L.length ≤ (pitermanFuel n).val := by
  classical
  let enc (s : Option STree × ℕ) : FlatState n :=
    match s.1 with
    | none =>
      (none, fun _ _ => false, fun _ => none, fun _ => ⟨0, Nat.succ_pos n⟩,
        ⟨min s.2 (2 * n + 2), by omega⟩)
    | some t =>
      (if h : t.id < n then some ⟨t.id, h⟩ else none,
       fun i q => match t.findSub i.val with | some u => sMem u.label q.val | none => false,
       fun i => match t.findParent i.val with
         | some p => if hp : p < n then some ⟨p, hp⟩ else none
         | none => none,
       fun i => ⟨min (t.findSibRank i.val) n, by omega⟩,
       ⟨min s.2 (2 * n + 2), by omega⟩)
  have hinj : ∀ s₁ ∈ L, ∀ s₂ ∈ L, enc s₁ = enc s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hwf₁ := hwf s₁ hs₁
    have hwf₂ := hwf s₂ hs₂
    have hp_eq : s₁.2 = s₂.2 := by
      have h5 := congrArg (fun x : FlatState n => x.2.2.2.2.val) heq
      cases h1 : s₁.1 <;> cases h2 : s₂.1 <;> simp only [enc, h1, h2] at h5
      all_goals (have := hwf₁.2; have := hwf₂.2; omega)
    rcases s₁ with ⟨ot₁, p₁⟩
    rcases s₂ with ⟨ot₂, p₂⟩
    dsimp only at hp_eq
    subst hp_eq
    congr 1
    cases ot₁ with
    | none =>
      cases ot₂ with
      | none => rfl
      | some t₂ =>
        obtain ⟨hv₂, hg₂⟩ := hwf₂.1 t₂ rfl
        have hr₂ : t₂.id < n := lt_of_lt_of_le (hg₂.2 t₂.id t₂.id_mem_ids) (t₂.nodeCount_le n hv₂)
        have h1 := congrArg Prod.fst heq
        simp [enc, hr₂] at h1
    | some t₁ =>
      cases ot₂ with
      | none =>
        obtain ⟨hv₁, hg₁⟩ := hwf₁.1 t₁ rfl
        have hr₁ : t₁.id < n := lt_of_lt_of_le (hg₁.2 t₁.id t₁.id_mem_ids) (t₁.nodeCount_le n hv₁)
        have h1 := congrArg Prod.fst heq
        simp [enc, hr₁] at h1
      | some t₂ =>
        congr 1
        obtain ⟨hv₁, hg₁⟩ := hwf₁.1 t₁ rfl
        obtain ⟨hv₂, hg₂⟩ := hwf₂.1 t₂ rfl
        have hr₁ : t₁.id < n := lt_of_lt_of_le (hg₁.2 t₁.id t₁.id_mem_ids) (t₁.nodeCount_le n hv₁)
        have hr₂ : t₂.id < n := lt_of_lt_of_le (hg₂.2 t₂.id t₂.id_mem_ids) (t₂.nodeCount_le n hv₂)
        have hroot : t₁.id = t₂.id := by
          have h1 := congrArg Prod.fst heq
          simp only [enc, hr₁, hr₂, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at h1
          exact h1
        have hlab : ∀ id < n, (t₁.findSub id).map STree.label = (t₂.findSub id).map STree.label := by
          intro id hid
          have h2 := congrFun (congrArg (fun x : FlatState n => x.2.1) heq) ⟨id, hid⟩
          simp only [enc] at h2
          cases hf1 : t₁.findSub id with
          | none =>
            cases hf2 : t₂.findSub id with
            | none => rfl
            | some u₂ =>
              exfalso
              have hv := STree.findSub_valid n id t₂ hv₂ u₂ hf2
              have hne2 : ∃ q < n, sMem u₂.label q = true := by
                cases u₂ with | node _ _ _ => simp only [STree.Valid] at hv; exact hv.2.1
              obtain ⟨q, hq, hqm⟩ := hne2
              have hqeq := congrFun h2 ⟨q, hq⟩
              simp [hf1, hf2, hqm] at hqeq
          | some u₁ =>
            cases hf2 : t₂.findSub id with
            | none =>
              exfalso
              have hv := STree.findSub_valid n id t₁ hv₁ u₁ hf1
              have hne1 : ∃ q < n, sMem u₁.label q = true := by
                cases u₁ with | node _ _ _ => simp only [STree.Valid] at hv; exact hv.2.1
              obtain ⟨q, hq, hqm⟩ := hne1
              have hqeq := congrFun h2 ⟨q, hq⟩
              simp [hf1, hf2, hqm] at hqeq
            | some u₂ =>
              simp only [Option.map_some, Option.some.injEq]
              have hlen1 : u₁.label.length = n := by
                have hv := STree.findSub_valid n id t₁ hv₁ u₁ hf1
                cases u₁ with | node _ _ _ => simp only [STree.Valid] at hv; exact hv.1
              have hlen2 : u₂.label.length = n := by
                have hv := STree.findSub_valid n id t₂ hv₂ u₂ hf2
                cases u₂ with | node _ _ _ => simp only [STree.Valid] at hv; exact hv.1
              refine List.ext_getElem (by omega) fun q hq₁ hq₂ => ?_
              have hqn : q < n := hlen1 ▸ hq₁
              have hqeq := congrFun h2 ⟨q, hqn⟩
              simp only [hf1, hf2] at hqeq
              rwa [sMem_eq_getElem hq₁, sMem_eq_getElem hq₂] at hqeq
        have hpar_lt : ∀ (t : STree), t.Valid n → t.GoodIds → ∀ id p, t.findParent id = some p → p < n :=
          fun t hv hg id p hp =>
            lt_of_lt_of_le (hg.2 p (STree.findParent_parent_mem_ids id t p hp)) (t.nodeCount_le n hv)
        have hpar : ∀ id < n, t₁.findParent id = t₂.findParent id := by
          intro id hid
          have h3 := congrFun (congrArg (fun x : FlatState n => x.2.2.1) heq) ⟨id, hid⟩
          simp only [enc] at h3
          cases hp1 : t₁.findParent id with
          | none =>
            cases hp2 : t₂.findParent id with
            | none => rfl
            | some p₂ =>
              have hp2lt := hpar_lt t₂ hv₂ hg₂ id p₂ hp2
              simp [hp1, hp2, hp2lt] at h3
          | some p₁ =>
            cases hp2 : t₂.findParent id with
            | none =>
              have hp1lt := hpar_lt t₁ hv₁ hg₁ id p₁ hp1
              simp [hp1, hp2, hp1lt] at h3
            | some p₂ =>
              have hp1lt := hpar_lt t₁ hv₁ hg₁ id p₁ hp1
              have hp2lt := hpar_lt t₂ hv₂ hg₂ id p₂ hp2
              simp only [hp1, hp2, hp1lt, hp2lt, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at h3
              rw [h3]
        have hrank : ∀ id < n, t₁.findSibRank id = t₂.findSibRank id := by
          intro id hid
          have h4 := congrArg Fin.val (congrFun (congrArg (fun x : FlatState n => x.2.2.2.1) heq) ⟨id, hid⟩)
          simp only [enc] at h4
          have hle1 := le_trans (t₁.findSibRank_le_nodeCount id) (t₁.nodeCount_le n hv₁)
          have hle2 := le_trans (t₂.findSibRank_le_nodeCount id) (t₂.nodeCount_le n hv₂)
          omega
        exact STree.eq_of_flat_eq n t₁ t₂ hv₁ hg₁ hv₂ hg₂ hroot hlab hpar hrank
  have hmap_nd : (L.map enc).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    exact hinj
  have hle_card : L.length ≤ Fintype.card (FlatState n) := by
    rw [← List.length_map (f := enc), ← List.toFinset_card_of_nodup hmap_nd]
    exact Finset.card_le_univ _
  have hcard_flat : Fintype.card (FlatState n) =
      (n + 1) * (2 ^ (n * n)) * (n + 1) ^ n * (n + 1) ^ n * (2 * n + 3) := by
    simp only [FlatState, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool, ← Nat.pow_mul]
    simp only [Nat.mul_assoc]
  have hfuel_val : (pitermanFuel n).val =
      (n + 1) * (2 ^ (n * n)) * (n + 1) ^ n * (n + 1) ^ n * (2 * n + 3) + 1 := by
    simp [pitermanFuel, Fuel.val]
  omega

/-! ### Step-Tracking Lemmas for Piterman's Construction -/

theorem foldl_min_le (xs : List ℕ) (init : ℕ) : xs.foldl min init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih _) (Nat.min_le_left init x)

theorem foldl_min_le_of_mem (xs : List ℕ) (init x : ℕ) (hx : x ∈ xs) :
    xs.foldl min init ≤ x := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact le_trans (foldl_min_le rest _) (Nat.min_le_right init x)
    · exact ih (min init a) hx'

theorem lt_foldl_min_iff (xs : List ℕ) (init k : ℕ) :
    k < xs.foldl min init ↔ k < init ∧ ∀ x ∈ xs, k < x := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, lt_min_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem STree.findSub_self (t : STree) : t.findSub t.id = some t := by
  cases t with | node _ _ _ => simp [STree.findSub_eq, STree.id]

theorem STree.findSub_id_eq (id : ℕ) :
    ∀ (t u : STree), t.findSub id = some u → u.id = id
  | .node i L cs, u, hu => by
    simp only [STree.findSub_eq] at hu
    by_cases hi : i = id
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hu; simp [STree.id, hi]
    · simp only [hi, ↓reduceIte] at hu
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨_, c, _, hce, hcu, _⟩ := hu
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      exact STree.findSub_id_eq id c u hcu
termination_by t _ _ => sizeOf t

theorem STree.findSub_macroSpawn {α : Type} (W : NBW α) (a : α) (k : ℕ) (hk : k < W.size) :
    ∀ (t u : STree), t.findSub k = some u →
      (t.macroSpawn W a).findSub k = some (u.macroSpawn W a)
  | .node i L cs, u, hu => by
    simp only [STree.findSub_eq] at hu
    simp only [STree.macroSpawn, STree.findSub_eq]
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu ⊢
      subst hu; simp [STree.macroSpawn]
    · simp only [hi, ↓reduceIte] at hu ⊢
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨l₁, c, l₂, hce, hcu, hl₁⟩ := hu
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      have hih := STree.findSub_macroSpawn W a k hk c u hcu
      have hmap_none : (l₁.map (STree.macroSpawn W a)).findSome? (STree.findSub k) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        by_contra hne
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
        have hk_in : k ∈ (y.macroSpawn W a).ids := (STree.findSub_some_iff k _).1 ⟨w, hw⟩
        have hk_f : k ∈ (y.macroSpawn W a).ids.filter (· < W.size) :=
          List.mem_filter.2 ⟨hk_in, decide_eq_true hk⟩
        rw [← STree.ids_filter_lt_nodup_macroSpawn W a y] at hk_f
        obtain ⟨u', hu'⟩ := (STree.findSub_some_iff k y).2 (List.mem_filter.1 hk_f).1
        rw [hl₁ y hy] at hu'; cases hu'
      have hcs_map : (cs.map (STree.macroSpawn W a)).findSome? (STree.findSub k) =
          some (u.macroSpawn W a) := by
        rw [hce, List.map_append, List.map_cons, List.findSome?_append, hmap_none]
        simp [hih]
      simp only [STree.macroSpawnList_eq]
      split_ifs
      · exact hcs_map
      · rw [List.findSome?_append, hcs_map]; rfl
termination_by t _ _ => sizeOf t

theorem STree.findSub_horizMergeAux (n k : ℕ) :
    ∀ (t u : STree) (m0 : StateSet), m0.length = n → t.PreValid n → t.findSub k = some u →
      ∃ mask : StateSet, mask.length = n ∧
        (t.horizMergeAux n m0).findSub k = some (u.horizMergeAux n mask)
  | .node i L cs, u, m0, hm0, hpv, hu => by
    simp only [STree.PreValid] at hpv
    simp only [STree.findSub_eq] at hu
    simp only [STree.horizMergeAux, STree.findSub_eq]
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu ⊢
      subst hu; exact ⟨m0, hm0, rfl⟩
    · simp only [hi, ↓reduceIte] at hu ⊢
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨l₁, c, l₂, hce, hcu, hl₁⟩ := hu
      -- Track `horizMergeAux.go` across `l₁ ++ c :: l₂`
      have hgo_split : ∀ (xs : List STree) (seen : StateSet),
          seen.length = n →
          (∀ x ∈ xs, x.PreValid n) →
          (∀ x ∈ xs, x.findSub k = none) →
          ∃ seen' : StateSet, seen'.length = n ∧
            (∀ ys, STree.horizMergeAux.go n m0 seen (xs ++ ys) =
              STree.horizMergeAux.go n m0 seen xs ++ STree.horizMergeAux.go n m0 seen' ys) ∧
            (STree.horizMergeAux.go n m0 seen xs).findSome? (STree.findSub k) = none := by
        intro xs
        induction xs with
        | nil =>
          intro seen hseen _ _
          exact ⟨seen, hseen, fun _ => rfl, rfl⟩
        | cons x rest ih =>
          intro seen hseen hxpv hxnone
          have hx1 := hxpv x (List.mem_cons_self ..)
          have hxL : x.label.length = n := by cases x; simp only [STree.PreValid] at hx1; exact hx1.1
          obtain ⟨seen', hseen', happ, hnone⟩ := ih (sUnion seen x.label) (by simp [hseen, hxL])
            (fun y hy => hxpv y (List.mem_cons_of_mem x hy))
            (fun y hy => hxnone y (List.mem_cons_of_mem x hy))
          refine ⟨seen', hseen', fun ys => ?_, ?_⟩
          · simp only [List.cons_append, STree.horizMergeAux.go, happ ys]
          · simp only [STree.horizMergeAux.go, List.findSome?_cons]
            have hx_hm : (x.horizMergeAux n (sUnion m0 seen)).findSub k = none := by
              by_contra hne
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
              have hk_in : k ∈ (x.horizMergeAux n (sUnion m0 seen)).ids :=
                (STree.findSub_some_iff k _).1 ⟨w, hw⟩
              rw [STree.ids_horizMergeAux] at hk_in
              obtain ⟨u', hu'⟩ := (STree.findSub_some_iff k x).2 hk_in
              rw [hxnone x (List.mem_cons_self ..)] at hu'; cases hu'
            rw [hx_hm]; exact hnone
      obtain ⟨seen', hseen', happ, hnone⟩ := hgo_split l₁ (sEmpty n) (length_sEmpty n)
        (fun x hx => hpv.2.1 x (hce ▸ List.mem_append_left _ hx)) hl₁
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      obtain ⟨mask, hmask, hih⟩ := STree.findSub_horizMergeAux n k c u (sUnion m0 seen')
        (by simp [hm0, hseen']) (hpv.2.1 c hcmem) hcu
      refine ⟨mask, hmask, ?_⟩
      rw [hce, happ (c :: l₂), List.findSome?_append, hnone]
      simp [STree.horizMergeAux.go, hih]
termination_by t _ _ _ _ _ => sizeOf t

theorem STree.findSub_pruneEmpty (n k : ℕ) (hk : k < n) :
    ∀ (t t' u' : STree), (t.ids.filter (· < n)).Nodup →
      t.pruneEmpty = some t' → t'.findSub k = some u' →
      ∃ u : STree, t.findSub k = some u ∧ u.pruneEmpty = some u'
  | .node i L cs, t', u', hnd, hpr, hu' => by
    by_cases hemp : sIsEmpty L = true
    · simp [STree.pruneEmpty, hemp] at hpr
    · have hempf : sIsEmpty L = false := Bool.eq_false_iff.2 hemp
      simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpr
      subst hpr
      simp only [STree.findSub_eq] at hu' ⊢
      by_cases hi : i = k
      · simp only [hi, ↓reduceIte, Option.some.injEq] at hu' ⊢
        subst hi; subst hu'
        exact ⟨.node i L cs, rfl, by simp [STree.pruneEmpty, hempf]⟩
      · simp only [hi, ↓reduceIte] at hu' ⊢
        rw [List.findSome?_eq_some_iff] at hu'
        obtain ⟨l₁', c', l₂', hce', hc'u', _⟩ := hu'
        have hc'mem : c' ∈ cs.filterMap STree.pruneEmpty := by
          rw [← STree.pruneEmptyList_eq]
          exact hce' ▸ List.mem_append_right _ (List.mem_cons_self ..)
        rw [List.mem_filterMap] at hc'mem
        obtain ⟨c, hcmem, hcpr⟩ := hc'mem
        obtain ⟨l₁, l₂, hce⟩ := List.append_of_mem hcmem
        have hnd_cs : ((cs.flatMap STree.ids).filter (· < n)).Nodup := by
          simp only [STree.ids, STree.idsList_eq, List.filter_cons] at hnd
          split_ifs at hnd
          · exact (List.nodup_cons.1 hnd).2
          · exact hnd
        rw [hce, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
          List.nodup_append, List.nodup_append] at hnd_cs
        have hk_c : k ∈ c.ids :=
          (STree.ids_sublist_pruneEmpty c c' hcpr).subset ((STree.findSub_some_iff k c').1 ⟨u', hc'u'⟩)
        have hl₁_none : l₁.findSome? (STree.findSub k) = none := by
          rw [List.findSome?_eq_none_iff]
          intro x hx
          by_contra hne
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
          have hk_x : k ∈ x.ids := (STree.findSub_some_iff k x).1 ⟨w, hw⟩
          exact hnd_cs.2.2 k (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, hx, hk_x⟩, decide_eq_true hk⟩)
            k (List.mem_append_left _ (List.mem_filter.2 ⟨hk_c, decide_eq_true hk⟩)) rfl
        have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
          have := List.sizeOf_lt_of_mem hcmem; simp; omega
        obtain ⟨u, hcu, hupr⟩ := STree.findSub_pruneEmpty n k hk c c' u' hnd_cs.2.1.1 hcpr hc'u'
        refine ⟨u, ?_, hupr⟩
        rw [hce, List.findSome?_append, hl₁_none]
        simp [hcu]
termination_by t _ _ _ _ _ => sizeOf t

theorem STree.vertMerge_go_greens (n : ℕ) (xs : List STree) :
    (STree.vertMerge.go n xs).1 = xs.map (fun c => (c.vertMerge n).1) ∧
    (STree.vertMerge.go n xs).2 = xs.flatMap (fun c => (c.vertMerge n).2) := by
  induction xs with
  | nil => simp [STree.vertMerge.go]
  | cons x rest ih =>
    simp [STree.vertMerge.go, ih.1, ih.2]

theorem STree.vertMerge_greens_sub_ids (n : ℕ) :
    ∀ (t : STree) (k : ℕ), k ∈ (t.vertMerge n).2 → k ∈ (t.vertMerge n).1.ids ∧ k < n
  | .node id L cs, k, hk => by
    simp only [STree.vertMerge] at hk ⊢
    by_cases hsub : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = true
    · simp only [hsub, ↓reduceIte] at hk ⊢
      by_cases hid : id < n
      · simp only [hid, ↓reduceIte, List.mem_singleton] at hk
        subst hk; exact ⟨by simp [STree.ids], hid⟩
      · simp [hid] at hk
    · have hsubf := Bool.eq_false_iff.2 hsub
      simp only [hsubf, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [(STree.vertMerge_go_greens n cs).2] at hk
      rw [(STree.vertMerge_go_greens n cs).1]
      rw [List.mem_flatMap] at hk
      obtain ⟨c, hcmem, hkc⟩ := hk
      have _hsz : sizeOf c < sizeOf (STree.node id L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      have hih := STree.vertMerge_greens_sub_ids n c k hkc
      exact ⟨by simp only [STree.ids, STree.idsList_eq]; exact List.mem_cons_of_mem id (List.mem_flatMap.2 ⟨(c.vertMerge n).1,
        List.mem_map.2 ⟨c, hcmem, rfl⟩, hih.1⟩), hih.2⟩
termination_by t _ _ => sizeOf t

theorem STree.findSub_vertMerge (n k : ℕ) (hk : k < n) :
    ∀ (t u' : STree), (t.ids.filter (· < n)).Nodup →
      (t.vertMerge n).1.findSub k = some u' →
      ∃ u : STree, t.findSub k = some u ∧ (u.vertMerge n).1 = u' ∧
        (k ∈ (t.vertMerge n).2 ↔ k ∈ (u.vertMerge n).2)
  | .node i L cs, u', hnd, hu' => by
    simp only [STree.vertMerge] at hu' ⊢
    by_cases hsub : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = true
    · simp only [hsub, ↓reduceIte, STree.findSub_eq] at hu' ⊢
      by_cases hi : i = k
      · simp only [hi, ↓reduceIte, Option.some.injEq] at hu'
        subst hu'; subst hi
        exact ⟨.node i L cs, by simp [STree.findSub_eq], by simp [STree.vertMerge, hsub], by simp [STree.vertMerge, hsub]⟩
      · simp [hi] at hu'
    · have hsubf := Bool.eq_false_iff.2 hsub
      simp only [hsubf, Bool.false_eq_true, ↓reduceIte, STree.findSub_eq] at hu' ⊢
      by_cases hi : i = k
      · simp only [hi, ↓reduceIte, Option.some.injEq] at hu'
        subst hu'; subst hi
        refine ⟨.node i L cs, by simp [STree.findSub_eq], by simp [STree.vertMerge, hsubf], ?_⟩
        simp [STree.vertMerge, hsubf]
      · simp only [hi, ↓reduceIte] at hu'
        rw [(STree.vertMerge_go_greens n cs).1, List.findSome?_eq_some_iff] at hu'
        obtain ⟨l₁', c', l₂', hce', hc'u', _⟩ := hu'
        have hc'mem : c' ∈ cs.map (fun c => (c.vertMerge n).1) :=
          hce' ▸ List.mem_append_right _ (List.mem_cons_self ..)
        rw [List.mem_map] at hc'mem
        obtain ⟨c, hcmem, rfl⟩ := hc'mem
        obtain ⟨l₁, l₂, hce⟩ := List.append_of_mem hcmem
        have hnd_cs : ((cs.flatMap STree.ids).filter (· < n)).Nodup := by
          simp only [STree.ids, STree.idsList_eq, List.filter_cons] at hnd
          split_ifs at hnd
          · exact (List.nodup_cons.1 hnd).2
          · exact hnd
        rw [hce, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
          List.nodup_append, List.nodup_append] at hnd_cs
        have hk_c : k ∈ c.ids :=
          (STree.ids_sublist_vertMerge n c).subset ((STree.findSub_some_iff k _).1 ⟨u', hc'u'⟩)
        have hl₁_none : l₁.findSome? (STree.findSub k) = none := by
          rw [List.findSome?_eq_none_iff]
          intro x hx
          by_contra hne
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
          have hk_x : k ∈ x.ids := (STree.findSub_some_iff k x).1 ⟨w, hw⟩
          exact hnd_cs.2.2 k (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, hx, hk_x⟩, decide_eq_true hk⟩)
            k (List.mem_append_left _ (List.mem_filter.2 ⟨hk_c, decide_eq_true hk⟩)) rfl
        have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
          have := List.sizeOf_lt_of_mem hcmem; simp; omega
        obtain ⟨u, hcu, huvm, hug⟩ := STree.findSub_vertMerge n k hk c u' hnd_cs.2.1.1 hc'u'
        refine ⟨u, ?_, huvm, ?_⟩
        · simp only [STree.findSub_eq, hi, ↓reduceIte]
          rw [hce, List.findSome?_append, hl₁_none]; simp [hcu]
        · rw [(STree.vertMerge_go_greens n cs).2, List.mem_flatMap, ← hug]
          constructor
          · rintro ⟨x, hxmem, hxk⟩
            by_cases hxc : x = c
            · exact hxc ▸ hxk
            · exfalso
              have hk_x : k ∈ x.ids :=
                (STree.ids_sublist_vertMerge n x).subset (STree.vertMerge_greens_sub_ids n x k hxk).1
              rw [hce, List.mem_append, List.mem_cons] at hxmem
              rcases hxmem with hx1 | rfl | hx2
              · exact hnd_cs.2.2 k (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, hx1, hk_x⟩, decide_eq_true hk⟩)
                  k (List.mem_append_left _ (List.mem_filter.2 ⟨hk_c, decide_eq_true hk⟩)) rfl
              · exact hxc rfl
              · exact hnd_cs.2.1.2.2 k (List.mem_filter.2 ⟨hk_c, decide_eq_true hk⟩)
                  k (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, hx2, hk_x⟩, decide_eq_true hk⟩) rfl
          · intro hkc; exact ⟨c, hcmem, hkc⟩
termination_by t _ _ _ => sizeOf t

/-- Helper: if `kept` is `Nodup` and `∀ j < k, j ∈ kept` and `∀ j ∈ kept, j < n`, then
    `(kept.filter (· < k)).length = k`! Also `(kept.filter (· < k)).length ≤ k` ALWAYS! -/
theorem filter_lt_length_le (kept : List ℕ) (hnd : kept.Nodup) (k : ℕ) :
    (kept.filter (· < k)).length ≤ k := by
  have hnd' : (kept.filter (· < k)).Nodup := hnd.filter _
  have hsub : (kept.filter (· < k)).toFinset ⊆ Finset.range k := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact Finset.mem_range.2 (of_decide_eq_true hx.2)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd', Finset.card_range] at hcard
  exact hcard

theorem filter_lt_length_eq_iff (kept : List ℕ) (hnd : kept.Nodup) (k : ℕ) :
    (kept.filter (· < k)).length = k ↔ ∀ j < k, j ∈ kept := by
  have hnd' : (kept.filter (· < k)).Nodup := hnd.filter _
  have hsub : (kept.filter (· < k)).toFinset ⊆ Finset.range k := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact Finset.mem_range.2 (of_decide_eq_true hx.2)
  constructor
  · intro heq j hj
    have heq_set : (kept.filter (· < k)).toFinset = Finset.range k :=
      Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hnd', Finset.card_range]; omega)
    have hmem : j ∈ (kept.filter (· < k)).toFinset := heq_set ▸ Finset.mem_range.2 hj
    rw [List.mem_toFinset, List.mem_filter] at hmem
    exact hmem.1
  · intro hall
    have heq_set : (kept.filter (· < k)).toFinset = Finset.range k := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hall x h, h⟩⟩
    rw [← List.toFinset_card_of_nodup hnd', heq_set, Finset.card_range]

/-- Tracking `findSub` through `compact`! -/
theorem STree.findSub_compact (n k : ℕ) (kept : List ℕ) (hkept_nd : kept.Nodup) (hk : k < n)
    (hkk : k ∈ kept) :
    ∀ (t u : STree) (fr : ℕ),
      (t.ids.filter (· < n)).Nodup →
      (∀ i ∈ t.ids, i < n → i ∈ kept) →
      kept.length ≤ fr →
      t.findSub k = some u →
      ∃ fr_u : ℕ, (t.compact n kept fr).1.findSub ((kept.filter (· < k)).length) =
        some (u.compact n kept fr_u).1
  | .node i L cs, u, fr, hnd, hsub, hfr, hu => by
    have hrank_lt : ∀ a ∈ kept, (kept.filter (· < a)).length < kept.length := fun a ha => by
      refine sublist_length_lt_of_ne List.filter_sublist fun heq => ?_
      have hmem : a ∈ kept.filter (· < a) := by rw [heq]; exact ha
      exact Nat.lt_irrefl a (of_decide_eq_true (List.mem_filter.1 hmem).2)
    have hrank_inj : ∀ a ∈ kept, ∀ b ∈ kept,
        (kept.filter (· < a)).length = (kept.filter (· < b)).length → a = b := by
      intro a ha b hb heq
      have hfs : ∀ (l : List ℕ) (x y : ℕ), x < y → (l.filter (· < x)).Sublist (l.filter (· < y)) := by
        intro l x y hxy; induction l with
        | nil => exact List.Sublist.refl _
        | cons z zs ih =>
          simp only [List.filter_cons]
          by_cases hzx : z < x
          · simp only [decide_eq_true hzx, decide_eq_true (lt_trans hzx hxy), ↓reduceIte]
            exact List.Sublist.cons_cons z ih
          · simp only [decide_eq_false hzx, Bool.false_eq_true, ↓reduceIte]
            by_cases hzy : z < y
            · simp only [decide_eq_true hzy, ↓reduceIte]; exact List.Sublist.cons z ih
            · simp only [decide_eq_false hzy, Bool.false_eq_true, ↓reduceIte]; exact ih
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have hlt' := sublist_length_lt_of_ne (hfs kept a b hlt) fun heq' => by
          have hm : a ∈ kept.filter (· < a) := heq' ▸ List.mem_filter.2 ⟨ha, decide_eq_true hlt⟩
          exact Nat.lt_irrefl a (of_decide_eq_true (List.mem_filter.1 hm).2)
        omega
      · rfl
      · exfalso
        have hlt' := sublist_length_lt_of_ne (hfs kept b a hgt) fun heq' => by
          have hm : b ∈ kept.filter (· < b) := heq' ▸ List.mem_filter.2 ⟨hb, decide_eq_true hgt⟩
          exact Nat.lt_irrefl b (of_decide_eq_true (List.mem_filter.1 hm).2)
        omega
    simp only [STree.findSub_eq] at hu
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hu; subst hi
      refine ⟨fr, ?_⟩
      simp only [STree.compact, hk, ↓reduceIte, STree.findSub_eq]
    · simp only [hi, ↓reduceIte] at hu
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨l₁, c, l₂, hce, hcu, hl₁⟩ := hu
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have hnd_cs : ((cs.flatMap STree.ids).filter (· < n)).Nodup := by
        simp only [STree.ids, STree.idsList_eq, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.1 hnd).2
        · exact hnd
      have hsub_cs : ∀ x ∈ cs.flatMap STree.ids, x < n → x ∈ kept :=
        fun x hx => hsub x (by simp only [STree.ids, STree.idsList_eq]; exact List.mem_cons_of_mem i hx)
      have hk_lt_kept : (kept.filter (· < k)).length < kept.length := hrank_lt k hkk
      have hroot_ne : (if i < n then (kept.filter (· < i)).length else fr) ≠ (kept.filter (· < k)).length := by
        by_cases hin : i < n
        · simp only [hin, ↓reduceIte]
          intro heq
          exact hi (hrank_inj i (hsub i (by simp [STree.ids]) hin) k hkk heq)
        · simp only [hin, ↓reduceIte]; omega
      -- Track `compact.go` across `l₁ ++ c :: l₂`
      have hgo_split : ∀ (xs : List STree) (f0 : ℕ),
          ((xs.flatMap STree.ids).filter (· < n)).Nodup →
          (∀ x ∈ xs.flatMap STree.ids, x < n → x ∈ kept) →
          kept.length ≤ f0 →
          (∀ x ∈ xs, x.findSub k = none) →
          ∃ f1 : ℕ, kept.length ≤ f1 ∧
            (∀ ys, (STree.compact.go n kept f0 (xs ++ ys)).1 =
              (STree.compact.go n kept f0 xs).1 ++ (STree.compact.go n kept f1 ys).1) ∧
            ((STree.compact.go n kept f0 xs).1).findSome? (STree.findSub (kept.filter (· < k)).length) = none := by
        intro xs
        induction xs with
        | nil => intro f0 _ _ hf0 _; exact ⟨f0, hf0, fun _ => rfl, rfl⟩
        | cons x rest ih =>
          intro f0 hnd' hsub' hf0 hxnone
          simp only [List.flatMap_cons, List.filter_append, List.nodup_append] at hnd'
          have hxc := STree.compact_goodIds n kept hkept_nd x f0 hnd'.1
            (fun a ha => hsub' a (List.mem_append_left _ ha)) hf0
          have hf1_ge : kept.length ≤ (x.compact n kept f0).2 := by omega
          obtain ⟨f2, hf2, happ, hnone⟩ := ih (x.compact n kept f0).2 hnd'.2.1
            (fun a ha => hsub' a (List.mem_append_right _ ha)) hf1_ge
            (fun y hy => hxnone y (List.mem_cons_of_mem x hy))
          refine ⟨f2, hf2, fun ys => by simp [STree.compact.go, happ ys], ?_⟩
          simp only [STree.compact.go, List.findSome?_cons]
          have hx_none : (x.compact n kept f0).1.findSub (kept.filter (· < k)).length = none := by
            by_contra hne
            obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
            have hmem := (STree.findSub_some_iff _ _).1 ⟨w, hw⟩
            rcases hxc.2.2 _ hmem with ⟨_, a, ha, han, heq⟩ | ⟨hge, _⟩
            · have hak := hsub' a (List.mem_append_left _ ha) han
              have := hrank_inj k hkk a hak heq
              subst this
              obtain ⟨u', hu'⟩ := (STree.findSub_some_iff k x).2 ha
              rw [hxnone x (List.mem_cons_self ..)] at hu'; cases hu'
            · omega
          rw [hx_none]; exact hnone
      have hf0_ge : kept.length ≤ (if i < n then fr else fr + 1) := by split_ifs <;> omega
      rw [hce, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
        List.nodup_append, List.nodup_append] at hnd_cs
      obtain ⟨f1, hf1, happ, hnone⟩ := hgo_split l₁ (if i < n then fr else fr + 1)
        hnd_cs.1 (fun a ha => hsub_cs a (by rw [hce, List.flatMap_append]; exact List.mem_append_left _ ha))
        hf0_ge hl₁
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      obtain ⟨fr_u, hih⟩ := STree.findSub_compact n k kept hkept_nd hk hkk c u f1
        hnd_cs.2.1.1 (fun a ha => hsub_cs a (by rw [hce, List.flatMap_append, List.flatMap_cons]; exact List.mem_append_right _ (List.mem_append_left _ ha)))
        hf1 hcu
      refine ⟨fr_u, ?_⟩
      by_cases hin : i < n <;> simp only [STree.compact, hin, ↓reduceIte, STree.findSub_eq]
      · simp only [hin, ↓reduceIte] at hroot_ne happ hnone
        simp only [hroot_ne, ↓reduceIte]
        rw [hce, happ (c :: l₂), List.findSome?_append, hnone]
        simp [STree.compact.go, hih]
      · simp only [hin, ↓reduceIte] at hroot_ne happ hnone
        simp only [hroot_ne, ↓reduceIte]
        rw [hce, happ (c :: l₂), List.findSome?_append, hnone]
        simp [STree.compact.go, hih]
termination_by t _ _ _ _ _ _ => sizeOf t

/-! ### Monotone IDs (`parent.id < child.id`) and One-Step Semantics -/

/-- Every node's ID is strictly smaller than all of its children's IDs. -/
@[simp] def STree.MonoIds : STree → Prop
  | .node id _ cs => (∀ c ∈ cs, id < c.id) ∧ ∀ c ∈ cs, c.MonoIds

theorem STree.monoIds_findSub (k : ℕ) :
    ∀ (t u : STree), t.MonoIds → t.findSub k = some u → u.MonoIds
  | .node i L cs, u, hm, hu => by
    simp only [STree.MonoIds] at hm
    simp only [STree.findSub_eq] at hu
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hi; subst hu; simp only [STree.MonoIds]; exact hm
    · simp only [hi, ↓reduceIte] at hu
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨_, c, _, hce, hcu, _⟩ := hu
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      exact STree.monoIds_findSub k c u (hm.2 c hcmem) hcu
termination_by t _ _ _ => sizeOf t

theorem STree.macroSpawn_id {α : Type} (W : NBW α) (a : α) :
    ∀ t : STree, (t.macroSpawn W a).id = t.id
  | .node _ _ _ => by simp [STree.macroSpawn, STree.id]

theorem STree.monoIds_macroSpawn {α : Type} (W : NBW α) (a : α) :
    ∀ t : STree, t.MonoIds → (∀ i ∈ t.ids, i < W.size) → (t.macroSpawn W a).MonoIds
  | .node id L cs, hm, hlt => by
    simp only [STree.MonoIds] at hm
    simp only [STree.ids, STree.idsList_eq, List.mem_cons, forall_eq_or_imp] at hlt
    have hid_lt : id < W.size := hlt.1
    have hcs_lt : ∀ c ∈ cs, ∀ i ∈ c.ids, i < W.size := fun c hc i hi =>
      hlt.2 i (List.mem_flatMap.2 ⟨c, hc, hi⟩)
    simp only [STree.macroSpawn, STree.macroSpawnList_eq, STree.MonoIds]
    by_cases hemp : sIsEmpty (sAcc W (sPost W L a)) = true
    · simp only [hemp, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro c' hc'; rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
        rw [STree.macroSpawn_id]; exact hm.1 c hc
      · intro c' hc'; rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
        exact STree.monoIds_macroSpawn W a c (hm.2 c hc) (hcs_lt c hc)
    · have hempf := Bool.eq_false_iff.2 hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro c' hc'
        rw [List.mem_append, List.mem_map, List.mem_singleton] at hc'
        rcases hc' with ⟨c, hc, rfl⟩ | rfl
        · rw [STree.macroSpawn_id]; exact hm.1 c hc
        · exact hid_lt
      · intro c' hc'
        rw [List.mem_append, List.mem_map, List.mem_singleton] at hc'
        rcases hc' with ⟨c, hc, rfl⟩ | rfl
        · exact STree.monoIds_macroSpawn W a c (hm.2 c hc) (hcs_lt c hc)
        · simp [STree.MonoIds]

theorem STree.horizMergeAux_id (n : ℕ) (mask : StateSet) :
    ∀ t : STree, (t.horizMergeAux n mask).id = t.id
  | .node _ _ _ => rfl

theorem STree.monoIds_horizMergeAux (n : ℕ) :
    ∀ (t : STree) (mask : StateSet), t.MonoIds → (t.horizMergeAux n mask).MonoIds
  | .node id L cs, mask, hm => by
    simp only [STree.MonoIds] at hm
    have hgo : ∀ (xs : List STree) (seen : StateSet),
        (∀ c ∈ xs, id < c.id ∧ c.MonoIds) →
        (∀ c ∈ xs, ∀ m, (c.horizMergeAux n m).MonoIds) →
        (∀ c' ∈ STree.horizMergeAux.go n mask seen xs, id < c'.id ∧ c'.MonoIds) := by
      intro xs
      induction xs with
      | nil => intro _ _ _; simp [STree.horizMergeAux.go]
      | cons c rest ih =>
        intro seen h1 hrec c' hc'
        simp only [STree.horizMergeAux.go, List.mem_cons] at hc'
        rcases hc' with rfl | hrest
        · exact ⟨STree.horizMergeAux_id n _ c ▸ (h1 c (List.mem_cons_self ..)).1,
            hrec c (List.mem_cons_self ..) _⟩
        · exact ih (sUnion seen c.label)
            (fun x hx => h1 x (List.mem_cons_of_mem c hx))
            (fun x hx => hrec x (List.mem_cons_of_mem c hx)) c' hrest
    simp only [STree.horizMergeAux, STree.MonoIds]
    have hres := hgo cs (sEmpty n) (fun c hc => ⟨hm.1 c hc, hm.2 c hc⟩)
      (fun c hc m => STree.monoIds_horizMergeAux n c m (hm.2 c hc))
    exact ⟨fun c' hc' => (hres c' hc').1, fun c' hc' => (hres c' hc').2⟩

theorem STree.pruneEmpty_id : ∀ (t t' : STree), t.pruneEmpty = some t' → t'.id = t.id
  | .node _ L _, t', h => by
    by_cases hemp : sIsEmpty L = true
    · simp [STree.pruneEmpty, hemp] at h
    · have hempf := Bool.eq_false_iff.2 hemp
      simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; rfl

theorem STree.monoIds_pruneEmpty :
    ∀ (t t' : STree), t.MonoIds → t.pruneEmpty = some t' → t'.MonoIds
  | .node id L cs, t', hm, hpr => by
    simp only [STree.MonoIds] at hm
    by_cases hemp : sIsEmpty L = true
    · simp [STree.pruneEmpty, hemp] at hpr
    · have hempf := Bool.eq_false_iff.2 hemp
      simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpr
      subst hpr
      simp only [STree.MonoIds, STree.pruneEmptyList_eq]
      refine ⟨?_, ?_⟩
      · intro c' hc'; rw [List.mem_filterMap] at hc'; obtain ⟨c, hc, hcp⟩ := hc'
        rw [STree.pruneEmpty_id c c' hcp]; exact hm.1 c hc
      · intro c' hc'; rw [List.mem_filterMap] at hc'; obtain ⟨c, hc, hcp⟩ := hc'
        exact STree.monoIds_pruneEmpty c c' (hm.2 c hc) hcp

theorem STree.vertMerge_id (n : ℕ) : ∀ t : STree, (t.vertMerge n).1.id = t.id
  | .node id L cs => by
    simp only [STree.vertMerge]
    by_cases hsub : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = true
    · simp [hsub, STree.id]
    · simp [Bool.eq_false_iff.2 hsub, STree.id]

theorem STree.monoIds_vertMerge (n : ℕ) :
    ∀ t : STree, t.MonoIds → (t.vertMerge n).1.MonoIds
  | .node id L cs, hm => by
    simp only [STree.MonoIds] at hm
    simp only [STree.vertMerge]
    by_cases hsub : sSub L (cs.foldl (fun acc c => sUnion acc c.label) (sEmpty n)) = true
    · simp [hsub, STree.MonoIds]
    · simp only [Bool.eq_false_iff.2 hsub, Bool.false_eq_true, ↓reduceIte, STree.MonoIds,
        (STree.vertMerge_go_greens n cs).1]
      refine ⟨?_, ?_⟩
      · intro c' hc'; rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
        rw [STree.vertMerge_id]; exact hm.1 c hc
      · intro c' hc'; rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
        exact STree.monoIds_vertMerge n c (hm.2 c hc)

theorem STree.compact_id (n : ℕ) (kept : List ℕ) (f0 : ℕ) :
    ∀ c : STree, (c.compact n kept f0).1.id = if c.id < n then (kept.filter (· < c.id)).length else f0
  | .node ci _ _ => by
    by_cases h : ci < n <;> simp only [STree.compact, STree.id, h, ↓reduceIte] <;> rfl

theorem STree.compact_fr_ge (n : ℕ) (kept : List ℕ) :
    ∀ (c : STree) (f0 : ℕ), f0 ≤ (c.compact n kept f0).2
  | .node ci cL ccs, f0 => by
    have hgo_ge : ∀ (xs : List STree) (f1 : ℕ),
        (∀ x ∈ xs, ∀ f2, f2 ≤ (x.compact n kept f2).2) →
        f1 ≤ (STree.compact.go n kept f1 xs).2 := by
      intro xs; induction xs with
      | nil => intro _ _; exact le_rfl
      | cons x rest ih =>
        intro f1 hrec; simp only [STree.compact.go]
        exact le_trans (hrec x (List.mem_cons_self ..) f1)
          (ih _ (fun y hy => hrec y (List.mem_cons_of_mem x hy)))
    simp only [STree.compact]
    by_cases hci : ci < n
    · simp only [hci, ↓reduceIte]
      exact hgo_ge ccs f0 fun x _ f2 => STree.compact_fr_ge n kept x f2
    · simp only [hci, ↓reduceIte]
      exact le_trans (Nat.le_succ f0) (hgo_ge ccs (f0 + 1) fun x _ f2 => STree.compact_fr_ge n kept x f2)

theorem STree.monoIds_compact (n : ℕ) (kept : List ℕ) :
    ∀ (t : STree) (fr : ℕ), t.MonoIds →
      (∀ i ∈ t.ids, i < n → i ∈ kept) → kept.length ≤ fr →
      (t.compact n kept fr).1.MonoIds
  | .node id L cs, fr, hm, hsub, hfr => by
    simp only [STree.MonoIds] at hm
    simp only [STree.ids] at hsub
    have hrank_lt_kept : ∀ a ∈ kept, (kept.filter (· < a)).length < kept.length := fun a ha => by
      refine sublist_length_lt_of_ne List.filter_sublist fun heq => ?_
      have hmem : a ∈ kept.filter (· < a) := by rw [heq]; exact ha
      exact Nat.lt_irrefl a (of_decide_eq_true (List.mem_filter.1 hmem).2)
    have hrank_mono : ∀ a ∈ kept, ∀ b ∈ kept, a < b →
        (kept.filter (· < a)).length < (kept.filter (· < b)).length := by
      intro a ha b hb hab
      have hfs : ∀ (l : List ℕ), (l.filter (· < a)).Sublist (l.filter (· < b)) := by
        intro l; induction l with
        | nil => exact List.Sublist.refl _
        | cons z zs ih =>
          simp only [List.filter_cons]
          by_cases hza : z < a
          · simp only [decide_eq_true hza, decide_eq_true (lt_trans hza hab), ↓reduceIte]
            exact List.Sublist.cons_cons z ih
          · simp only [decide_eq_false hza, Bool.false_eq_true, ↓reduceIte]
            by_cases hzb : z < b
            · simp only [decide_eq_true hzb, ↓reduceIte]; exact List.Sublist.cons z ih
            · simp only [decide_eq_false hzb, Bool.false_eq_true, ↓reduceIte]; exact ih
      refine sublist_length_lt_of_ne (hfs kept) fun heq => ?_
      have hmem : a ∈ kept.filter (· < a) := heq ▸ List.mem_filter.2 ⟨ha, decide_eq_true hab⟩
      exact Nat.lt_irrefl a (of_decide_eq_true (List.mem_filter.1 hmem).2)
    have hgo : ∀ (xs : List STree) (f0 : ℕ),
        (∀ c ∈ xs, id < c.id ∧ c.MonoIds) →
        (∀ c ∈ xs, ∀ f1, kept.length ≤ f1 → (c.compact n kept f1).1.MonoIds) →
        (∀ i ∈ xs.flatMap STree.ids, i < n → i ∈ kept) →
        kept.length ≤ f0 →
        (if id < n then True else fr < f0) →
        ∀ c' ∈ (STree.compact.go n kept f0 xs).1,
          (if id < n then (kept.filter (· < id)).length else fr) < c'.id ∧ c'.MonoIds := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ _; simp [STree.compact.go]
      | cons c rest ih =>
        intro f0 h1 hrec hsub' hf0 hfr_lt c' hc'
        simp only [STree.compact.go, List.mem_cons] at hc'
        have hc1 := h1 c (List.mem_cons_self ..)
        rcases hc' with rfl | hrest
        · refine ⟨?_, hrec c (List.mem_cons_self ..) f0 hf0⟩
          rw [STree.compact_id]
          by_cases hid : id < n
          · simp only [hid, ↓reduceIte]
            by_cases hcid : c.id < n
            · simp only [hcid, ↓reduceIte]
              exact hrank_mono id (hsub id (List.mem_cons_self ..) hid) c.id
                (hsub' c.id (List.mem_flatMap.2 ⟨c, List.mem_cons_self .., c.id_mem_ids⟩) hcid) hc1.1
            · simp only [hcid, ↓reduceIte]
              exact lt_of_lt_of_le (hrank_lt_kept id (hsub id (List.mem_cons_self ..) hid)) hf0
          · simp only [hid, ↓reduceIte] at hfr_lt ⊢
            have hcn : ¬ c.id < n := by omega
            simp only [hcn, ↓reduceIte]
            exact hfr_lt
        · exact ih (c.compact n kept f0).2
            (fun x hx => h1 x (List.mem_cons_of_mem c hx))
            (fun x hx => hrec x (List.mem_cons_of_mem c hx))
            (fun i hi => hsub' i (by simp only [List.flatMap_cons]; exact List.mem_append_right _ hi))
            (le_trans hf0 (STree.compact_fr_ge n kept c f0))
            (by
              split_ifs at hfr_lt ⊢
              exact lt_of_lt_of_le hfr_lt (STree.compact_fr_ge n kept c f0))
            c' hrest
    by_cases hid : id < n <;> simp only [STree.compact, hid, ↓reduceIte, STree.MonoIds]
    · have hres := hgo cs fr (fun c hc => ⟨hm.1 c hc, hm.2 c hc⟩)
        (fun c hc f1 hf1 => STree.monoIds_compact n kept c f1 (hm.2 c hc)
          (fun i hi => hsub i (by simp only [STree.ids, STree.idsList_eq]; exact List.mem_cons_of_mem id (List.mem_flatMap.2 ⟨c, hc, hi⟩))) hf1)
        (fun i hi => hsub i (by simp only [STree.ids, STree.idsList_eq]; exact List.mem_cons_of_mem id hi)) hfr (by simp [hid])
      simp only [hid, ↓reduceIte] at hres
      exact ⟨fun c' hc' => (hres c' hc').1, fun c' hc' => (hres c' hc').2⟩
    · have hres := hgo cs (fr + 1) (fun c hc => ⟨hm.1 c hc, hm.2 c hc⟩)
        (fun c hc f1 hf1 => STree.monoIds_compact n kept c f1 (hm.2 c hc)
          (fun i hi => hsub i (by simp only [STree.ids, STree.idsList_eq]; exact List.mem_cons_of_mem id (List.mem_flatMap.2 ⟨c, hc, hi⟩))) hf1)
        (fun i hi => hsub i (by simp only [STree.ids, STree.idsList_eq]; exact List.mem_cons_of_mem id hi)) (by omega) (by simp [hid])
      simp only [hid, ↓reduceIte] at hres
      exact ⟨fun c' hc' => (hres c' hc').1, fun c' hc' => (hres c' hc').2⟩

/-- `MonoIds` is preserved along any run of `pitermanGenDPW W`! -/
theorem piterman_run_wf_mono {α : Type} (W : NBW α) (w : ℕ → α) (t : ℕ) :
    StateWF W.size ((pitermanGenDPW W).run w t) ∧
    ∀ tr, ((pitermanGenDPW W).run w t).1 = some tr → tr.MonoIds ∧ tr.id = 0 := by
  induction t with
  | zero =>
    refine ⟨piterman_stateWF_init W, fun tr htr => ?_⟩
    simp only [GenDPW.run, pitermanGenDPW] at htr
    by_cases hemp : sIsEmpty (sOfList W.size W.init) = true
    · simp [hemp] at htr
    · have hempf := Bool.eq_false_iff.2 hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htr
      subst htr; simp [STree.MonoIds, STree.id]
  | succ t ih =>
    refine ⟨piterman_stateWF_step W _ (w t) ih.1, fun tr' htr' => ?_⟩
    change (pitermanStep W ((pitermanGenDPW W).run w t).1 (w t)).1 = some tr' at htr'
    cases hprev : ((pitermanGenDPW W).run w t).1 with
    | none => simp [hprev, pitermanStep] at htr'
    | some tr =>
      obtain ⟨hval, hgood⟩ := ih.1.1 tr hprev
      obtain ⟨hmono, hrid⟩ := ih.2 tr hprev
      rw [hprev] at htr'
      simp only [pitermanStep] at htr'
      set t1 := tr.macroSpawn W (w t)
      set t2 := t1.horizMerge W.size
      cases hpr : t2.pruneEmpty with
      | none => simp [hpr] at htr'
      | some t3 =>
        simp only [hpr, Option.some.injEq] at htr'
        subst htr'
        have hlt_tr : ∀ i ∈ tr.ids, i < W.size := fun i hi =>
          lt_of_lt_of_le (hgood.2 i hi) (tr.nodeCount_le W.size hval)
        have hm1 : t1.MonoIds := STree.monoIds_macroSpawn W (w t) tr hmono hlt_tr
        have hm2 : t2.MonoIds := STree.monoIds_horizMergeAux W.size t1 (sEmpty W.size) hm1
        have hm3 : t3.MonoIds := STree.monoIds_pruneEmpty t2 t3 hm2 hpr
        set t4 := (t3.vertMerge W.size).1
        have hm4 : t4.MonoIds := STree.monoIds_vertMerge W.size t3 hm3
        set kept := t4.ids.filter (· < W.size)
        have hmono5 := STree.monoIds_compact W.size kept t4 kept.length hm4
          (fun i hi hin => List.mem_filter.2 ⟨hi, decide_eq_true hin⟩) le_rfl
        have hr4 : t4.id = 0 := by
          rw [STree.vertMerge_id, STree.pruneEmpty_id t2 t3 hpr]
          simp only [t2, STree.horizMerge, STree.horizMergeAux_id, t1, STree.macroSpawn_id, hrid]
        have hr5 : (t4.compact W.size kept kept.length).1.id = 0 := by
          rw [STree.compact_id, hr4]
          have hpos : 0 < W.size := lt_of_le_of_lt (Nat.zero_le _) (hlt_tr tr.id tr.id_mem_ids)
          simp [hpos]
        exact ⟨hmono5, hr5⟩

/-! ### Root Preservation and Node-Level One-Step Semantics -/

/-- Any node in a `Valid n` tree has its label contained in the root's label. -/
theorem STree.findSub_label_sub (n k : ℕ) :
    ∀ (t u : STree), t.Valid n → t.findSub k = some u →
      ∀ q < n, sMem u.label q = true → sMem t.label q = true
  | .node i L cs, u, hv, hu, q, hq, hqu => by
    simp only [STree.Valid] at hv
    simp only [STree.findSub_eq] at hu
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hu
      subst hu; exact hqu
    · simp only [hi, ↓reduceIte] at hu
      rw [List.findSome?_eq_some_iff] at hu
      obtain ⟨_, c, _, hce, hcu, _⟩ := hu
      have hcmem : c ∈ cs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf c < sizeOf (STree.node i L cs) := by
        have := List.sizeOf_lt_of_mem hcmem; simp; omega
      exact hv.2.2.2.1 c hcmem q hq (STree.findSub_label_sub n k c u (hv.2.2.1 c hcmem) hcu q hq hqu)
termination_by t _ _ _ _ _ _ => sizeOf t

/-- Root label after `pitermanStep` is ALWAYS `sPost W tr.label a` (if nonempty). -/
theorem pitermanStep_root {α : Type} (W : NBW α) (tr : STree) (a : α)
    (hval : tr.Valid W.size) (hgood : tr.GoodIds) (hrid : tr.id = 0)
    (q₀ q₁ : Fin W.size) (hq₀ : sMem tr.label q₀.val = true) (htr : q₁ ∈ W.trans q₀ a) :
    ∃ tr' p', pitermanStep W (some tr) a = (some tr', p') ∧
      tr'.label = sPost W tr.label a ∧ sMem tr'.label q₁.val = true ∧ 1 < p' := by
  set t1 := tr.macroSpawn W a
  set t2 := t1.horizMerge W.size
  have ht2_lab : t2.label = sPost W tr.label a := by
    have hdiff : sDiff (sPost W tr.label a) (sEmpty W.size) = sPost W tr.label a := by
      refine List.ext_getElem (by simp) fun q hq1 hq2 => ?_
      have hqn : q < W.size := by simpa using hq2
      rw [← sMem_eq_getElem hq1, ← sMem_eq_getElem hq2,
        sMem_sDiff (length_sPost W tr.label a) (length_sEmpty W.size) hqn, sMem_sEmpty]
      simp
    simp only [t2, STree.horizMerge, STree.horizMergeAux_label, t1, STree.macroSpawn_label, hdiff]
  have hq₁ : sMem t2.label q₁.val = true := by
    rw [ht2_lab]; exact (sMem_sPost W tr.label a q₁).2 ⟨q₀, hq₀, htr⟩
  have hne : sIsEmpty t2.label = false := by
    rw [Bool.eq_false_iff]
    intro hemp
    have hlen : t2.label.length = W.size := ht2_lab ▸ length_sPost W tr.label a
    have := (sIsEmpty_iff hlen).1 hemp q₁.val q₁.isLt
    rw [hq₁] at this; cases this
  have hpr : ∃ t3, t2.pruneEmpty = some t3 := by
    cases ht2 : t2 with
    | node i L cs =>
      simp only [ht2, STree.label] at hne
      exact ⟨.node i L (cs.filterMap STree.pruneEmpty), by simp [STree.pruneEmpty, hne]⟩
  obtain ⟨t3, ht3⟩ := hpr
  simp only [pitermanStep, t1, t2, ht3]
  set t4 := (t3.vertMerge W.size).1
  set kept := t4.ids.filter (· < W.size)
  set t5 := (t4.compact W.size kept kept.length).1
  refine ⟨t5, _, rfl, ?_, ?_, ?_⟩
  · rw [STree.compact_label, STree.vertMerge_label, STree.pruneEmpty_label t2 t3 ht3, ht2_lab]
  · rw [STree.compact_label, STree.vertMerge_label, STree.pruneEmpty_label t2 t3 ht3]; exact hq₁
  · -- Show `0 ∈ kept`, so `f ≥ 1`, hence `2 * f + 1 ≥ 3 > 1` and `2 * e + 2 ≥ 2 > 1`!
    have hr4 : t4.id = 0 := by
      rw [STree.vertMerge_id, STree.pruneEmpty_id t2 t3 ht3]
      simp only [t2, STree.horizMerge, STree.horizMergeAux_id, t1, STree.macroSpawn_id, hrid]
    have h0kept : 0 ∈ kept :=
      List.mem_filter.2 ⟨hr4 ▸ t4.id_mem_ids, decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.isLt)⟩
    have hf_pos : 0 < ((List.range tr.nodeCount).filter fun i => decide (i ∉ kept)).foldl min W.size := by
      rw [lt_foldl_min_iff]
      refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.isLt, fun x hx => ?_⟩
      rw [List.mem_filter] at hx
      have hxne : x ≠ 0 := fun h0 => of_decide_eq_true hx.2 (h0 ▸ h0kept)
      omega
    exact lt_min (by omega) (by omega)

/-- Helper on `horizMergeAux.go`: leftmost-child capture!
    If `q ∈ c_j.label` and `q ∉ mask`, then `q` appears in `(go ... cs)[j'].label` for some `j' ≤ j`! -/
theorem horizMergeAux_go_capture (n : ℕ) (mask : StateSet) (hmask : mask.length = n) :
    ∀ (xs : List STree) (seen : StateSet) (hseen : seen.length = n)
      (hxs : ∀ c ∈ xs, c.label.length = n) (q : ℕ) (hq : q < n),
      sMem mask q = false → sMem seen q = false →
      ∀ (j : ℕ) (hj : j < xs.length), sMem xs[j].label q = true →
      ∃ (j' : ℕ) (hj' : j' < (STree.horizMergeAux.go n mask seen xs).length),
        j' ≤ j ∧ sMem (STree.horizMergeAux.go n mask seen xs)[j'].label q = true := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ j hj; simp at hj
  | cons c rest ih =>
    intro seen hseen hxs q hq hqm hqs j hj hqj
    have hcL := hxs c (List.mem_cons_self ..)
    by_cases hqc : sMem c.label q = true
    · refine ⟨0, by simp [STree.horizMergeAux.go], Nat.zero_le j, ?_⟩
      simp only [STree.horizMergeAux.go, List.getElem_cons_zero, STree.horizMergeAux_label]
      rw [sMem_sDiff hcL (by simp [hmask, hseen]) hq, sMem_sUnion hmask hseen hq, hqc, hqm, hqs]
      rfl
    · have hqcf : sMem c.label q = false := Bool.eq_false_iff.2 hqc
      cases j with
      | zero => simp [hqcf] at hqj
      | succ j =>
        have hseen' : sMem (sUnion seen c.label) q = false := by
          rw [sMem_sUnion hseen hcL hq, hqs, hqcf]; rfl
        obtain ⟨j', hj', hle, hmem⟩ := ih (sUnion seen c.label) (by simp [hseen, hcL])
          (fun x hx => hxs x (List.mem_cons_of_mem c hx)) q hq hqm hseen' j
          (Nat.lt_of_succ_lt_succ hj) (by simpa using hqj)
        exact ⟨j' + 1, by simp [STree.horizMergeAux.go, hj'], Nat.succ_le_succ hle, by simpa [STree.horizMergeAux.go] using hmem⟩

/-- Helper on `horizMergeAux.go`: length, IDs, and label subset for each element! -/
theorem horizMergeAux_go_getElem (n : ℕ) (mask : StateSet) (hmask : mask.length = n) :
    ∀ (xs : List STree) (seen : StateSet) (hseen : seen.length = n)
      (hxs : ∀ c ∈ xs, c.label.length = n),
      let res := STree.horizMergeAux.go n mask seen xs
      res.length = xs.length ∧
      ∀ (j : ℕ) (hj : j < xs.length) (hj' : j < res.length),
        res[j].id = xs[j].id ∧
        ∀ q < n, sMem res[j].label q = true → sMem xs[j].label q = true := by
  intro xs
  induction xs with
  | nil => intro _ _ _; simp [STree.horizMergeAux.go]
  | cons c rest ih =>
    intro seen hseen hxs
    have hcL := hxs c (List.mem_cons_self ..)
    have htail := ih (sUnion seen c.label) (by simp [hseen, hcL])
      (fun x hx => hxs x (List.mem_cons_of_mem c hx))
    simp only [STree.horizMergeAux.go]
    refine ⟨by simp [htail.1], fun j hj hj' => ?_⟩
    cases j with
    | zero =>
      refine ⟨STree.horizMergeAux_id n _ c, fun q hq hqm => ?_⟩
      simp only [List.getElem_cons_zero, STree.horizMergeAux_label] at hqm
      rw [sMem_sDiff hcL (by simp [hmask, hseen]) hq] at hqm
      exact (Eq.mp (Bool.and_eq_true _ _) hqm).1
    | succ j =>
      exact htail.2 j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')

/-- Helper on `filterMap`: if `xs[j]` maps to `some y`, then `y` appears at some `j' ≤ j` in
    `xs.filterMap f`, and if `j' = j` then `xs.filterMap f [j] = y`! -/
theorem filterMap_getElem_le {α β : Type*} (f : α → Option β) :
    ∀ (xs : List α) (j : ℕ) (hj : j < xs.length) (y : β), f xs[j] = some y →
      ∃ (j' : ℕ) (hj' : j' < (xs.filterMap f).length), j' ≤ j ∧ (xs.filterMap f)[j'] = y := by
  intro xs
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x rest ih =>
    intro j hj y hy
    cases hx : f x with
    | none =>
      cases j with
      | zero => simp [hx] at hy
      | succ j =>
        obtain ⟨j', hj', hle, heq⟩ := ih j (Nat.lt_of_succ_lt_succ hj) y (by simpa using hy)
        exact ⟨j', by simp [List.filterMap_cons_none hx, hj'], by omega, by simpa [List.filterMap_cons_none hx] using heq⟩
    | some x' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, hx, Option.some.injEq] at hy
        exact ⟨0, by simp [List.filterMap_cons_some hx], le_rfl, by simp [List.filterMap_cons_some hx, hy]⟩
      | succ j =>
        obtain ⟨j', hj', hle, heq⟩ := ih j (Nat.lt_of_succ_lt_succ hj) y (by simpa using hy)
        exact ⟨j' + 1, by simp [List.filterMap_cons_some hx, hj'], Nat.succ_le_succ hle,
          by simpa [List.filterMap_cons_some hx] using heq⟩

/-- Helper on `compact.go`: length, label preservation, and ID formula for each child! -/
theorem compact_go_getElem (n : ℕ) (kept : List ℕ) :
    ∀ (xs : List STree) (f0 : ℕ),
      let res := (STree.compact.go n kept f0 xs).1
      res.length = xs.length ∧
      ∀ (j : ℕ) (hj : j < xs.length) (hj' : j < res.length),
        res[j].label = xs[j].label ∧
        (xs[j].id < n → res[j].id = (kept.filter (· < xs[j].id)).length) := by
  intro xs
  induction xs with
  | nil => intro _; simp [STree.compact.go]
  | cons c rest ih =>
    intro f0
    have htail := ih (c.compact n kept f0).2
    simp only [STree.compact.go]
    refine ⟨by simp [htail.1], fun j hj hj' => ?_⟩
    cases j with
    | zero =>
      refine ⟨STree.compact_label n kept f0 c, fun hlt => ?_⟩
      simp only [List.getElem_cons_zero] at hlt ⊢
      simp only [STree.compact_id, hlt, ↓reduceIte]
    | succ j =>
      exact htail.2 j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')

theorem STree.findSub_ids_sublist (k : ℕ) :
    ∀ (t x : STree), t.findSub k = some x → x.ids.Sublist t.ids
  | .node ti tL tcs, x, hx => by
    simp only [STree.findSub_eq] at hx
    by_cases hti : ti = k
    · simp only [hti, ↓reduceIte, Option.some.injEq] at hx; subst hti; subst hx; exact List.Sublist.refl _
    · simp only [hti, ↓reduceIte] at hx
      rw [List.findSome?_eq_some_iff] at hx
      obtain ⟨l₁, y, l₂, hce, hyx, _⟩ := hx
      have hymem : y ∈ tcs := hce ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have _hsz : sizeOf y < sizeOf (STree.node ti tL tcs) := by
        have := List.sizeOf_lt_of_mem hymem; simp; omega
      have hsub1 := STree.findSub_ids_sublist k y x hyx
      simp only [STree.ids, STree.idsList_eq, STree.pruneEmptyList_eq]
      refine List.Sublist.cons ti ?_
      rw [hce, List.flatMap_append, List.flatMap_cons]
      exact hsub1.trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
termination_by t _ _ => sizeOf t

theorem STree.compact_children_getElem (n : ℕ) (kept : List ℕ) (fr : ℕ) :
    ∀ (t : STree) (j : ℕ) (hj : j < t.children.length) (hj' : j < (t.compact n kept fr).1.children.length),
      (t.compact n kept fr).1.children[j].label = t.children[j].label ∧
      (t.children[j].id < n → (t.compact n kept fr).1.children[j].id = (kept.filter (· < t.children[j].id)).length)
  | .node ti tL tcs, j, hj, hj' => by
    simp only [STree.compact, STree.children] at hj hj' ⊢
    by_cases hlt : ti < n <;> simp only [hlt, ↓reduceIte] at hj' ⊢
    · exact (compact_go_getElem n kept tcs fr).2 j hj hj'
    · exact (compact_go_getElem n kept tcs (fr + 1)).2 j hj hj'

theorem STree.macroSpawn_children_len_ge {α : Type} (W : NBW α) (a : α) :
    ∀ t : STree, t.children.length ≤ (t.macroSpawn W a).children.length
  | .node _ _ cs => by
    simp only [STree.macroSpawn, STree.children]
    split_ifs <;> simp

theorem STree.macroSpawn_children_getElem_label {α : Type} (W : NBW α) (a : α) :
    ∀ (t : STree) (j : ℕ) (hj : j < t.children.length) (hj1 : j < (t.macroSpawn W a).children.length),
      (t.macroSpawn W a).children[j].label = sPost W t.children[j].label a
  | .node _ _ cs, j, hj, hj1 => by
    simp only [STree.macroSpawn, STree.children] at hj hj1 ⊢
    split_ifs at hj1 ⊢
    · simp [STree.macroSpawn_label]
    · rw [List.getElem_append_left (by simp [hj])]; simp [STree.macroSpawn_label]

theorem STree.macroSpawn_children_getElem_id {α : Type} (W : NBW α) (a : α) :
    ∀ (t : STree) (j : ℕ) (hj : j < t.children.length) (hj1 : j < (t.macroSpawn W a).children.length),
      (t.macroSpawn W a).children[j].id = t.children[j].id
  | .node _ _ cs, j, hj, hj1 => by
    simp only [STree.macroSpawn, STree.children] at hj hj1 ⊢
    split_ifs at hj1 ⊢
    · simp [STree.macroSpawn_id]
    · rw [List.getElem_append_left (by simp [hj])]; simp [STree.macroSpawn_id]

/-- **Master One-Step Lemma for Piterman's Construction**:
    When `pitermanStep W (some tr) a = (some tr', p')` with `2 * k + 1 < p'` (so no node `≤ k` was
    deleted), node `k` survives with the EXACT SAME ID `k`, and we get complete control over its
    label, its children's labels, green events (`p' = 2 * k + 2`), and non-green child tracking! -/
theorem pitermanStep_node_preserved {α : Type} (W : NBW α) (tr tr' : STree) (a : α) (p' k : ℕ)
    (hval : tr.Valid W.size) (hgood : tr.GoodIds)
    (hstep : pitermanStep W (some tr) a = (some tr', p'))
    (hk_lt : k < tr.nodeCount) (hp_gt : 2 * k + 1 < p') :
    ∃ u u' : STree,
      tr.findSub k = some u ∧ tr'.findSub k = some u' ∧
      -- (a) Every state in `u'.label` comes from `u.label` via `a`
      (∀ q : Fin W.size, sMem u'.label q.val = true →
        ∃ q₀ : Fin W.size, sMem u.label q₀.val = true ∧ q ∈ W.trans q₀ a) ∧
      -- (b) Every state in any child of `u'` comes either from a spawn (in `F`) or from a child of `u`
      (∀ c' ∈ u'.children, ∀ q : Fin W.size, sMem c'.label q.val = true →
        (W.acc q = true ∧ ∃ q₀ : Fin W.size, sMem u.label q₀.val = true ∧ q ∈ W.trans q₀ a) ∨
        (∃ c ∈ u.children, ∃ q₀ : Fin W.size, sMem c.label q₀.val = true ∧ q ∈ W.trans q₀ a)) ∧
      -- (c) If `p' = 2 * k + 2` (node `k` went GREEN!), then `u'.children = []` and every state in
      --     `u'.label` came from a spawn or from a child of `u`!
      (p' = 2 * k + 2 → u'.children = [] ∧
        ∀ q : Fin W.size, sMem u'.label q.val = true →
          (W.acc q = true ∧ ∃ q₀ : Fin W.size, sMem u.label q₀.val = true ∧ q ∈ W.trans q₀ a) ∨
          (∃ c ∈ u.children, ∃ q₀ : Fin W.size, sMem c.label q₀.val = true ∧ q ∈ W.trans q₀ a)) ∧
      -- (d) If `2 * k + 2 < p'` (node `k` did NOT go green!), then:
      (2 * k + 2 < p' →
        -- (d1) Any accepting state in `u'.label` enters some child of `u'`
        (∀ q' : Fin W.size, sMem u'.label q'.val = true → W.acc q' = true →
          ∃ (j : ℕ) (hj : j < u'.children.length), sMem u'.children[j].label q'.val = true) ∧
        -- (d2) Any state in `u'.label` reachable from `u.children[j]` enters `u'.children[j']` for
        --      some `j' ≤ j`; if `j' = j`, its ID is non-increasing, and if its ID stays equal
        --      then no node `≤ its ID` was deleted (`∀ m ≤ u.children[j].id, m ∈ kept`, so `2 * c.id + 1 < 2 * f + 1`)!
        (∀ (j : ℕ) (hj : j < u.children.length) (q₀ q' : Fin W.size),
          sMem u.children[j].label q₀.val = true → q' ∈ W.trans q₀ a →
          sMem u'.label q'.val = true →
          ∃ (j' : ℕ) (hj' : j' < u'.children.length), j' ≤ j ∧
            sMem u'.children[j'].label q'.val = true ∧
            (j' = j → u'.children[j'].id ≤ u.children[j].id ∧
              (u'.children[j'].id = u.children[j].id → p' % 2 = 1 → 2 * u.children[j].id + 1 < p')))) := by
  simp only [pitermanStep] at hstep
  set t1 := tr.macroSpawn W a
  set t2 := t1.horizMerge W.size
  cases hpr : t2.pruneEmpty with
  | none => simp [hpr] at hstep
  | some t3 =>
    simp only [hpr, Prod.mk.injEq, Option.some.injEq] at hstep
    obtain ⟨htr', hp'⟩ := hstep
    subst htr'; subst hp'
    set vg := t3.vertMerge W.size
    set t4 := vg.1
    set greens := vg.2
    set kept := t4.ids.filter (· < W.size)
    set e := greens.foldl min W.size
    set deleted := (List.range tr.nodeCount).filter fun i => decide (i ∉ kept)
    set f := deleted.foldl min W.size
    have hk_n : k < W.size := lt_of_lt_of_le hk_lt (tr.nodeCount_le W.size hval)
    -- From `2 * k + 1 < min (2 * e + 2) (2 * f + 1)`, we get `k < f`!
    have hf_gt : k < f := by
      have h1 : 2 * k + 1 < 2 * f + 1 := lt_of_lt_of_le hp_gt (Nat.min_le_right _ _)
      omega
    -- Therefore EVERY `m ≤ k` is in `kept`!
    have hle_kept : ∀ m ≤ k, m ∈ kept := by
      intro m hm
      by_contra hnot
      have hm_del : m ∈ deleted := List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true hnot⟩
      have hf_le : f ≤ m := foldl_min_le_of_mem deleted W.size m hm_del
      omega
    have hk_kept : k ∈ kept := hle_kept k le_rfl
    -- Invariant Nodup facts
    have ht_lt : tr.ids.filter (· < W.size) = tr.ids :=
      List.filter_eq_self.2 fun i hi => decide_eq_true (lt_of_lt_of_le (hgood.2 i hi) (tr.nodeCount_le W.size hval))
    have ht1_nd : (t1.ids.filter (· < W.size)).Nodup := by
      rw [← STree.ids_filter_lt_nodup_macroSpawn W a tr, ht_lt]; exact hgood.1
    have ht2_nd : (t2.ids.filter (· < W.size)).Nodup := by
      simpa [t2, STree.horizMerge, STree.ids_horizMergeAux] using ht1_nd
    have ht3_sub : t3.ids.Sublist t2.ids := STree.ids_sublist_pruneEmpty t2 t3 hpr
    have ht3_nd : (t3.ids.filter (· < W.size)).Nodup := ht2_nd.sublist (ht3_sub.filter _)
    have ht4_sub : t4.ids.Sublist t3.ids := STree.ids_sublist_vertMerge W.size t3
    have hkept_nd : kept.Nodup := ht3_nd.sublist (ht4_sub.filter _)
    have hrank_k : (kept.filter (· < k)).length = k :=
      (filter_lt_length_eq_iff kept hkept_nd k).2 fun j hj => hle_kept j (le_of_lt hj)
    -- Locate `u4` in `t4`, `u3` in `t3`, `u2` in `t2`, `u1` in `t1`, `u` in `tr`, and `u'` in `tr'`!
    have hk_t4 : k ∈ t4.ids := (List.mem_filter.1 hk_kept).1
    obtain ⟨u4, hu4⟩ := (STree.findSub_some_iff k t4).2 hk_t4
    obtain ⟨fr_u, hu'_raw⟩ := STree.findSub_compact W.size k kept hkept_nd hk_n hk_kept t4 u4 kept.length
      hkept_nd (fun i hi hin => List.mem_filter.2 ⟨hi, decide_eq_true hin⟩) le_rfl hu4
    rw [hrank_k] at hu'_raw
    obtain ⟨u3, hu3, hu3_vm, hu3_g⟩ := STree.findSub_vertMerge W.size k hk_n t3 u4 ht3_nd hu4
    obtain ⟨u2, hu2, hu2_pr⟩ := STree.findSub_pruneEmpty W.size k hk_n t2 t3 u3 ht2_nd hpr hu3
    have hk_t1 : k ∈ t1.ids := by
      have := (STree.findSub_some_iff k t2).1 ⟨u2, hu2⟩
      simpa [t2, STree.horizMerge, STree.ids_horizMergeAux] using this
    have hk_tr : k ∈ tr.ids := by
      have h1 : k ∈ t1.ids.filter (· < W.size) := List.mem_filter.2 ⟨hk_t1, decide_eq_true hk_n⟩
      rw [← STree.ids_filter_lt_nodup_macroSpawn W a tr, ht_lt] at h1
      exact h1
    obtain ⟨u, hu⟩ := (STree.findSub_some_iff k tr).2 hk_tr
    have hu1 : t1.findSub k = some (u.macroSpawn W a) := STree.findSub_macroSpawn W a k hk_n tr u hu
    have ht1_pv : t1.PreValid W.size := STree.macroSpawn_preValid W a tr hval.toPreValid
    obtain ⟨mask, hmask_len, hu2_eq⟩ := STree.findSub_horizMergeAux W.size k t1 (u.macroSpawn W a)
      (sEmpty W.size) (length_sEmpty W.size) ht1_pv hu1
    have hu2_is : u2 = (u.macroSpawn W a).horizMergeAux W.size mask := by
      change t2.findSub k = some ((u.macroSpawn W a).horizMergeAux W.size mask) at hu2_eq
      rw [hu2] at hu2_eq; exact Option.some.inj hu2_eq
    set u' := (u4.compact W.size kept fr_u).1
    -- Labels of `u`, `u1`, `u2`, `u3`, `u4`, `u'`
    have hu'_lab : u'.label = sDiff (sPost W u.label a) mask := by
      rw [STree.compact_label, ← hu3_vm, STree.vertMerge_label, STree.pruneEmpty_label u2 u3 hu2_pr,
        hu2_is, STree.horizMergeAux_label, STree.macroSpawn_label]
    -- Helper: every child of `u3` comes from a child of `u.macroSpawn W a`
    have hu_pv : u.PreValid W.size := (STree.findSub_valid W.size k tr hval u hu).toPreValid
    have hu1_pv : (u.macroSpawn W a).PreValid W.size := STree.macroSpawn_preValid W a u hu_pv
    have hchild_u3 : ∀ c3 ∈ u3.children, ∀ q : Fin W.size, sMem c3.label q.val = true →
        (W.acc q = true ∧ ∃ q₀ : Fin W.size, sMem u.label q₀.val = true ∧ q ∈ W.trans q₀ a) ∨
        (∃ c ∈ u.children, ∃ q₀ : Fin W.size, sMem c.label q₀.val = true ∧ q ∈ W.trans q₀ a) := by
      have hcs1_len : ∀ c ∈ (u.macroSpawn W a).children, c.label.length = W.size := fun c hc => by
        cases h1 : u.macroSpawn W a with
        | node _ _ _ =>
          rw [h1] at hu1_pv hc; simp only [STree.PreValid] at hu1_pv
          have := hu1_pv.2.1 c hc; cases c; simp only [STree.PreValid] at this; exact this.1
      intro c3 hc3 q hqc3
      -- Trace `c3 ∈ u3.children` back to `c2 ∈ u2.children` → `c1 ∈ u1.children`!
      have hc2_ex : ∃ c2 ∈ u2.children, c2.pruneEmpty = some c3 := by
        cases hu2_eq' : u2 with
        | node u2i u2L u2cs =>
          rw [hu2_eq'] at hu2_pr
          by_cases hemp : sIsEmpty u2L = true
          · simp [STree.pruneEmpty, hemp] at hu2_pr
          · have hempf := Bool.eq_false_iff.2 hemp
            simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu2_pr
            subst hu2_pr
            simp only [STree.children, STree.pruneEmptyList_eq, List.mem_filterMap] at hc3
            exact hc3
      obtain ⟨c2, hc2mem, hc2pr⟩ := hc2_ex
      rw [STree.pruneEmpty_label c2 c3 hc2pr] at hqc3
      rw [hu2_is] at hc2mem
      -- `c2 ∈ ((u.macroSpawn W a).horizMergeAux W.size mask).children`
      have hgo_elem := horizMergeAux_go_getElem W.size mask hmask_len (u.macroSpawn W a).children
        (sEmpty W.size) (length_sEmpty W.size) hcs1_len
      have hc2_in_go : c2 ∈ STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children := by
        cases h1 : u.macroSpawn W a with | node _ _ _ => rw [h1] at hc2mem; exact hc2mem
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc2_in_go
      have hidx1 : idx < (u.macroSpawn W a).children.length := hgo_elem.1 ▸ hidx
      have hqc1 : sMem (u.macroSpawn W a).children[idx].label q.val = true :=
        (hgo_elem.2 idx hidx1 hidx).2 q.val q.isLt hqc3
      have hc1mem : (u.macroSpawn W a).children[idx] ∈ (u.macroSpawn W a).children := List.getElem_mem hidx1
      generalize (u.macroSpawn W a).children[idx] = c1 at hqc1 hc1mem
      cases hu_eq : u with
      | node ui uL ucs =>
        rw [hu_eq] at hc1mem
        simp only [STree.macroSpawn, STree.macroSpawnList_eq, STree.children] at hc1mem ⊢
        by_cases hemp : sIsEmpty (sAcc W (sPost W uL a)) = true
        · simp only [hemp, ↓reduceIte, List.mem_map] at hc1mem
          obtain ⟨c, hc, hceq⟩ := hc1mem
          rw [← hceq, STree.macroSpawn_label] at hqc1
          obtain ⟨q₀, hq₀, htr⟩ := (sMem_sPost W c.label a q).1 hqc1
          exact Or.inr ⟨c, hc, q₀, hq₀, htr⟩
        · have hempf := Bool.eq_false_iff.2 hemp
          simp only [hempf, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
            List.mem_singleton] at hc1mem
          rcases hc1mem with ⟨c, hc, hceq⟩ | hceq
          · rw [← hceq, STree.macroSpawn_label] at hqc1
            obtain ⟨q₀, hq₀, htr⟩ := (sMem_sPost W c.label a q).1 hqc1
            exact Or.inr ⟨c, hc, q₀, hq₀, htr⟩
          · rw [hceq] at hqc1
            have ha := (sMem_sAcc W (sPost W uL a) q).1 hqc1
            obtain ⟨q₀, hq₀, htr⟩ := (sMem_sPost W uL a q).1 ha.1
            exact Or.inl ⟨ha.2, q₀, hq₀, htr⟩
    refine ⟨u, u', hu, hu'_raw, ?_, ?_, ?_, ?_⟩
    -- (a) `u'.label ⊆ sPost W u.label a`
    · intro q hq
      rw [hu'_lab, sMem_sDiff (length_sPost W u.label a) hmask_len q.isLt] at hq
      exact (sMem_sPost W u.label a q).1 (Eq.mp (Bool.and_eq_true _ _) hq).1
    -- (b) Children of `u'` come from children of `u3` (via `vertMerge` and `compact`)
    · intro c' hc' q hqc'
      -- Trace `c' ∈ u'.children` → `c4 ∈ u4.children` → `c3 ∈ u3.children`!
      have hc4_ex : ∃ c4 ∈ u4.children, c'.label = c4.label := by
        cases hu4_eq : u4 with
        | node u4i u4L u4cs =>
          simp only [u', hu4_eq, STree.compact, STree.children] at hc' ⊢
          by_cases hlt : u4i < W.size <;> simp only [hlt, ↓reduceIte] at hc'
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc'
            have hge := compact_go_getElem W.size kept u4cs fr_u
            have hidx4 : idx < u4cs.length := hge.1 ▸ hidx
            exact ⟨u4cs[idx], List.getElem_mem hidx4, (hge.2 idx hidx4 hidx).1⟩
          · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc'
            have hge := compact_go_getElem W.size kept u4cs (fr_u + 1)
            have hidx4 : idx < u4cs.length := hge.1 ▸ hidx
            exact ⟨u4cs[idx], List.getElem_mem hidx4, (hge.2 idx hidx4 hidx).1⟩
      obtain ⟨c4, hc4mem, hc4lab⟩ := hc4_ex
      rw [hc4lab] at hqc'
      have hc3_ex : ∃ c3 ∈ u3.children, c4.label = c3.label := by
        rw [← hu3_vm] at hc4mem
        cases hu3_eq : u3 with
        | node u3i u3L u3cs =>
          rw [hu3_eq] at hc4mem
          simp only [STree.vertMerge] at hc4mem
          by_cases hsub : sSub u3L (u3cs.foldl (fun acc c => sUnion acc c.label) (sEmpty W.size)) = true
          · simp [hsub, STree.children] at hc4mem
          · have hsubf := Bool.eq_false_iff.2 hsub
            simp only [hsubf, Bool.false_eq_true, ↓reduceIte, STree.children,
              (STree.vertMerge_go_greens W.size u3cs).1, List.mem_map] at hc4mem
            obtain ⟨c3, hc3mem, rfl⟩ := hc4mem
            exact ⟨c3, hc3mem, STree.vertMerge_label W.size c3⟩
      obtain ⟨c3, hc3mem, hc3lab⟩ := hc3_ex
      rw [hc3lab] at hqc'
      exact hchild_u3 c3 hc3mem q hqc'
    -- (c) If `min (2 * e + 2) (2 * f + 1) = 2 * k + 2`, then `e = k`, so `k ∈ greens`, so `u3` went GREEN!
    · intro hp_eq
      have he_eq : e = k := by omega
      have hk_in_greens : k ∈ greens := by
        by_contra hnot
        have hlt_e : ∀ g ∈ greens, g ≠ k := fun g hg hgk => hnot (hgk ▸ hg)
        -- Since `e = greens.foldl min W.size = k < W.size`, `k` MUST be in `greens`!
        have hmem_fold : ∀ (xs : List ℕ) (init : ℕ), xs.foldl min init = init ∨ xs.foldl min init ∈ xs := by
          intro xs
          induction xs with
          | nil => intro _; exact Or.inl rfl
          | cons x rest ih =>
            intro init
            simp only [List.foldl_cons]
            rcases ih (min init x) with h1 | h2
            · rw [h1]
              by_cases hle : init ≤ x
              · exact Or.inl (min_eq_left hle)
              · exact Or.inr (by rw [min_eq_right (le_of_not_ge hle)]; exact List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem x h2)
        rcases hmem_fold greens W.size with h1 | h2
        · change e = W.size at h1; omega
        · exact hnot (he_eq ▸ h2)
      have hk_u3_g : k ∈ (u3.vertMerge W.size).2 := hu3_g.1 hk_in_greens
      cases hu3_eq : u3 with
      | node u3i u3L u3cs =>
        have hu3i : u3i = k := by
          have := STree.findSub_id_eq k t3 u3 hu3; rwa [hu3_eq] at this
        rw [hu3_eq] at hk_u3_g hu3_vm
        simp only [STree.vertMerge] at hk_u3_g hu3_vm
        by_cases hsub : sSub u3L (u3cs.foldl (fun acc c => sUnion acc c.label) (sEmpty W.size)) = true
        · simp only [hsub, ↓reduceIte] at hu3_vm
          refine ⟨?_, ?_⟩
          · simp only [u', ← hu3_vm, STree.compact, STree.children]
            split_ifs <;> rfl
          · intro q hq
            have hq3 : sMem u3L q.val = true := by
              have hl : u'.label = u3L := by
                rw [STree.compact_label, ← hu3_vm]; rfl
              rwa [hl] at hq
            have ht2_pd := STree.horizMergeAux_preValid_disj W.size t1 (sEmpty W.size) ht1_pv (length_sEmpty W.size)
            have ht3_pv := (STree.pruneEmpty_props W.size t2 t3 ht2_pd.1 ht2_pd.2 hpr).1
            -- Every child of `u3` has label length `W.size`, and `u3L.length = W.size`
            have hu3_pv : u3.PreValid W.size := by
              have h1 : (t3.vertMerge W.size).1.Valid W.size :=
                STree.vertMerge_valid W.size t3 ht3_pv (STree.pruneEmpty_props W.size t2 t3 ht2_pd.1 ht2_pd.2 hpr).2.1
                  (STree.pruneEmpty_props W.size t2 t3 ht2_pd.1 ht2_pd.2 hpr).2.2
              have h2 : u3.PreValid W.size := by
                have hu2_pv : u2.PreValid W.size := by
                  rw [hu2_is]
                  exact (STree.horizMergeAux_preValid_disj W.size (u.macroSpawn W a) mask hu1_pv hmask_len).1
                have hu2_d : u2.DisjSibs W.size := by
                  rw [hu2_is]
                  exact (STree.horizMergeAux_preValid_disj W.size (u.macroSpawn W a) mask hu1_pv hmask_len).2
                exact (STree.pruneEmpty_props W.size u2 u3 hu2_pv hu2_d hu2_pr).1
              exact h2
            rw [hu3_eq] at hu3_pv
            simp only [STree.PreValid] at hu3_pv
            have hcs3_len : ∀ c ∈ u3cs, c.label.length = W.size := fun c hc => by
              have := hu3_pv.2.1 c hc; cases c; simp only [STree.PreValid] at this; exact this.1
            have hu_len := foldl_sUnion_length W.size u3cs (sEmpty W.size) (length_sEmpty W.size) hcs3_len
            have hmem_u := (sSub_iff hu3_pv.1 hu_len).1 hsub q.val q.isLt hq3
            rw [sMem_foldl_sUnion W.size u3cs (sEmpty W.size) (length_sEmpty W.size) hcs3_len q.val q.isLt,
              sMem_sEmpty] at hmem_u
            rcases hmem_u with hfalse | ⟨c3, hc3, hqc3⟩
            · cases hfalse
            · exact hchild_u3 c3 (hu3_eq ▸ hc3) q hqc3
        · -- Impossible! If `u3` did NOT go green, then `k` cannot be in `(u3.vertMerge W.size).2`
          -- because `k = u3.id` is NOT in any child of `u3` (by `ht3_nd`!)!
          exfalso
          have hsubf := Bool.eq_false_iff.2 hsub
          simp only [hsubf, Bool.false_eq_true, ↓reduceIte, (STree.vertMerge_go_greens W.size u3cs).2,
            List.mem_flatMap] at hk_u3_g
          obtain ⟨c, hc, hkc⟩ := hk_u3_g
          have hk_c : k ∈ c.ids :=
            (STree.ids_sublist_vertMerge W.size c).subset (STree.vertMerge_greens_sub_ids W.size c k hkc).1
          -- `u3.ids.filter (· < W.size)` is `Nodup` (sublist of `t3.ids.filter (· < W.size)`!)
          have hu3_nd : (u3.ids.filter (· < W.size)).Nodup :=
            ht3_nd.sublist ((STree.findSub_ids_sublist k t3 u3 hu3).filter _)
          rw [hu3_eq, hu3i] at hu3_nd
          simp only [STree.ids, STree.idsList_eq, List.filter_cons, decide_eq_true hk_n, ↓reduceIte, List.nodup_cons] at hu3_nd
          exact hu3_nd.1 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, hc, hk_c⟩, decide_eq_true hk_n⟩)
    -- (d) If `2 * k + 2 < min (2 * e + 2) (2 * f + 1)`, then `k < e`, so `u3` did NOT go green!
    · intro hp_gt2
      have he_gt : k < e := by
        have h1 : 2 * k + 2 < 2 * e + 2 := lt_of_lt_of_le hp_gt2 (Nat.min_le_left _ _)
        omega
      have hk_not_g : k ∉ (u3.vertMerge W.size).2 := fun hmem => by
        have := foldl_min_le_of_mem greens W.size k (hu3_g.2 hmem)
        omega
      -- Therefore `u4.children = u3.children.map (fun c => (c.vertMerge W.size).1)`!
      have hu4_cs : u4.children = u3.children.map (fun c => (c.vertMerge W.size).1) := by
        cases hu3_eq : u3 with
        | node u3i u3L u3cs =>
          have hu3i : u3i = k := by
            have := STree.findSub_id_eq k t3 u3 hu3; rwa [hu3_eq] at this
          rw [hu3_eq] at hu3_vm hk_not_g
          simp only [STree.vertMerge] at hu3_vm hk_not_g
          by_cases hsub : sSub u3L (u3cs.foldl (fun acc c => sUnion acc c.label) (sEmpty W.size)) = true
          · simp only [hsub, ↓reduceIte, hu3i, hk_n, List.mem_singleton] at hk_not_g
            exact absurd trivial hk_not_g
          · have hsubf := Bool.eq_false_iff.2 hsub
            simp only [hsubf, Bool.false_eq_true, ↓reduceIte, (STree.vertMerge_go_greens W.size u3cs).1] at hu3_vm
            rw [← hu3_vm]; rfl
      -- Helper: if `q' ∈ u'.label` and `q'` is in `(u.macroSpawn W a).children[j1].label`,
      -- then `q'` is in `u'.children[j'].label` for some `j' ≤ j1`, and if `j' = j1` and
      -- `j1 < u.children.length` then `u'.children[j'].id ≤ u.children[j1].id`!
      have hcapture_u' : ∀ (q' : Fin W.size), sMem u'.label q'.val = true →
          ∀ (j1 : ℕ) (hj1 : j1 < (u.macroSpawn W a).children.length),
            sMem (u.macroSpawn W a).children[j1].label q'.val = true →
            ∃ (j' : ℕ) (hj' : j' < u'.children.length), j' ≤ j1 ∧
              sMem u'.children[j'].label q'.val = true ∧
              (j' = j1 → (u.macroSpawn W a).children[j1].id < W.size →
                u'.children[j'].id ≤ (u.macroSpawn W a).children[j1].id ∧
                (u'.children[j'].id = (u.macroSpawn W a).children[j1].id →
                  (min (2 * e + 2) (2 * f + 1)) % 2 = 1 →
                  2 * (u.macroSpawn W a).children[j1].id + 1 < min (2 * e + 2) (2 * f + 1))) := by
        intro q' hq' j1 hj1 hqj1
        have hq'_not_mask : sMem mask q'.val = false := by
          rw [hu'_lab, sMem_sDiff (length_sPost W u.label a) hmask_len q'.isLt] at hq'
          simpa using (Eq.mp (Bool.and_eq_true _ _) hq').2
        have hcs1_len : ∀ c ∈ (u.macroSpawn W a).children, c.label.length = W.size := fun c hc => by
          cases h1 : u.macroSpawn W a with
          | node _ _ _ =>
            rw [h1] at hu1_pv hc; simp only [STree.PreValid] at hu1_pv
            have := hu1_pv.2.1 c hc; cases c; simp only [STree.PreValid] at this; exact this.1
        obtain ⟨j2, hj2, hj2_le, hqj2⟩ := horizMergeAux_go_capture W.size mask hmask_len
          (u.macroSpawn W a).children (sEmpty W.size) (length_sEmpty W.size) hcs1_len
          q'.val q'.isLt hq'_not_mask (sMem_sEmpty W.size q'.val) j1 hj1 hqj1
        -- Now `u2.children = STree.horizMergeAux.go ...`!
        have hu2_cs : u2.children = STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children := by
          rw [hu2_is]; cases u.macroSpawn W a; rfl
        -- `u2.children[j2]` has `q'` in its label, so `u2.children[j2].pruneEmpty = some c3`!
        have hne2 : sIsEmpty (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2].label = false := by
          rw [Bool.eq_false_iff]; intro hemp
          have hge := horizMergeAux_go_getElem W.size mask hmask_len (u.macroSpawn W a).children
            (sEmpty W.size) (length_sEmpty W.size) hcs1_len
          have hj2_1 : j2 < (u.macroSpawn W a).children.length := hge.1 ▸ hj2
          have hlen2 : (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2].label.length = W.size := by
            have hpd := (STree.horizMergeAux_preValid_disj W.size (u.macroSpawn W a) mask hu1_pv hmask_len).1
            have hc2_pv : (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2].PreValid W.size := by
              have hmem : (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2] ∈ u2.children :=
                hu2_cs.symm ▸ List.getElem_mem hj2
              cases hu2_eq : u2 with
              | node _ _ _ =>
                rw [← hu2_is, hu2_eq] at hpd; rw [hu2_eq] at hmem; simp only [STree.PreValid] at hpd
                exact hpd.2.1 _ hmem
            cases h : (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2] with
            | node _ _ _ => rw [h] at hc2_pv; simp only [STree.PreValid] at hc2_pv; exact hc2_pv.1
          have := (sIsEmpty_iff hlen2).1 hemp q'.val q'.isLt
          rw [hqj2] at this; cases this
        have hpr2 : ∃ c3, (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2].pruneEmpty = some c3 := by
          cases h : (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children)[j2] with
          | node ci cL ccs =>
            rw [h] at hne2
            simp only [STree.label] at hne2
            exact ⟨.node ci cL (ccs.filterMap STree.pruneEmpty), by simp [STree.pruneEmpty, hne2]⟩
        obtain ⟨c3, hc3pr⟩ := hpr2
        have hu3_cs : u3.children = u2.children.filterMap STree.pruneEmpty := by
          cases hu2_eq : u2 with
          | node _ u2L _ =>
            rw [hu2_eq] at hu2_pr
            by_cases hemp : sIsEmpty u2L = true
            · simp [STree.pruneEmpty, hemp] at hu2_pr
            · have hempf := Bool.eq_false_iff.2 hemp
              simp only [STree.pruneEmpty, hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu2_pr
              subst hu2_pr; simp [STree.children]
        obtain ⟨j3, hj3, hj3_le, hc3_eq⟩ := filterMap_getElem_le STree.pruneEmpty
          (STree.horizMergeAux.go W.size mask (sEmpty W.size) (u.macroSpawn W a).children) j2 hj2 c3 hc3pr
        -- Map `j3` through `vertMerge` (`map`) and `compact` (`compact.go`) — both preserve index `j3`!
        have hu'_cs_len : u'.children.length = u4.children.length := by
          cases hu4_eq : u4 with
          | node u4i u4L u4cs =>
            simp only [u', hu4_eq, STree.compact, STree.children]
            by_cases hlt : u4i < W.size <;> simp only [hlt, ↓reduceIte]
            · exact (compact_go_getElem W.size kept u4cs fr_u).1
            · exact (compact_go_getElem W.size kept u4cs (fr_u + 1)).1
        have hj3_u3 : j3 < u3.children.length := by rwa [hu3_cs, hu2_cs]
        have hj3_u4 : j3 < u4.children.length := by rw [hu4_cs, List.length_map]; exact hj3_u3
        have hj3_u' : j3 < u'.children.length := hu'_cs_len ▸ hj3_u4
        have hu'_get : u'.children[j3].label = u4.children[j3].label ∧
            (u4.children[j3].id < W.size → u'.children[j3].id = (kept.filter (· < u4.children[j3].id)).length) :=
          STree.compact_children_getElem W.size kept fr_u u4 j3 hj3_u4 hj3_u'
        have hu4_get_lab : u4.children[j3].label = c3.label := by
          have h1 : u4.children[j3] = (u3.children[j3].vertMerge W.size).1 := by
            simp only [hu4_cs, List.getElem_map]
          rw [h1, STree.vertMerge_label]
          have h2 : u3.children[j3] = c3 := by
            simp only [hu3_cs, hu2_cs]; exact hc3_eq
          rw [h2]
        have hu4_get_id : u4.children[j3].id = c3.id := by
          have h1 : u4.children[j3] = (u3.children[j3].vertMerge W.size).1 := by
            simp only [hu4_cs, List.getElem_map]
          rw [h1, STree.vertMerge_id]
          have h2 : u3.children[j3] = c3 := by
            simp only [hu3_cs, hu2_cs]; exact hc3_eq
          rw [h2]
        refine ⟨j3, hj3_u', le_trans hj3_le hj2_le, ?_, ?_⟩
        · rw [hu'_get.1, hu4_get_lab, STree.pruneEmpty_label _ c3 hc3pr]; exact hqj2
        · intro heq1 hlt1
          have hj2_eq : j2 = j1 := by omega
          have hge := horizMergeAux_go_getElem W.size mask hmask_len (u.macroSpawn W a).children
            (sEmpty W.size) (length_sEmpty W.size) hcs1_len
          have hid_c3 : c3.id = (u.macroSpawn W a).children[j1].id := by
            rw [STree.pruneEmpty_id _ c3 hc3pr]
            have := (hge.2 j2 (hge.1 ▸ hj2) hj2).1
            simpa [hj2_eq] using this
          rw [hu4_get_id, hid_c3] at hu'_get
          have hcid_eq := hu'_get.2 hlt1
          refine ⟨hcid_eq ▸ filter_lt_length_le kept hkept_nd _, fun hstay hodd => ?_⟩
          -- `u4.children[j3]` is a node of `t4`, so its ID `cid` is in `t4.ids`, hence in `kept`!
          have hcid_in_t4 : (u.macroSpawn W a).children[j1].id ∈ t4.ids := by
            have hsub4 := STree.findSub_ids_sublist k t4 u4 hu4
            have hmem_u4 : u4.children[j3].id ∈ u4.ids := by
              have hc_mem : u4.children[j3] ∈ u4.children := List.getElem_mem hj3_u4
              generalize u4.children[j3] = c4 at hc_mem
              cases u4 with
              | node _ _ u4cs =>
                simp only [STree.children, STree.ids, STree.idsList_eq] at hc_mem ⊢
                exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c4, hc_mem, c4.id_mem_ids⟩)
            rw [hu4_get_id, hid_c3] at hmem_u4
            exact hsub4.subset hmem_u4
          have hcid_kept : (u.macroSpawn W a).children[j1].id ∈ kept :=
            List.mem_filter.2 ⟨hcid_in_t4, decide_eq_true hlt1⟩
          have hall_lt : ∀ m < (u.macroSpawn W a).children[j1].id, m ∈ kept :=
            (filter_lt_length_eq_iff kept hkept_nd _).1 (hcid_eq.symm.trans hstay)
          have hall_le : ∀ m ≤ (u.macroSpawn W a).children[j1].id, m ∈ kept := fun m hm =>
            (Nat.lt_or_eq_of_le hm).elim (hall_lt m) (fun he => he ▸ hcid_kept)
          have hf_gt_c : (u.macroSpawn W a).children[j1].id < f := by
            rw [lt_foldl_min_iff]
            refine ⟨hlt1, fun x hx => ?_⟩
            rw [List.mem_filter] at hx
            by_contra hle_x
            exact of_decide_eq_true hx.2 (hall_le x (by omega))
          have hp_is_f : min (2 * e + 2) (2 * f + 1) = 2 * f + 1 := by
            by_cases hle : 2 * e + 2 ≤ 2 * f + 1
            · rw [min_eq_left hle] at hodd; omega
            · exact min_eq_right (by omega)
          rw [hp_is_f]; omega
      refine ⟨?_, ?_⟩
      · -- (d1) `W.acc q' = true` and `q' ∈ u'.label` → `q' ∈ sAcc W (sPost W u.label a)` → spawned child!
        intro q' hq' hacc'
        have hq'_post : sMem (sPost W u.label a) q'.val = true := by
          rw [hu'_lab, sMem_sDiff (length_sPost W u.label a) hmask_len q'.isLt] at hq'
          exact (Eq.mp (Bool.and_eq_true _ _) hq').1
        have hq'_acc : sMem (sAcc W (sPost W u.label a)) q'.val = true :=
          (sMem_sAcc W (sPost W u.label a) q').2 ⟨hq'_post, hacc'⟩
        have hne_acc : sIsEmpty (sAcc W (sPost W u.label a)) = false := by
          rw [Bool.eq_false_iff]; intro hemp
          have := (sIsEmpty_iff (length_sAcc W _)).1 hemp q'.val q'.isLt
          rw [hq'_acc] at this; cases this
        -- The spawned child is the last child of `u.macroSpawn W a`!
        have hspawn_idx : ∃ (j1 : ℕ) (hj1 : j1 < (u.macroSpawn W a).children.length),
            sMem (u.macroSpawn W a).children[j1].label q'.val = true := by
          cases hu_eq : u with
          | node ui uL ucs =>
            rw [hu_eq] at hq'_acc hne_acc
            simp only [STree.label] at hq'_acc hne_acc
            refine ⟨ucs.length, by simp [STree.macroSpawn, STree.children, hne_acc], ?_⟩
            simp [STree.macroSpawn, STree.children, STree.label, hne_acc, hq'_acc]
        obtain ⟨j1, hj1, hqj1⟩ := hspawn_idx
        obtain ⟨j', hj', _, hmem', _⟩ := hcapture_u' q' hq' j1 hj1 hqj1
        exact ⟨j', hj', hmem'⟩
      · -- (d2) `q' ∈ sPost W u.children[j].label a` and `q' ∈ u'.label`
        intro j hj q₀ q' hq₀ htr hq'
        have hq'_j : sMem (sPost W u.children[j].label a) q'.val = true :=
          (sMem_sPost W u.children[j].label a q').2 ⟨q₀, hq₀, htr⟩
        have hj1 : j < (u.macroSpawn W a).children.length :=
          lt_of_lt_of_le hj (STree.macroSpawn_children_len_ge W a u)
        have hlab_j : (u.macroSpawn W a).children[j].label = sPost W u.children[j].label a :=
          STree.macroSpawn_children_getElem_label W a u j hj hj1
        have hid_j : (u.macroSpawn W a).children[j].id = u.children[j].id :=
          STree.macroSpawn_children_getElem_id W a u j hj hj1
        obtain ⟨j', hj', hle, hmem', hid_le⟩ := hcapture_u' q' hq' j hj1 (hlab_j.symm ▸ hq'_j)
        have hcid_lt : u.children[j].id < W.size := by
          have hmem_ids : u.children[j].id ∈ tr.ids := by
            have h1 := (STree.findSub_props tr hgood.1 u (STree.findSub_id_eq k tr u hu ▸ hu)).1
              u.children[j] (List.getElem_mem hj)
            exact (STree.findSub_some_iff _ tr).1 ⟨_, h1.1⟩
          exact lt_of_lt_of_le (hgood.2 _ hmem_ids) (tr.nodeCount_le W.size hval)
        refine ⟨j', hj', hle, hmem', fun heq => ?_⟩
        have hpair := hid_le heq (hid_j.symm ▸ hcid_lt)
        rw [hid_j] at hpair
        exact hpair

/-! ### Piterman Determinization Correctness (`pitermanGenDPW_iff` and `nbwToDPW_iff`) -/

/-- Flipping between max-parity on `(2 * n + 2) - p t` and min-parity on `p t`. -/
private theorem min_inf_often_iff_max_flip (n : ℕ) (p : ℕ → ℕ)
    (hbd : ∀ t, 1 ≤ p t ∧ p t ≤ 2 * n + 1) :
    (∃ P, P % 2 = 0 ∧ (∀ N, ∃ t ≥ N, (2 * n + 2) - p t = P) ∧
      (∃ N, ∀ t ≥ N, (2 * n + 2) - p t ≤ P)) ↔
    (∃ q, q % 2 = 0 ∧ (∀ N, ∃ t ≥ N, p t = q) ∧ (∃ N, ∀ t ≥ N, q ≤ p t)) := by
  constructor
  · rintro ⟨P, hPeven, hPinf, N₀, hPbd⟩
    obtain ⟨t₁, _, ht₁⟩ := hPinf 0
    have hP_le : P ≤ 2 * n + 1 := by have := (hbd t₁).1; omega
    have hP_pos : 1 ≤ P := by have := (hbd t₁).2; omega
    refine ⟨(2 * n + 2) - P, by omega, fun N => ?_, N₀, fun t ht => ?_⟩
    · obtain ⟨t, htN, htP⟩ := hPinf N
      have := hbd t
      exact ⟨t, htN, by omega⟩
    · have := hPbd t ht; have := hbd t; omega
  · rintro ⟨q, hqeven, hqinf, N₀, hqbd⟩
    obtain ⟨t₁, _, ht₁⟩ := hqinf 0
    have hq_le : q ≤ 2 * n + 1 := by have := (hbd t₁).2; omega
    have hq_pos : 1 ≤ q := by have := (hbd t₁).1; omega
    refine ⟨(2 * n + 2) - q, by omega, fun N => ?_, N₀, fun t ht => ?_⟩
    · obtain ⟨t, htN, htq⟩ := hqinf N
      have := hbd t
      exact ⟨t, htN, by omega⟩
    · have := hqbd t ht; have := hbd t; omega

/-- Every bounded sequence `f : ℕ → ℕ` has a unique minimum value occurring infinitely often. -/
private theorem exists_min_inf_often (B : ℕ) (f : ℕ → ℕ) (hbd : ∀ t, f t ≤ B) :
    ∃ m ≤ B, (∀ N, ∃ t ≥ N, f t = m) ∧ (∃ N, ∀ t ≥ N, m ≤ f t) := by
  have hbound_avoid : ∀ k, (∀ j < k, ∃ N, ∀ t ≥ N, f t ≠ j) → ∃ N, ∀ t ≥ N, k ≤ f t := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      intro h
      obtain ⟨N₁, hN₁⟩ := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
      obtain ⟨N₂, hN₂⟩ := h k (Nat.lt_succ_self k)
      exact ⟨max N₁ N₂, fun t ht => by
        have h1 := hN₁ t (le_trans (le_max_left _ _) ht)
        have h2 := hN₂ t (le_trans (le_max_right _ _) ht)
        omega⟩
  have hne : ∃ m, ∀ N, ∃ t ≥ N, f t = m := by
    by_contra hnone
    push_neg at hnone
    obtain ⟨N, hN⟩ := hbound_avoid (B + 1) fun j _ => hnone j
    have := hN N le_rfl
    have := hbd N
    omega
  classical
  let m := Nat.find hne
  have hm_inf : ∀ N, ∃ t ≥ N, f t = m := Nat.find_spec hne
  have hm_le : m ≤ B := by
    obtain ⟨t, _, ht⟩ := hm_inf 0
    exact ht ▸ hbd t
  have hm_min : ∀ j < m, ∃ N, ∀ t ≥ N, f t ≠ j := fun j hj => by
    have hnot := Nat.find_min hne hj
    push_neg at hnot
    exact hnot
  exact ⟨m, hm_le, hm_inf, hbound_avoid m hm_min⟩

/-- Every non-increasing sequence `g : ℕ → ℕ` is eventually constant. -/
private theorem nonincreasing_eventually_const (g : ℕ → ℕ) (hdec : ∀ n, g (n + 1) ≤ g n) :
    ∃ N, ∀ n ≥ N, g n = g N := by
  have hne : ∃ v, ∃ n, g n = v := ⟨g 0, 0, rfl⟩
  classical
  let v := Nat.find hne
  obtain ⟨N, hN⟩ := Nat.find_spec hne
  have hle_all : ∀ k, g (N + k) ≤ g N := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (hdec (N + k)) ih
  refine ⟨N, fun n hn => ?_⟩
  have h1 : g n ≤ g N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hle_all k
  have h2 : v ≤ g n := Nat.find_min' hne ⟨n, rfl⟩
  omega

private def KonigHasPath {n : ℕ} (Reach : ℕ → Fin n → Prop) (Step : ℕ → Fin n → Fin n → Prop)
    (m : ℕ) (q : Fin n) : ℕ → Prop
  | 0 => Reach m q
  | k + 1 => Reach m q ∧ ∃ q', Step m q q' ∧ KonigHasPath Reach Step (m + 1) q' k

/-- König's lemma for layered finite graphs over `Fin n`. -/
private theorem konig_fin {n : ℕ} (Reach : ℕ → Fin n → Prop) (Step : ℕ → Fin n → Fin n → Prop)
    (hne : ∀ m, ∃ q, Reach m q)
    (hpred : ∀ m q', Reach (m + 1) q' → ∃ q, Reach m q ∧ Step m q q') :
    ∃ f : ℕ → Fin n, (∀ m, Reach m (f m)) ∧ (∀ m, Step m (f m) (f (m + 1))) := by
  classical
  have hmono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ m q,
      KonigHasPath Reach Step m q k₂ → KonigHasPath Reach Step m q k₁ := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ _ m q h
      cases k₂ with
      | zero => exact h
      | succ _ => exact h.1
    | succ k₁ ih =>
      intro k₂ hle m q h
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        obtain ⟨hr, q', hst, hp⟩ := h
        exact ⟨hr, q', hst, ih k₂ (Nat.le_of_succ_le_succ hle) (m + 1) q' hp⟩
  have hex_path : ∀ k m, ∃ q, KonigHasPath Reach Step m q k := by
    intro k
    induction k with
    | zero => exact hne
    | succ k ih =>
      intro m
      obtain ⟨q', hq'⟩ := ih (m + 1)
      have hr' : Reach (m + 1) q' := hmono 0 k (Nat.zero_le k) (m + 1) q' hq'
      obtain ⟨q, hr, hst⟩ := hpred m q' hr'
      exact ⟨q, hr, q', hst, hq'⟩
  let Good (m : ℕ) (q : Fin n) : Prop := ∀ k, KonigHasPath Reach Step m q k
  have hgood_ex : ∀ m, ∃ q, Good m q := by
    intro m
    by_contra hall
    push_neg at hall
    have hall' : ∀ q : Fin n, ∃ k, ¬ KonigHasPath Reach Step m q k := fun q => by
      have hq := hall q
      simp only [Good] at hq
      push_neg at hq
      exact hq
    choose fk hfk using hall'
    let K := (List.finRange n).foldl (fun acc q => max acc (fk q)) 0
    have hfk_le : ∀ q : Fin n, fk q ≤ K := by
      have hgen : ∀ (xs : List (Fin n)) (init : ℕ),
          (∀ x ∈ xs, fk x ≤ xs.foldl (fun acc q => max acc (fk q)) init) ∧
          init ≤ xs.foldl (fun acc q => max acc (fk q)) init := by
        intro xs
        induction xs with
        | nil => intro init; exact ⟨by simp, le_rfl⟩
        | cons x rest ih =>
          intro init
          simp only [List.foldl_cons]
          have h1 := ih (max init (fk x))
          refine ⟨fun y hy => ?_, le_trans (le_max_left _ _) h1.2⟩
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact le_trans (le_max_right _ _) h1.2
          · exact h1.1 y hy'
      intro q
      exact (hgen (List.finRange n) 0).1 q (List.mem_finRange q)
    obtain ⟨q, hqK⟩ := hex_path K m
    exact hfk q (hmono (fk q) K (hfk_le q) m q hqK)
  have hgood_step : ∀ m q, Good m q → ∃ q', Step m q q' ∧ Good (m + 1) q' := by
    intro m q hq
    by_contra hall
    push_neg at hall
    have hbad : ∀ q' : Fin n, ∃ k, Step m q q' → ¬ KonigHasPath Reach Step (m + 1) q' k := fun q' => by
      by_cases hs : Step m q q'
      · have hq' := hall q' hs
        simp only [Good] at hq'
        push_neg at hq'
        obtain ⟨k, hk⟩ := hq'
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose fk hfk using hbad
    let K := (List.finRange n).foldl (fun acc q' => max acc (fk q')) 0
    have hfk_le : ∀ q' : Fin n, fk q' ≤ K := by
      have hgen : ∀ (xs : List (Fin n)) (init : ℕ),
          (∀ x ∈ xs, fk x ≤ xs.foldl (fun acc q' => max acc (fk q')) init) ∧
          init ≤ xs.foldl (fun acc q' => max acc (fk q')) init := by
        intro xs
        induction xs with
        | nil => intro init; exact ⟨by simp, le_rfl⟩
        | cons x rest ih =>
          intro init
          simp only [List.foldl_cons]
          have h1 := ih (max init (fk x))
          refine ⟨fun y hy => ?_, le_trans (le_max_left _ _) h1.2⟩
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact le_trans (le_max_right _ _) h1.2
          · exact h1.1 y hy'
      intro q'
      exact (hgen (List.finRange n) 0).1 q' (List.mem_finRange q')
    obtain ⟨_, q', hst, hq'K⟩ := hq (K + 1)
    exact hfk q' hst (hmono (fk q') K (hfk_le q') (m + 1) q' hq'K)
  let build : (m : ℕ) → { q : Fin n // Good m q } :=
    Nat.rec
      ⟨Classical.choose (hgood_ex 0), Classical.choose_spec (hgood_ex 0)⟩
      (fun m prev =>
        ⟨Classical.choose (hgood_step m prev.1 prev.2),
          (Classical.choose_spec (hgood_step m prev.1 prev.2)).2⟩)
  refine ⟨fun m => (build m).1, fun m => (build m).2 0, fun m => ?_⟩
  exact (Classical.choose_spec (hgood_step m (build m).1 (build m).2)).1

/-- Finite run segment of an `NBW` on `w` from time `t₁` to `t₂` (`t₁ ≤ t₂`), optionally hitting
    an accepting state at some step in `(t₁, t₂]`. -/
private def NBWSeg {α : Type} (W : NBW α) (w : ℕ → α) (t₁ t₂ : ℕ)
    (q₁ q₂ : Fin W.size) (hitAcc : Bool) : Prop :=
  ∃ π : ℕ → Fin W.size,
    π 0 = q₁ ∧
    π (t₂ - t₁) = q₂ ∧
    (∀ i < t₂ - t₁, π (i + 1) ∈ W.trans (π i) (w (t₁ + i))) ∧
    (hitAcc = true → ∃ i, 1 ≤ i ∧ i ≤ t₂ - t₁ ∧ W.acc (π i) = true)

private theorem nbwSeg_refl {α : Type} (W : NBW α) (w : ℕ → α) (t : ℕ) (q : Fin W.size) :
    NBWSeg W w t t q q false :=
  ⟨fun _ => q, rfl, rfl, fun i hi => by omega, fun h => by cases h⟩

private theorem nbwSeg_step {α : Type} (W : NBW α) (w : ℕ → α) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {q₁ q₂ q₃ : Fin W.size} {b b' : Bool}
    (hseg : NBWSeg W w t₁ t₂ q₁ q₂ b) (htr : q₃ ∈ W.trans q₂ (w t₂))
    (hacc : b' = true → b = true ∨ W.acc q₃ = true) :
    NBWSeg W w t₁ (t₂ + 1) q₁ q₃ b' := by
  obtain ⟨π, h0, hend, hsteps, hhit⟩ := hseg
  refine ⟨fun i => if i ≤ t₂ - t₁ then π i else q₃, by simp [h0], ?_, ?_, ?_⟩
  · have hne : ¬ (t₂ + 1 - t₁ ≤ t₂ - t₁) := by omega
    simp [hne]
  · intro i hi
    by_cases hlt : i < t₂ - t₁
    · have h1 : i ≤ t₂ - t₁ := le_of_lt hlt
      have h2 : i + 1 ≤ t₂ - t₁ := hlt
      simp only [h1, h2, ↓reduceIte]
      exact hsteps i hlt
    · have heq : i = t₂ - t₁ := by omega
      have h2 : ¬ (t₂ - t₁ + 1 ≤ t₂ - t₁) := by omega
      subst heq
      simp only [le_rfl, h2, ↓reduceIte, hend]
      have hadd : t₁ + (t₂ - t₁) = t₂ := by omega
      rw [hadd]; exact htr
  · intro hb'
    rcases hacc hb' with hb | ha3
    · obtain ⟨i, hi1, hi2, hia⟩ := hhit hb
      exact ⟨i, hi1, by omega, by simp [hi2, hia]⟩
    · refine ⟨t₂ + 1 - t₁, by omega, le_rfl, ?_⟩
      have hne : ¬ (t₂ + 1 - t₁ ≤ t₂ - t₁) := by omega
      simp [hne, ha3]

private theorem piterman_run_prio_pos {α : Type} (W : NBW α) (w : ℕ → α) (t : ℕ) :
    1 ≤ ((pitermanGenDPW W).run w t).2 := by
  cases t with
  | zero =>
    change 1 ≤ 2 * W.size + 1; omega
  | succ t =>
    change 1 ≤ (pitermanStep W ((pitermanGenDPW W).run w t).1 (w t)).2
    cases ((pitermanGenDPW W).run w t).1 with
    | none => change 1 ≤ 2 * W.size + 1; omega
    | some tr =>
      simp only [pitermanStep]
      cases (tr.macroSpawn W (w t)).horizMerge W.size |>.pruneEmpty with
      | none => exact le_rfl
      | some t3 => exact le_min (by omega) (by omega)

/-- **Soundness of Piterman's construction**: if `pitermanGenDPW W` accepts `w`, then `W` accepts `w`. -/
theorem pitermanGenDPW_sound {α : Type} (W : NBW α) (w : ℕ → α)
    (hacc : (pitermanGenDPW W).Accepts w) : W.Accepts w := by
  classical
  let run := (pitermanGenDPW W).run w
  have hwf_mono := fun t => piterman_run_wf_mono W w t
  have hbd : ∀ t, 1 ≤ (run t).2 ∧ (run t).2 ≤ 2 * W.size + 1 :=
    fun t => ⟨piterman_run_prio_pos W w t, (hwf_mono t).1.2⟩
  -- Translate max-parity acceptance to min-parity acceptance on `(run t).2`
  have hmin : ∃ q, q % 2 = 0 ∧ (∀ N, ∃ t ≥ N, (run t).2 = q) ∧ (∃ N, ∀ t ≥ N, q ≤ (run t).2) :=
    (min_inf_often_iff_max_flip W.size (fun t => (run t).2) hbd).1 hacc
  obtain ⟨q_min, hqeven, hqinf, t₀, hqbd⟩ := hmin
  have hq_pos : 2 ≤ q_min := by
    obtain ⟨t, _, ht⟩ := hqinf 0
    have := (hbd t).1; omega
  let k := q_min / 2 - 1
  have hq_eq : q_min = 2 * k + 2 := by omega
  have hk_lt_n : k < W.size := by
    obtain ⟨t, _, ht⟩ := hqinf 0
    have := (hbd t).2; omega
  -- Note: `run t` can NEVER be `(none, _)` for any `t`, because `none` stays `none` with odd prio `2n+1`!
  have hsome_all : ∀ t, ∃ tr, (run t).1 = some tr := by
    intro t
    by_contra hnone
    have hnone_t : (run t).1 = none := by
      cases h : (run t).1 with
      | none => rfl
      | some tr => exact absurd ⟨tr, h⟩ hnone
    have hstay : ∀ d, (run (t + 1 + d)).1 = none ∧ (run (t + 1 + d)).2 = 2 * W.size + 1 := by
      intro d
      induction d with
      | zero =>
        change (pitermanStep W (run t).1 (w t)).1 = none ∧ (pitermanStep W (run t).1 (w t)).2 = 2 * W.size + 1
        rw [hnone_t]; exact ⟨rfl, rfl⟩
      | succ d ih =>
        have hstep : run (t + 1 + (d + 1)) = pitermanStep W (run (t + 1 + d)).1 (w (t + 1 + d)) := rfl
        rw [hstep, ih.1]; exact ⟨rfl, rfl⟩
    obtain ⟨t', ht', ht'q⟩ := hqinf (t + 1)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
    have := (hstay d).2
    omega
  -- Helper: get the tree at time `t`
  let T (t : ℕ) : STree := Classical.choose (hsome_all t)
  have hT : ∀ t, (run t).1 = some (T t) := fun t => Classical.choose_spec (hsome_all t)
  have hT_wf : ∀ t, (T t).Valid W.size ∧ (T t).GoodIds ∧ (T t).MonoIds ∧ (T t).id = 0 := fun t => by
    have h1 := (hwf_mono t).1.1 (T t) (hT t)
    have h2 := (hwf_mono t).2 (T t) (hT t)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  -- Build strictly increasing sequence `seq : ℕ → ℕ` of green times `t ≥ t₀ + 1` where `(run t).2 = 2k + 2`!
  let seq : ℕ → ℕ :=
    Nat.rec (Classical.choose (hqinf (t₀ + 1))) (fun _ prev => Classical.choose (hqinf (prev + 1)))
  have hseq_spec : ∀ m, t₀ + 1 ≤ seq m ∧ (run (seq m)).2 = 2 * k + 2 ∧ seq m < seq (m + 1) := by
    have h0 : t₀ + 1 ≤ seq 0 ∧ (run (seq 0)).2 = 2 * k + 2 := by
      have h := Classical.choose_spec (hqinf (t₀ + 1))
      exact ⟨h.1, hq_eq ▸ h.2⟩
    have hstep : ∀ j, seq j + 1 ≤ seq (j + 1) ∧ (run (seq (j + 1))).2 = 2 * k + 2 := fun j => by
      have h := Classical.choose_spec (hqinf (seq j + 1))
      exact ⟨h.1, hq_eq ▸ h.2⟩
    have hge : ∀ j, t₀ + 1 ≤ seq j := by
      intro j
      induction j with
      | zero => exact h0.1
      | succ j ih => exact le_trans ih (by have := (hstep j).1; omega)
    have hgreen : ∀ j, (run (seq j)).2 = 2 * k + 2 := by
      intro j
      cases j with
      | zero => exact h0.2
      | succ j => exact (hstep j).2
    intro m
    exact ⟨hge m, hgreen m, by have := (hstep m).1; omega⟩
  have hseq_mono_lt : ∀ a b, a < b → seq a < seq b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => exact (hseq_spec a).2.2
    | succ d ih =>
      have : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [this]
      exact lt_trans (ih (by omega)) (hseq_spec (a + d + 1)).2.2
  have hseq_mono_le : ∀ a b, a ≤ b → seq a ≤ seq b := fun a b hab =>
    (Nat.lt_or_eq_of_le hab).elim (fun h => le_of_lt (hseq_mono_lt a b h)) (fun h => le_of_eq (congrArg seq h))
  -- At `t = seq 0`, since `(run (seq 0)).2 = 2 * k + 2`, `k ∈ (T (seq 0 - 1)).ids`!
  have hk_in_pred : ∀ t ≥ t₀ + 1, (run t).2 = 2 * k + 2 → k ∈ (T (t - 1)).ids := by
    intro t ht hgt
    have hprev : t = (t - 1) + 1 := by omega
    have hstep : pitermanStep W (some (T (t - 1))) (w (t - 1)) = (some (T t), (run t).2) := by
      have h1 : run t = pitermanStep W (run (t - 1)).1 (w (t - 1)) := by
        conv_lhs => rw [hprev]
        rfl
      rw [hT (t - 1)] at h1
      rw [← h1]
      exact Prod.ext (hT t) rfl
    rw [hgt] at hstep
    simp only [pitermanStep] at hstep
    set t1 := (T (t - 1)).macroSpawn W (w (t - 1))
    set t2 := t1.horizMerge W.size
    cases hpr : t2.pruneEmpty with
    | none => simp [hpr] at hstep
    | some t3 =>
      simp only [hpr, Prod.mk.injEq, Option.some.injEq] at hstep
      set greens := (t3.vertMerge W.size).2
      set e := greens.foldl min W.size
      have he_eq : e = k := by
        have hmin_eq : min (2 * e + 2) (2 * (((List.range (T (t - 1)).nodeCount).filter fun i =>
            decide (i ∉ (t3.vertMerge W.size).1.ids.filter (· < W.size))).foldl min W.size) + 1) =
            2 * k + 2 := hstep.2
        by_cases hle : 2 * e + 2 ≤ 2 * (((List.range (T (t - 1)).nodeCount).filter fun i =>
            decide (i ∉ (t3.vertMerge W.size).1.ids.filter (· < W.size))).foldl min W.size) + 1
        · rw [min_eq_left hle] at hmin_eq; omega
        · rw [min_eq_right (by omega)] at hmin_eq; omega
      have hmem_fold : ∀ (xs : List ℕ) (init : ℕ), xs.foldl min init = init ∨ xs.foldl min init ∈ xs := by
        intro xs; induction xs with
        | nil => intro _; exact Or.inl rfl
        | cons x rest ih =>
          intro init; simp only [List.foldl_cons]
          rcases ih (min init x) with h1 | h2
          · rw [h1]; by_cases hle : init ≤ x
            · exact Or.inl (min_eq_left hle)
            · exact Or.inr (by rw [min_eq_right (le_of_not_ge hle)]; exact List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem x h2)
      have hk_in_g : k ∈ greens := by
        rcases hmem_fold greens W.size with h1 | h2
        · change e = W.size at h1; omega
        · exact he_eq ▸ h2
      have hk_in_t3 : k ∈ t3.ids :=
        (STree.ids_sublist_vertMerge W.size t3).subset (STree.vertMerge_greens_sub_ids W.size t3 k hk_in_g).1
      have hk_in_t1 : k ∈ t1.ids := by
        have h2 := (STree.ids_sublist_pruneEmpty t2 t3 hpr).subset hk_in_t3
        simpa [t2, STree.horizMerge, STree.ids_horizMergeAux] using h2
      have ht_lt : (T (t - 1)).ids.filter (· < W.size) = (T (t - 1)).ids :=
        List.filter_eq_self.2 fun i hi =>
          decide_eq_true (lt_of_lt_of_le ((hT_wf (t - 1)).2.1.2 i hi) ((T (t - 1)).nodeCount_le W.size (hT_wf (t - 1)).1))
      have h1 : k ∈ t1.ids.filter (· < W.size) := List.mem_filter.2 ⟨hk_in_t1, decide_eq_true hk_lt_n⟩
      rwa [← STree.ids_filter_lt_nodup_macroSpawn W (w (t - 1)) (T (t - 1)), ht_lt] at h1
  -- Therefore `k < (T t).nodeCount` and `∃ u, (T t).findSub k = some u` for ALL `t ≥ seq 0 - 1`!
  have hk_all : ∀ t ≥ seq 0 - 1, k < (T t).nodeCount ∧ ∃ u, (T t).findSub k = some u := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero =>
      have hmem : k ∈ (T (seq 0 - 1)).ids := hk_in_pred (seq 0) (hseq_spec 0).1 (hseq_spec 0).2.1
      exact ⟨(hT_wf (seq 0 - 1)).2.1.2 k hmem, (STree.findSub_some_iff k (T (seq 0 - 1))).2 hmem⟩
    | succ d ih =>
      have ht' : t₀ ≤ seq 0 - 1 + d + 1 := by have := (hseq_spec 0).1; omega
      have hp_gt : 2 * k + 1 < (run (seq 0 - 1 + d + 1)).2 := by
        have := hqbd (seq 0 - 1 + d + 1) ht'; omega
      have hstep : pitermanStep W (some (T (seq 0 - 1 + d))) (w (seq 0 - 1 + d)) =
          (some (T (seq 0 - 1 + d + 1)), (run (seq 0 - 1 + d + 1)).2) := by
        have h1 : run (seq 0 - 1 + d + 1) =
            pitermanStep W (run (seq 0 - 1 + d)).1 (w (seq 0 - 1 + d)) := rfl
        rw [hT (seq 0 - 1 + d)] at h1
        rw [← h1]
        exact Prod.ext (hT (seq 0 - 1 + d + 1)) rfl
      obtain ⟨_, u', _, hu', _⟩ := pitermanStep_node_preserved W (T (seq 0 - 1 + d))
        (T (seq 0 - 1 + d + 1)) (w (seq 0 - 1 + d)) (run (seq 0 - 1 + d + 1)).2 k
        (hT_wf _).1 (hT_wf _).2.1 hstep (ih (Nat.le_add_right _ _)).1 hp_gt
      have hmem : k ∈ (T (seq 0 - 1 + d + 1)).ids := (STree.findSub_some_iff k _).1 ⟨u', hu'⟩
      exact ⟨(hT_wf _).2.1.2 k hmem, u', hu'⟩
  let U (t : ℕ) (ht : seq 0 - 1 ≤ t) : STree := Classical.choose (hk_all t ht).2
  have hU : ∀ t (ht : seq 0 - 1 ≤ t), (T t).findSub k = some (U t ht) :=
    fun t ht => Classical.choose_spec (hk_all t ht).2
  have hseq_ge : ∀ m, seq 0 - 1 ≤ seq m := fun m => by
    have := hseq_mono_le 0 m (Nat.zero_le m); omega
  -- At every `seq m`, `U (seq m)` has `children = []`!
  have hU_seq_empty : ∀ m, (U (seq m) (hseq_ge m)).children = [] := by
    intro m
    have hsm_pos : seq 0 - 1 ≤ seq m - 1 := by
      have := hseq_mono_le 0 m (Nat.zero_le m); omega
    have hprev : seq m = (seq m - 1) + 1 := by have := (hseq_spec m).1; omega
    have hstep : pitermanStep W (some (T (seq m - 1))) (w (seq m - 1)) =
        (some (T (seq m)), (run (seq m)).2) := by
      have h1 : run (seq m) = pitermanStep W (run (seq m - 1)).1 (w (seq m - 1)) := by
        conv_lhs => rw [hprev]
        rfl
      rw [hT (seq m - 1)] at h1; rw [← h1]; exact Prod.ext (hT (seq m)) rfl
    have hp_gt : 2 * k + 1 < (run (seq m)).2 := by rw [(hseq_spec m).2.1]; omega
    obtain ⟨_, u', _, hu', _, _, hc, _⟩ := pitermanStep_node_preserved W (T (seq m - 1)) (T (seq m))
      (w (seq m - 1)) (run (seq m)).2 k (hT_wf _).1 (hT_wf _).2.1 hstep (hk_all _ hsm_pos).1 hp_gt
    have heq : u' = U (seq m) (hseq_ge m) := Option.some.inj (hu'.symm.trans (hU (seq m) (hseq_ge m)))
    exact heq ▸ (hc (hseq_spec m).2.1).1
  -- Main segment lemma between `seq m` and `seq (m + 1)`!
  have hseg_green : ∀ m (q₂ : Fin W.size),
      sMem (U (seq (m + 1)) (hseq_ge (m + 1))).label q₂.val = true →
      ∃ q₁ : Fin W.size, sMem (U (seq m) (hseq_ge m)).label q₁.val = true ∧
        NBWSeg W w (seq m) (seq (m + 1)) q₁ q₂ true := by
    intro m
    have hind : ∀ d,
        let ht : seq 0 - 1 ≤ seq m + d := le_trans (hseq_ge m) (Nat.le_add_right _ _)
        (∀ q : Fin W.size, sMem (U (seq m + d) ht).label q.val = true →
          ∃ q₁ : Fin W.size, sMem (U (seq m) (hseq_ge m)).label q₁.val = true ∧
            NBWSeg W w (seq m) (seq m + d) q₁ q false) ∧
        (∀ c ∈ (U (seq m + d) ht).children, ∀ q : Fin W.size, sMem c.label q.val = true →
          ∃ q₁ : Fin W.size, sMem (U (seq m) (hseq_ge m)).label q₁.val = true ∧
            NBWSeg W w (seq m) (seq m + d) q₁ q true) := by
      intro d
      induction d with
      | zero =>
        refine ⟨fun q hq => ⟨q, hq, nbwSeg_refl W w (seq m) q⟩, fun c hc => ?_⟩
        simp [hU_seq_empty m] at hc
      | succ d ih =>
        have ht1 : seq 0 - 1 ≤ seq m + d := le_trans (hseq_ge m) (Nat.le_add_right _ _)
        have ht2 : seq 0 - 1 ≤ seq m + (d + 1) := le_trans (hseq_ge m) (Nat.le_add_right _ _)
        have hp_gt : 2 * k + 1 < (run (seq m + d + 1)).2 := by
          have := hqbd (seq m + d + 1) (by have := (hseq_spec m).1; omega); omega
        have hstep : pitermanStep W (some (T (seq m + d))) (w (seq m + d)) =
            (some (T (seq m + d + 1)), (run (seq m + d + 1)).2) := by
          have h1 : run (seq m + d + 1) = pitermanStep W (run (seq m + d)).1 (w (seq m + d)) := rfl
          rw [hT (seq m + d)] at h1; rw [← h1]; exact Prod.ext (hT (seq m + d + 1)) rfl
        obtain ⟨u, u', hu, hu', ha, hb, _, _⟩ := pitermanStep_node_preserved W (T (seq m + d))
          (T (seq m + d + 1)) (w (seq m + d)) (run (seq m + d + 1)).2 k
          (hT_wf _).1 (hT_wf _).2.1 hstep (hk_all _ ht1).1 hp_gt
        have hueq : u = U (seq m + d) ht1 := Option.some.inj (hu.symm.trans (hU _ ht1))
        have hu'eq : u' = U (seq m + (d + 1)) ht2 := Option.some.inj (hu'.symm.trans (hU _ ht2))
        subst hueq; subst hu'eq
        refine ⟨fun q hq => ?_, fun c' hc' q hq => ?_⟩
        · obtain ⟨q₀, hq₀, htr⟩ := ha q hq
          obtain ⟨q₁, hq₁, hseg⟩ := ih.1 q₀ hq₀
          exact ⟨q₁, hq₁, nbwSeg_step W w (Nat.le_add_right _ _) hseg htr (fun h => by cases h)⟩
        · rcases hb c' hc' q hq with ⟨haccq, q₀, hq₀, htr⟩ | ⟨c, hc, q₀, hq₀, htr⟩
          · obtain ⟨q₁, hq₁, hseg⟩ := ih.1 q₀ hq₀
            exact ⟨q₁, hq₁, nbwSeg_step W w (Nat.le_add_right _ _) hseg htr (fun _ => Or.inr haccq)⟩
          · obtain ⟨q₁, hq₁, hseg⟩ := ih.2 c hc q₀ hq₀
            exact ⟨q₁, hq₁, nbwSeg_step W w (Nat.le_add_right _ _) hseg htr (fun _ => Or.inl rfl)⟩
    let d := seq (m + 1) - seq m - 1
    have hd_eq : seq m + d + 1 = seq (m + 1) := by have := (hseq_spec m).2.2; omega
    have ht1 : seq 0 - 1 ≤ seq m + d := le_trans (hseq_ge m) (Nat.le_add_right _ _)
    have hp_gt : 2 * k + 1 < (run (seq (m + 1))).2 := by rw [(hseq_spec (m + 1)).2.1]; omega
    have hstep : pitermanStep W (some (T (seq m + d))) (w (seq m + d)) =
        (some (T (seq (m + 1))), (run (seq (m + 1))).2) := by
      have h1 : run (seq m + d + 1) = pitermanStep W (run (seq m + d)).1 (w (seq m + d)) := rfl
      rw [hd_eq, hT (seq m + d)] at h1; rw [← h1]; exact Prod.ext (hT (seq (m + 1))) rfl
    obtain ⟨u, u', hu, hu', _, _, hc, _⟩ := pitermanStep_node_preserved W (T (seq m + d))
      (T (seq (m + 1))) (w (seq m + d)) (run (seq (m + 1))).2 k
      (hT_wf _).1 (hT_wf _).2.1 hstep (hk_all _ ht1).1 hp_gt
    have hueq : u = U (seq m + d) ht1 := Option.some.inj (hu.symm.trans (hU _ ht1))
    have hu'eq : u' = U (seq (m + 1)) (hseq_ge (m + 1)) := Option.some.inj (hu'.symm.trans (hU _ (hseq_ge (m + 1))))
    subst hueq; subst hu'eq
    intro q₂ hq₂
    rcases (hc (hseq_spec (m + 1)).2.1).2 q₂ hq₂ with ⟨haccq, q₀, hq₀, htr⟩ | ⟨c, hc_mem, q₀, hq₀, htr⟩
    · obtain ⟨q₁, hq₁, hseg⟩ := (hind d).1 q₀ hq₀
      exact ⟨q₁, hq₁, hd_eq ▸ nbwSeg_step W w (Nat.le_add_right _ _) hseg htr (fun _ => Or.inr haccq)⟩
    · obtain ⟨q₁, hq₁, hseg⟩ := (hind d).2 c hc_mem q₀ hq₀
      exact ⟨q₁, hq₁, hd_eq ▸ nbwSeg_step W w (Nat.le_add_right _ _) hseg htr (fun _ => Or.inl rfl)⟩
  -- Apply König's lemma to `Reach m q := sMem (U (seq m)).label q.val = true`!
  have hU_nonempty : ∀ m, ∃ q : Fin W.size, sMem (U (seq m) (hseq_ge m)).label q.val = true := fun m => by
    have hv := STree.findSub_valid W.size k (T (seq m)) (hT_wf (seq m)).1 _ (hU (seq m) (hseq_ge m))
    cases h : U (seq m) (hseq_ge m) with
    | node _ L _ =>
      rw [h] at hv
      simp only [STree.Valid] at hv
      obtain ⟨q, hq, hqm⟩ := hv.2.1
      exact ⟨⟨q, hq⟩, hqm⟩
  obtain ⟨f, hf_reach, hf_step⟩ := konig_fin
    (fun m q => sMem (U (seq m) (hseq_ge m)).label q.val = true)
    (fun m q₁ q₂ => NBWSeg W w (seq m) (seq (m + 1)) q₁ q₂ true)
    hU_nonempty hseg_green
  -- Also trace `f 0 ∈ (U (seq 0)).label ⊆ (T (seq 0)).label` back to `W.init`!
  have hprefix : ∀ t (q : Fin W.size), sMem (T t).label q.val = true →
      ∃ q₀ ∈ W.init, NBWSeg W w 0 t q₀ q false := by
    intro t
    induction t with
    | zero =>
      intro q hq
      have h0 : (run 0).1 = some (T 0) := hT 0
      simp only [run, GenDPW.run, pitermanGenDPW] at h0
      by_cases hemp : sIsEmpty (sOfList W.size W.init) = true
      · simp [hemp] at h0
      · have hempf := Bool.eq_false_iff.2 hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h0
        rw [← h0] at hq
        exact ⟨q, (sMem_sOfList W.init q).1 hq, nbwSeg_refl W w 0 q⟩
    | succ t ih =>
      intro q hq
      have hstep : pitermanStep W (some (T t)) (w t) = (some (T (t + 1)), (run (t + 1)).2) := by
        have h1 : run (t + 1) = pitermanStep W (run t).1 (w t) := rfl
        rw [hT t] at h1; rw [← h1]; exact Prod.ext (hT (t + 1)) rfl
      have hpost : ∃ q₀ : Fin W.size, sMem (T t).label q₀.val = true ∧ q ∈ W.trans q₀ (w t) := by
        have h1 : (T (t + 1)).label = sPost W (T t).label (w t) := by
          simp only [pitermanStep] at hstep
          set t1 := (T t).macroSpawn W (w t)
          set t2 := t1.horizMerge W.size
          cases hpr : t2.pruneEmpty with
          | none => simp [hpr] at hstep
          | some t3 =>
            simp only [hpr, Prod.mk.injEq, Option.some.injEq] at hstep
            rw [← hstep.1, STree.compact_label, STree.vertMerge_label,
              STree.pruneEmpty_label t2 t3 hpr]
            have hdiff : sDiff (sPost W (T t).label (w t)) (sEmpty W.size) = sPost W (T t).label (w t) := by
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              have hjn : j < W.size := by simpa using hj2
              rw [← sMem_eq_getElem hj1, ← sMem_eq_getElem hj2,
                sMem_sDiff (length_sPost W (T t).label (w t)) (length_sEmpty W.size) hjn, sMem_sEmpty]
              simp
            simp only [t2, STree.horizMerge, STree.horizMergeAux_label, t1, STree.macroSpawn_label, hdiff]
        rw [h1] at hq
        exact (sMem_sPost W (T t).label (w t) q).1 hq
      obtain ⟨q', hq', htr⟩ := hpost
      obtain ⟨q₀, hq₀, hseg⟩ := ih q' hq'
      exact ⟨q₀, hq₀, nbwSeg_step W w (Nat.zero_le t) hseg htr (fun h => by cases h)⟩
  have hf0_root : sMem (T (seq 0)).label (f 0).val = true :=
    STree.findSub_label_sub W.size k (T (seq 0)) (U (seq 0) (hseq_ge 0))
      (hT_wf (seq 0)).1 (hU (seq 0) (hseq_ge 0)) (f 0).val (f 0).isLt (hf_reach 0)
  obtain ⟨q₀, hq₀_init, π₀, hπ₀_0, hπ₀_end, hπ₀_step, _⟩ := hprefix (seq 0) (f 0) hf0_root
  choose π_seg hπ_seg using hf_step
  have hseq_unb : ∀ t, ∃ m, t < seq m := fun t => by
    induction t with
    | zero => exact ⟨0, by have := (hseq_spec 0).1; omega⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, by have := (hseq_spec m).2.2; omega⟩
  let idxOf (t : ℕ) : ℕ := @Nat.find (fun n => t < seq n) (fun n => Nat.decLt t (seq n)) (hseq_unb t) - 1
  have hidxOf_spec : ∀ t, seq 0 ≤ t → seq (idxOf t) ≤ t ∧ t < seq (idxOf t + 1) := by
    intro t ht
    let r := @Nat.find (fun n => t < seq n) (fun n => Nat.decLt t (seq n)) (hseq_unb t)
    have hr : t < seq r := @Nat.find_spec (fun n => t < seq n) (fun n => Nat.decLt t (seq n)) (hseq_unb t)
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr; omega
    have hprev : ¬ (t < seq (r - 1)) :=
      @Nat.find_min (fun n => t < seq n) (fun n => Nat.decLt t (seq n)) (hseq_unb t) (r - 1) (by omega)
    have hr_eq : idxOf t + 1 = r := by show r - 1 + 1 = r; omega
    exact ⟨by show seq (r - 1) ≤ t; omega, hr_eq ▸ hr⟩
  have hidxOf_unique : ∀ t m, seq m ≤ t → t < seq (m + 1) → idxOf t = m := by
    intro t m hm1 hm2
    have hge0 : seq 0 ≤ t := le_trans (hseq_mono_le 0 m (Nat.zero_le m)) hm1
    have ⟨ha1, ha2⟩ := hidxOf_spec t hge0
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hseq_mono_le (idxOf t + 1) m (by omega); omega
    · have := hseq_mono_le (m + 1) (idxOf t) (by omega); omega
  let ρ (t : ℕ) : Fin W.size :=
    @ite _ (t < seq 0) (Nat.decLt t (seq 0)) (π₀ t) (π_seg (idxOf t) (t - seq (idxOf t)))
  have hρ_lt : ∀ t, t < seq 0 → ρ t = π₀ t := fun t ht => by
    simp only [ρ, ht, ↓reduceIte]
  have hρ_ge : ∀ t, seq 0 ≤ t → ρ t = π_seg (idxOf t) (t - seq (idxOf t)) := fun t ht => by
    have hnot : ¬ (t < seq 0) := by omega
    simp only [ρ, hnot, ↓reduceIte]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · have h0 : 0 < seq 0 := by have := (hseq_spec 0).1; omega
    rw [hρ_lt 0 h0, hπ₀_0]; exact hq₀_init
  · intro t
    rcases Nat.lt_trichotomy (t + 1) (seq 0) with hlt0 | heq0 | hgt0
    · rw [hρ_lt (t + 1) hlt0, hρ_lt t (by omega)]
      have htr0 := hπ₀_step t (by omega)
      simpa using htr0
    · rw [hρ_ge (t + 1) (by omega), hρ_lt t (by omega)]
      have hidx0 : idxOf (t + 1) = 0 := hidxOf_unique (t + 1) 0 (by omega) (by have := (hseq_spec 0).2.2; omega)
      rw [hidx0, heq0, Nat.sub_self, (hπ_seg 0).1]
      have htr0 := hπ₀_step t (by omega)
      have hpi_end : π₀ (t + 1) = f 0 := by
        rw [Nat.sub_zero, ← heq0] at hπ₀_end; exact hπ₀_end
      rw [hpi_end, Nat.zero_add] at htr0
      exact htr0
    · have hge0 : seq 0 ≤ t := by omega
      rw [hρ_ge (t + 1) (by omega), hρ_ge t hge0]
      set m := idxOf t
      have ⟨hm1, hm2⟩ := hidxOf_spec t hge0
      change seq m ≤ t at hm1
      change t < seq (m + 1) at hm2
      by_cases hlt_m : t + 1 < seq (m + 1)
      · have hidx_eq : idxOf (t + 1) = m := hidxOf_unique (t + 1) m (by omega) hlt_m
        rw [hidx_eq]
        have hsub : t + 1 - seq m = (t - seq m) + 1 := by omega
        rw [hsub]
        have htrm := (hπ_seg m).2.2.1 (t - seq m) (by omega)
        have hadd : seq m + (t - seq m) = t := by omega
        rwa [hadd] at htrm
      · have heq_m : t + 1 = seq (m + 1) := by omega
        have hidx_eq : idxOf (t + 1) = m + 1 :=
          hidxOf_unique (t + 1) (m + 1) (by omega) (by have := (hseq_spec (m + 1)).2.2; omega)
        rw [hidx_eq, heq_m, Nat.sub_self, (hπ_seg (m + 1)).1]
        have htrm := (hπ_seg m).2.2.1 (t - seq m) (by omega)
        have hadd : seq m + (t - seq m) = t := by omega
        have hsub : t - seq m + 1 = seq (m + 1) - seq m := by omega
        rw [hadd, hsub, (hπ_seg m).2.1] at htrm
        exact htrm
  · intro N
    obtain ⟨m, hm⟩ := hseq_unb N
    obtain ⟨i, hi1, hi2, hia⟩ := (hπ_seg m).2.2.2 rfl
    refine ⟨seq m + i, by omega, ?_⟩
    have hge0 : seq 0 ≤ seq m + i := le_trans (hseq_mono_le 0 m (Nat.zero_le m)) (Nat.le_add_right _ _)
    rw [hρ_ge (seq m + i) hge0]
    by_cases hlt_end : seq m + i < seq (m + 1)
    · have hidx_eq : idxOf (seq m + i) = m := hidxOf_unique (seq m + i) m (Nat.le_add_right _ _) hlt_end
      rw [hidx_eq, Nat.add_sub_cancel_left]; exact hia
    · have heq_end : seq m + i = seq (m + 1) := by omega
      have hidx_eq : idxOf (seq m + i) = m + 1 :=
        hidxOf_unique (seq m + i) (m + 1) (by omega) (by have := (hseq_spec (m + 1)).2.2; omega)
      rw [hidx_eq, heq_end, Nat.sub_self, (hπ_seg (m + 1)).1]
      have hi_eq : i = seq (m + 1) - seq m := by omega
      rw [hi_eq, (hπ_seg m).2.1] at hia
      exact hia

/-- **Completeness of Piterman's construction**: if `W` accepts `w`, then `pitermanGenDPW W` accepts `w`. -/
theorem pitermanGenDPW_complete {α : Type} (W : NBW α) (w : ℕ → α)
    (hacc : W.Accepts w) : (pitermanGenDPW W).Accepts w := by
  classical
  obtain ⟨ρ, hρ0, hρstep, hρacc⟩ := hacc
  let run := (pitermanGenDPW W).run w
  have hwf_mono := fun t => piterman_run_wf_mono W w t
  have hbd : ∀ t, 1 ≤ (run t).2 ∧ (run t).2 ≤ 2 * W.size + 1 :=
    fun t => ⟨piterman_run_prio_pos W w t, (hwf_mono t).1.2⟩
  -- First, by induction on `t` using `pitermanStep_root`, the tree is ALWAYS `some tr_t` with `ρ t ∈ tr_t.label`
  -- and `1 < (run (t + 1)).2`!
  have hroot_track : ∀ t, ∃ tr, (run t).1 = some tr ∧ sMem tr.label (ρ t).val = true := by
    intro t
    induction t with
    | zero =>
      have hmem0 : sMem (sOfList W.size W.init) (ρ 0).val = true := (sMem_sOfList W.init (ρ 0)).2 hρ0
      have hne0 : sIsEmpty (sOfList W.size W.init) = false := by
        rw [Bool.eq_false_iff]; intro hemp
        have := (sIsEmpty_iff (length_sOfList W.size W.init)).1 hemp (ρ 0).val (ρ 0).isLt
        rw [hmem0] at this; cases this
      refine ⟨.node 0 (sOfList W.size W.init) [], ?_, hmem0⟩
      simp [run, GenDPW.run, pitermanGenDPW, hne0]
    | succ t ih =>
      obtain ⟨tr, htr, hmem⟩ := ih
      have hval := ((hwf_mono t).1.1 tr htr).1
      have hgood := ((hwf_mono t).1.1 tr htr).2
      have hrid := ((hwf_mono t).2 tr htr).2
      obtain ⟨tr', p', hstep, _, hmem', _⟩ :=
        pitermanStep_root W tr (w t) hval hgood hrid (ρ t) (ρ (t + 1)) hmem (hρstep t)
      have hr : run (t + 1) = (some tr', p') := by
        change pitermanStep W (run t).1 (w t) = (some tr', p')
        rw [htr]; exact hstep
      exact ⟨tr', by rw [hr], hmem'⟩
  have hp_gt1 : ∀ t, 1 < (run (t + 1)).2 := fun t => by
    obtain ⟨tr, htr, hmem⟩ := hroot_track t
    have hval := ((hwf_mono t).1.1 tr htr).1
    have hgood := ((hwf_mono t).1.1 tr htr).2
    have hrid := ((hwf_mono t).2 tr htr).2
    obtain ⟨tr', p', hstep, _, _, hgt1⟩ :=
      pitermanStep_root W tr (w t) hval hgood hrid (ρ t) (ρ (t + 1)) hmem (hρstep t)
    have hr : run (t + 1) = (some tr', p') := by
      change pitermanStep W (run t).1 (w t) = (some tr', p')
      rw [htr]; exact hstep
    rw [hr]; exact hgt1
  -- Now argue by contradiction!
  by_contra hnot_acc
  obtain ⟨P, hP_le, hP_inf, t₀, hP_bd⟩ := exists_min_inf_often (2 * W.size + 1)
    (fun t => (run (t + 1)).2) (fun t => (hbd (t + 1)).2)
  have hP_odd : P % 2 = 1 := by
    by_contra hnot_odd
    have hPeven : P % 2 = 0 := by omega
    apply hnot_acc
    exact (min_inf_often_iff_max_flip W.size (fun t => (run t).2) hbd).2
      ⟨P, hPeven, fun N => by
        obtain ⟨t, htN, htP⟩ := hP_inf N
        exact ⟨t + 1, by omega, htP⟩,
       t₀ + 1, fun t ht => by
        have h1 : t = (t - 1) + 1 := by omega
        rw [h1]; exact hP_bd (t - 1) (by omega)⟩
  have hP_gt1 : 1 < P := by
    obtain ⟨t, _, ht⟩ := hP_inf 0
    exact ht ▸ hp_gt1 t
  let M := P / 2
  have hP_eq : P = 2 * M + 1 := by omega
  have hM_pos : 0 < M := by omega
  -- Define `Tracked k` for `k < M`
  let Tracked (k : ℕ) : Prop :=
    ∃ t₁ ≥ t₀, ∀ t ≥ t₁, ∃ tr u, (run t).1 = some tr ∧ tr.findSub k = some u ∧
      sMem u.label (ρ t).val = true
  have hTracked0 : Tracked 0 := by
    refine ⟨t₀, le_rfl, fun t _ => ?_⟩
    obtain ⟨tr, htr, hmem⟩ := hroot_track t
    have hrid := ((hwf_mono t).2 tr htr).2
    have hfind : tr.findSub 0 = some tr := by
      cases h : tr with | node i L cs =>
        rw [h] at hrid; simp only [STree.id] at hrid; subst hrid
        simp [STree.findSub_eq]
    exact ⟨tr, tr, htr, hfind, hmem⟩
  -- Pick the LARGEST `v < M` such that `Tracked v` holds!
  have hex_max : ∃ v < M, Tracked v ∧ ∀ v' < M, v < v' → ¬ Tracked v' := by
    have haux : ∀ m ≤ M, (∃ v < m, Tracked v) → ∃ v < m, Tracked v ∧ ∀ v' < m, v < v' → ¬ Tracked v' := by
      intro m
      induction m with
      | zero => intro _ ⟨v, hv, _⟩; omega
      | succ m ih =>
        intro hm hex
        by_cases htm : Tracked m
        · exact ⟨m, Nat.lt_succ_self m, htm, fun v' hv' hgt => by omega⟩
        · have hex' : ∃ v < m, Tracked v := by
            obtain ⟨v, hv, htv⟩ := hex
            by_cases hveq : v = m
            · exact absurd (hveq ▸ htv) htm
            · exact ⟨v, by omega, htv⟩
          obtain ⟨v, hv, htv, hmax⟩ := ih (by omega) hex'
          refine ⟨v, Nat.lt_succ_of_lt hv, htv, fun v' hv' hgt => ?_⟩
          by_cases hv'eq : v' = m
          · exact hv'eq ▸ htm
          · exact hmax v' (by omega) hgt
    exact haux M le_rfl ⟨0, hM_pos, hTracked0⟩
  obtain ⟨v, hv_lt, ⟨t₁, ht₁_ge, hv_track⟩, hv_max⟩ := hex_max
  -- Pick `t₂ ≥ t₁` such that `W.acc (ρ (t₂ + 1)) = true`!
  obtain ⟨t_acc, ht_acc_ge, ht_acc⟩ := hρacc (t₁ + 1)
  let t₂ := t_acc - 1
  have ht₂_ge : t₁ ≤ t₂ := by omega
  have ht₂_acc : W.acc (ρ (t₂ + 1)) = true := by
    have : t₂ + 1 = t_acc := by omega
    rw [this]; exact ht_acc
  -- Helper: get `tr_t, u_t` for `t ≥ t₁`
  let Tr (t : ℕ) (ht : t₁ ≤ t) : STree := Classical.choose (hv_track t ht)
  let Uv (t : ℕ) (ht : t₁ ≤ t) : STree := Classical.choose (Classical.choose_spec (hv_track t ht))
  have hTrUv : ∀ t (ht : t₁ ≤ t), (run t).1 = some (Tr t ht) ∧ (Tr t ht).findSub v = some (Uv t ht) ∧
      sMem (Uv t ht).label (ρ t).val = true :=
    fun t ht => Classical.choose_spec (Classical.choose_spec (hv_track t ht))
  -- For any `t ≥ t₁`, `2 * v + 2 < (run (t + 1)).2`!
  have hv_no_green : ∀ t ≥ t₁, 2 * v + 2 < (run (t + 1)).2 := fun t ht => by
    have := hP_bd t (le_trans ht₁_ge ht); omega
  -- At `t₂`: `(ρ (t₂ + 1))` enters some child of `Uv (t₂ + 1)` by `pitermanStep_node_preserved` (d1)!
  have hchild_start : ∃ (j : ℕ) (hj : j < (Uv (t₂ + 1) (by omega)).children.length),
      sMem (Uv (t₂ + 1) (by omega)).children[j].label (ρ (t₂ + 1)).val = true := by
    have ⟨htr, huv, _⟩ := hTrUv t₂ ht₂_ge
    have ⟨htr', huv', hmem'⟩ := hTrUv (t₂ + 1) (by omega)
    have hwf := (hwf_mono t₂).1.1 (Tr t₂ ht₂_ge) htr
    have hv_lt_nc : v < (Tr t₂ ht₂_ge).nodeCount :=
      hwf.2.2 v ((STree.findSub_some_iff v _).1 ⟨_, huv⟩)
    have hstep : pitermanStep W (some (Tr t₂ ht₂_ge)) (w t₂) =
        (some (Tr (t₂ + 1) (by omega)), (run (t₂ + 1)).2) := by
      have h1 : run (t₂ + 1) = pitermanStep W (run t₂).1 (w t₂) := rfl
      rw [htr] at h1; rw [← h1]; exact Prod.ext htr' rfl
    have hp2 := hv_no_green t₂ ht₂_ge
    obtain ⟨u, u', hu, hu', _, _, _, hd⟩ := pitermanStep_node_preserved W (Tr t₂ ht₂_ge)
      (Tr (t₂ + 1) (by omega)) (w t₂) (run (t₂ + 1)).2 v hwf.1 hwf.2 hstep hv_lt_nc (by omega)
    have hu'eq : u' = Uv (t₂ + 1) (by omega) := Option.some.inj (hu'.symm.trans huv')
    subst hu'eq
    exact (hd hp2).1 (ρ (t₂ + 1)) hmem' ht₂_acc
  -- Step function for child index tracking at `t ≥ t₂ + 1`!
  have hchild_step : ∀ (d : ℕ) (j : ℕ) (hj : j < (Uv (t₂ + 1 + d) (by omega)).children.length),
      sMem (Uv (t₂ + 1 + d) (by omega)).children[j].label (ρ (t₂ + 1 + d)).val = true →
      ∃ (j' : ℕ) (hj' : j' < (Uv (t₂ + 1 + (d + 1)) (by omega)).children.length),
        j' ≤ j ∧
        sMem (Uv (t₂ + 1 + (d + 1)) (by omega)).children[j'].label (ρ (t₂ + 1 + (d + 1))).val = true ∧
        (j' = j →
          (Uv (t₂ + 1 + (d + 1)) (by omega)).children[j'].id ≤ (Uv (t₂ + 1 + d) (by omega)).children[j].id ∧
          ((Uv (t₂ + 1 + (d + 1)) (by omega)).children[j'].id = (Uv (t₂ + 1 + d) (by omega)).children[j].id →
            (run (t₂ + 1 + d + 1)).2 % 2 = 1 →
            2 * (Uv (t₂ + 1 + d) (by omega)).children[j].id + 1 < (run (t₂ + 1 + d + 1)).2)) := by
    intro d j hj hmem
    have ⟨htr, huv, _⟩ := hTrUv (t₂ + 1 + d) (by omega)
    have ⟨htr', huv', hmem'⟩ := hTrUv (t₂ + 1 + (d + 1)) (by omega)
    have hwf := (hwf_mono (t₂ + 1 + d)).1.1 (Tr (t₂ + 1 + d) (by omega)) htr
    have hv_lt_nc : v < (Tr (t₂ + 1 + d) (by omega)).nodeCount :=
      hwf.2.2 v ((STree.findSub_some_iff v _).1 ⟨_, huv⟩)
    have hstep : pitermanStep W (some (Tr (t₂ + 1 + d) (by omega))) (w (t₂ + 1 + d)) =
        (some (Tr (t₂ + 1 + (d + 1)) (by omega)), (run (t₂ + 1 + d + 1)).2) := by
      have h1 : run (t₂ + 1 + d + 1) = pitermanStep W (run (t₂ + 1 + d)).1 (w (t₂ + 1 + d)) := rfl
      rw [htr] at h1; rw [← h1]; exact Prod.ext htr' rfl
    have hp2 := hv_no_green (t₂ + 1 + d) (by omega)
    obtain ⟨u, u', hu, hu', _, _, _, hd⟩ := pitermanStep_node_preserved W (Tr (t₂ + 1 + d) (by omega))
      (Tr (t₂ + 1 + (d + 1)) (by omega)) (w (t₂ + 1 + d)) (run (t₂ + 1 + d + 1)).2 v
      hwf.1 hwf.2 hstep hv_lt_nc (by omega)
    have hueq : u = Uv (t₂ + 1 + d) (by omega) := Option.some.inj (hu.symm.trans huv)
    have hu'eq : u' = Uv (t₂ + 1 + (d + 1)) (by omega) := Option.some.inj (hu'.symm.trans huv')
    subst hueq; subst hu'eq
    exact (hd hp2).2 j hj (ρ (t₂ + 1 + d)) (ρ (t₂ + 1 + (d + 1))) hmem (hρstep (t₂ + 1 + d)) hmem'
  -- Build the sequence of tracked child indices `jSeq d` using `Nat.rec`!
  let jSeq : (d : ℕ) → { j : ℕ // ∃ (hj : j < (Uv (t₂ + 1 + d) (by omega)).children.length),
      sMem (Uv (t₂ + 1 + d) (by omega)).children[j].label (ρ (t₂ + 1 + d)).val = true } :=
    Nat.rec
      ⟨Classical.choose hchild_start, Classical.choose_spec hchild_start⟩
      (fun d prev =>
        let hex := hchild_step d prev.1 prev.2.1 prev.2.2
        ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2.1⟩)
  have hjSeq_dec : ∀ d, (jSeq (d + 1)).1 ≤ (jSeq d).1 := fun d =>
    (Classical.choose_spec (hchild_step d (jSeq d).1 (jSeq d).2.1 (jSeq d).2.2)).2.1
  have hjSeq_id : ∀ d, (jSeq (d + 1)).1 = (jSeq d).1 →
      ((Uv (t₂ + 1 + (d + 1)) (by omega)).children[(jSeq (d + 1)).1]'((jSeq (d + 1)).2.1)).id ≤
      ((Uv (t₂ + 1 + d) (by omega)).children[(jSeq d).1]'((jSeq d).2.1)).id ∧
      (((Uv (t₂ + 1 + (d + 1)) (by omega)).children[(jSeq (d + 1)).1]'((jSeq (d + 1)).2.1)).id =
        ((Uv (t₂ + 1 + d) (by omega)).children[(jSeq d).1]'((jSeq d).2.1)).id →
        (run (t₂ + 1 + d + 1)).2 % 2 = 1 →
        2 * ((Uv (t₂ + 1 + d) (by omega)).children[(jSeq d).1]'((jSeq d).2.1)).id + 1 <
          (run (t₂ + 1 + d + 1)).2) := fun d heq =>
    (Classical.choose_spec (hchild_step d (jSeq d).1 (jSeq d).2.1 (jSeq d).2.2)).2.2.2 heq
  -- `jSeq` is eventually constant after `d₁`!
  obtain ⟨d₁, hd₁⟩ := nonincreasing_eventually_const (fun d => (jSeq d).1) hjSeq_dec
  -- After `d₁`, the child ID `idSeq d` is non-increasing, hence eventually constant after `d₂`!
  let idSeq (d : ℕ) : ℕ :=
    ((Uv (t₂ + 1 + (d₁ + d)) (by omega)).children[(jSeq (d₁ + d)).1]'((jSeq (d₁ + d)).2.1)).id
  have hidSeq_dec : ∀ d, idSeq (d + 1) ≤ idSeq d := fun d => by
    have heq : (jSeq (d₁ + d + 1)).1 = (jSeq (d₁ + d)).1 := by
      rw [hd₁ (d₁ + d + 1) (by omega), hd₁ (d₁ + d) (by omega)]
    exact (hjSeq_id (d₁ + d) heq).1
  obtain ⟨d₂, hd₂⟩ := nonincreasing_eventually_const idSeq hidSeq_dec
  let cStar := idSeq d₂
  let tStar := t₂ + 1 + (d₁ + d₂)
  -- 1) `v < cStar` by `MonoIds` of `Uv tStar`!
  have hv_lt_c : v < cStar := by
    have ⟨htr, huv, _⟩ := hTrUv tStar (by omega)
    have hmono := ((hwf_mono tStar).2 (Tr tStar (by omega)) htr).1
    have hmono_u := STree.monoIds_findSub v (Tr tStar (by omega)) (Uv tStar (by omega)) hmono huv
    have hvid : (Uv tStar (by omega)).id = v := STree.findSub_id_eq v _ _ huv
    let c0 := (Uv tStar (by omega)).children[(jSeq (d₁ + d₂)).1]'((jSeq (d₁ + d₂)).2.1)
    have hmem_c : c0 ∈ (Uv tStar (by omega)).children := List.getElem_mem (jSeq (d₁ + d₂)).2.1
    cases h : Uv tStar (by omega) with
    | node ui uL ucs =>
      rw [h] at hmono_u hvid hmem_c
      simp only [STree.MonoIds, STree.id, STree.children] at hmono_u hvid hmem_c
      rw [← hvid]
      exact hmono_u.1 c0 hmem_c
  -- 2) `cStar < M` because `(run (t + 1)).2 = 2 * M + 1` occurs at some `t ≥ tStar`!
  have hc_lt_M : cStar < M := by
    obtain ⟨t, ht_ge, ht_P⟩ := hP_inf tStar
    obtain ⟨e, he_eq⟩ := Nat.exists_eq_add_of_le ht_ge
    have heq_j : (jSeq (d₁ + (d₂ + e) + 1)).1 = (jSeq (d₁ + (d₂ + e))).1 := by
      rw [hd₁ (d₁ + (d₂ + e) + 1) (by omega), hd₁ (d₁ + (d₂ + e)) (by omega)]
    have hpair := hjSeq_id (d₁ + (d₂ + e)) heq_j
    have hstay : idSeq (d₂ + e + 1) = idSeq (d₂ + e) := by
      rw [hd₂ (d₂ + e + 1) (by omega), hd₂ (d₂ + e) (by omega)]
    have htime : t₂ + 1 + (d₁ + (d₂ + e)) = t := by omega
    have hodd : (run (t₂ + 1 + (d₁ + (d₂ + e)) + 1)).2 % 2 = 1 := by
      rw [htime, ht_P]; exact hP_odd
    have hstay' : ((Uv (t₂ + 1 + (d₁ + (d₂ + e) + 1)) (by omega)).children[(jSeq (d₁ + (d₂ + e) + 1)).1]'((jSeq (d₁ + (d₂ + e) + 1)).2.1)).id =
        ((Uv (t₂ + 1 + (d₁ + (d₂ + e))) (by omega)).children[(jSeq (d₁ + (d₂ + e))).1]'((jSeq (d₁ + (d₂ + e))).2.1)).id := by
      have harg : d₁ + (d₂ + e + 1) = d₁ + (d₂ + e) + 1 := by omega
      have hjeq : (jSeq (d₁ + (d₂ + e + 1))).1 = (jSeq (d₁ + (d₂ + e) + 1)).1 :=
        congrArg (fun x => (jSeq x).1) harg
      have h1 : idSeq (d₂ + e + 1) =
          ((Uv (t₂ + 1 + (d₁ + (d₂ + e) + 1)) (by omega)).children[(jSeq (d₁ + (d₂ + e) + 1)).1]'((jSeq (d₁ + (d₂ + e) + 1)).2.1)).id := by
        simp only [idSeq, harg, hjeq]
      exact h1.symm.trans hstay
    have hlt := hpair.2 hstay' hodd
    have hcid_eq : ((Uv (t₂ + 1 + (d₁ + (d₂ + e))) (by omega)).children[(jSeq (d₁ + (d₂ + e))).1]'((jSeq (d₁ + (d₂ + e))).2.1)).id = cStar :=
      hd₂ (d₂ + e) (by omega)
    rw [hcid_eq, htime, ht_P, hP_eq] at hlt
    omega
  -- 3) `Tracked cStar` holds starting from `tStar`!
  have hTracked_c : Tracked cStar := by
    refine ⟨tStar, by omega, fun t ht => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
    have htime : tStar + e = t₂ + 1 + (d₁ + (d₂ + e)) := by omega
    have ⟨htr, huv, _⟩ := hTrUv (tStar + e) (by omega)
    have hwf := (hwf_mono (tStar + e)).1.1 (Tr (tStar + e) (by omega)) htr
    let child := (Uv (t₂ + 1 + (d₁ + (d₂ + e))) (by omega)).children[(jSeq (d₁ + (d₂ + e))).1]'((jSeq (d₁ + (d₂ + e))).2.1)
    have hchild_mem : child ∈ (Uv (tStar + e) (by omega)).children := by
      have := List.getElem_mem (jSeq (d₁ + (d₂ + e))).2.1
      simpa [child, htime] using this
    have hchild_id : child.id = cStar := hd₂ (d₂ + e) (by omega)
    have hchild_find : (Tr (tStar + e) (by omega)).findSub cStar = some child := by
      have huv' : (Tr (tStar + e) (by omega)).findSub (Uv (tStar + e) (by omega)).id =
          some (Uv (tStar + e) (by omega)) := by
        rw [STree.findSub_id_eq v _ _ huv]; exact huv
      have h1 := (STree.findSub_props (Tr (tStar + e) (by omega)) hwf.2.1 (Uv (tStar + e) (by omega))
        huv').1 child hchild_mem
      rw [← hchild_id]; exact h1.1
    have hchild_lab : sMem child.label (ρ (tStar + e)).val = true := by
      simpa [child, htime] using (jSeq (d₁ + (d₂ + e))).2.2
    exact ⟨Tr (tStar + e) (by omega), child, htr, hchild_find, hchild_lab⟩
  -- Contradiction with maximality of `v < M`!
  exact hv_max cStar hc_lt_M hv_lt_c hTracked_c

/-- Full correctness of Piterman's `GenDPW` construction. -/
theorem pitermanGenDPW_iff {α : Type} (W : NBW α) (w : ℕ → α) :
    (pitermanGenDPW W).Accepts w ↔ W.Accepts w :=
  ⟨pitermanGenDPW_sound W w, pitermanGenDPW_complete W w⟩

/-- **Piterman Determinization Correctness Theorem**:
    For any `NBW (Fin m)`, the computable `DPW (Fin m)` `nbwToDPW W` accepts the exact same
    ω-language as `W`! -/
theorem nbwToDPW_iff {m : ℕ} (W : NBW (Fin m)) (w : ℕ → Fin m) :
    (nbwToDPW W).Accepts w ↔ W.Accepts w :=
  (GenDPW.toDPW_iff (pitermanGenDPW W) (pitermanFuel W.size) (StateWF W.size)
    (piterman_stateWF_init W) (fun s hs a => piterman_stateWF_step W s a hs)
    (pitermanFuel W.size).val
    (fun L hnd hwf => piterman_card_bound W.size L hnd hwf) le_rfl w).trans (pitermanGenDPW_iff W w)

end FODecide.S2S
