/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.Presburger
public import EvenWrong.Tactics.Languages
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Skolem arithmetic: `Th(ℕ, ×)`

Every positive natural number is uniquely determined by its finitely supported vector of prime
exponents (`ℕ⁺ ≅ Primes →₀ ℕ`), turning multiplication into pointwise addition.

* Zero is eliminated by case-splitting each quantified variable `x : ℕ` into `x = 0` and `x > 0`.
* Over `ℕ⁺`, formulas are translated into Boolean combinations `SF` of cardinality atoms
  `CardAtLeast k φ`, meaning "at least `k` primes `p` satisfy the Presburger formula `φ` on the
  `p`-adic valuations of the variables".
* Existential quantifiers `∃ y ∈ ℕ⁺` are eliminated on DNF clauses by guessing the finitely many
  special primes where negated cardinality atoms hold or positive cardinality witnesses live,
  and encoding the existence of distinct primes for those slots via Hall's marriage theorem.
* A closed `SF` reduces directly to `Presburger.PF.evalZ`.
-/

@[expose] public section

namespace FODecide.Skolem

open FirstOrder FirstOrder.Language FODecide.LinearQE FODecide.Presburger FODecide.Theories

/-! ### Primes and prime factorization -/

/-- The type of prime numbers. -/
abbrev Prime := { p : ℕ // p.Prime }

theorem primes_infinite : (Set.univ : Set Prime).Infinite := by
  intro hfin
  let S : Finset ℕ := hfin.toFinset.image Subtype.val
  let N : ℕ := (S.sup id) + 1
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes N
  have hmem : (⟨p, hp⟩ : Prime) ∈ hfin.toFinset := hfin.mem_toFinset.2 (Set.mem_univ _)
  have hpS : p ∈ S := Finset.mem_image.2 ⟨⟨p, hp⟩, hmem, rfl⟩
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hpS
  omega

/-- Reconstruct a positive natural number from a finitely supported prime-exponent function. -/
noncomputable def ofExp (g : Prime → ℕ) (hg : {p : Prime | g p ≠ 0}.Finite) : ℕ :=
  ∏ p ∈ hg.toFinset, p.1 ^ g p

theorem ofExp_pos (g : Prime → ℕ) (hg : {p : Prime | g p ≠ 0}.Finite) :
    0 < ofExp g hg :=
  Finset.prod_pos fun p _ => pow_pos p.2.pos _

theorem factorization_ofExp (g : Prime → ℕ) (hg : {p : Prime | g p ≠ 0}.Finite) (q : Prime) :
    (ofExp g hg).factorization q.1 = g q := by
  classical
  unfold ofExp
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ p.2.ne_zero)]
  have hsum : (∑ p ∈ hg.toFinset, (p.1 ^ g p).factorization) q.1 =
      ∑ p ∈ hg.toFinset, (p.1 ^ g p).factorization q.1 := by
    induction hg.toFinset using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  rw [hsum]
  have hterm : ∀ p : Prime, (p.1 ^ g p).factorization q.1 = if p = q then g q else 0 := by
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, p.2.factorization,
      Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      simp [hpq, hne]
  simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · by_contra hne
    exact hq (hg.mem_toFinset.2 (Ne.symm hne))

/-- The environment of `p`-adic valuations of a tuple `xs : Fin n → ℕ`. -/
def expEnv {n : ℕ} (xs : Fin n → ℕ) (p : Prime) : ℕ → ℤ :=
  envOf fun i => ((xs i).factorization p.1 : ℤ)

theorem expEnv_snoc {n : ℕ} (xs : Fin n → ℕ) (y : ℕ) (p : Prime) :
    expEnv (Fin.snoc xs y) p = cons ((y.factorization p.1 : ℤ)) (expEnv xs p) := by
  unfold expEnv
  have h : (fun i : Fin (n + 1) => (((Fin.snoc (α := fun _ => ℕ) xs y i).factorization p.1 : ℤ))) =
      Fin.snoc (α := fun _ => ℤ) (fun i : Fin n => ((xs i).factorization p.1 : ℤ))
        (y.factorization p.1 : ℤ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [h, envOf_snoc]

theorem expEnv_zero (p : Prime) :
    expEnv (default : Fin 0 → ℕ) p = fun _ => 0 := by
  unfold expEnv
  have h : (fun i : Fin 0 => (((default : Fin 0 → ℕ) i).factorization p.1 : ℤ)) =
      (default : Fin 0 → ℤ) := Subsingleton.elim _ _
  rw [h]
  exact envOf_zero (K := ℤ)

theorem finite_expEnv_ne_zero {n : ℕ} (xs : Fin n → ℕ) :
    {p : Prime | expEnv xs p ≠ fun _ => 0}.Finite := by
  let S : Finset ℕ := Finset.univ.biUnion fun i : Fin n => (xs i).factorization.support
  have hS : (S : Set ℕ).Finite := S.finite_toSet
  refine (hS.preimage (Subtype.val_injective.injOn)).subset fun p hp => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finsupp.mem_support_iff]
  by_contra hall
  push Not at hall
  apply hp
  funext j
  simp only [expEnv, envOf]
  split_ifs with hj
  · simp [hall ⟨n - 1 - j, by omega⟩]
  · rfl

/-! ### Presburger helpers -/

/-- Existential quantification over `ℕ` (i.e. `x_0 ≥ 0`) in `PF`. -/
def elimExNat (φ : PF) : PF :=
  elimEx (PF.mkAnd (PF.mkNot (PF.lt (Lin.var 0))) φ)

theorem elimExNat_iff (φ : PF) (ρ : ℕ → ℤ) :
    (elimExNat φ).eval ρ ↔ ∃ y : ℕ, φ.eval (cons (y : ℤ) ρ) := by
  rw [elimExNat, elimEx_iff]
  simp only [PF.eval_mkAnd, PF.eval_mkNot, PF.eval, Lin.eval_var, cons, not_lt]
  constructor
  · rintro ⟨x, hx, hφ⟩
    exact ⟨x.toNat, by rwa [Int.toNat_of_nonneg hx]⟩
  · rintro ⟨y, hφ⟩
    exact ⟨y, Int.natCast_nonneg y, hφ⟩

/-- Substitute `x_0 := 0` in a `PF`. -/
def substZeroPF (φ : PF) : PF :=
  Presburger.subst (Lin.const 0) φ

theorem eval_substZeroPF (φ : PF) (ρ : ℕ → ℤ) :
    (substZeroPF φ).eval ρ ↔ φ.eval (cons 0 ρ) := by
  simp [substZeroPF, Presburger.eval_subst, Lin.eval_const]

/-- Conjunction of a list of `PF` formulas. -/
def conjPF : List PF → PF
  | [] => .tt
  | φ :: rest => PF.mkAnd φ (conjPF rest)

theorem eval_conjPF (ls : List PF) (ρ : ℕ → ℤ) :
    (conjPF ls).eval ρ ↔ ∀ φ ∈ ls, φ.eval ρ := by
  induction ls with
  | nil => simp [conjPF, PF.eval]
  | cons φ rest ih => simp [conjPF, PF.eval_mkAnd, ih]

/-- Disjunction of a list of `PF` formulas. -/
def disjPF : List PF → PF
  | [] => .ff
  | φ :: rest => PF.mkOr φ (disjPF rest)

theorem eval_disjPF (ls : List PF) (ρ : ℕ → ℤ) :
    (disjPF ls).eval ρ ↔ ∃ φ ∈ ls, φ.eval ρ := by
  induction ls with
  | nil => simp [disjPF, PF.eval]
  | cons φ rest ih => simp [disjPF, PF.eval_mkOr, ih]

/-! ### Weak-direct-power formulas `SF` -/

/-- "At least `k` primes satisfy `P`." -/
def CardAtLeast (k : ℕ) (P : Prime → Prop) : Prop :=
  ∃ s : Finset Prime, s.card = k ∧ ∀ p ∈ s, P p

theorem cardAtLeast_zero (P : Prime → Prop) : CardAtLeast 0 P :=
  ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem cardAtLeast_of_infinite {P : Prime → Prop} (h : {p | P p}.Infinite) (k : ℕ) :
    CardAtLeast k P := by
  obtain ⟨s, hs, hcard⟩ := h.exists_subset_card_eq k
  exact ⟨s, hcard, fun p hp => hs hp⟩

theorem cardAtLeast_of_cofinite {P : Prime → Prop} (h : {p | ¬ P p}.Finite) (k : ℕ) :
    CardAtLeast k P := by
  refine cardAtLeast_of_infinite ?_ k
  have hsub : Set.univ \ {p | ¬ P p} ⊆ {p | P p} := fun p ⟨_, hnp⟩ => by
    simp only [Set.mem_ofPred_eq, not_not] at hnp; exact hnp
  exact (primes_infinite.sdiff h).mono hsub

theorem not_cardAtLeast_of_empty {P : Prime → Prop} (h : ∀ p, ¬ P p) {k : ℕ} (hk : 0 < k) :
    ¬ CardAtLeast k P := by
  rintro ⟨s, hcard, hs⟩
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (hcard ▸ hk)
  exact h p (hs p hp)

theorem cardAtLeast_iff_finset_card {P : Prime → Prop} (S : Finset Prime)
    (hS : ∀ p, P p ↔ p ∈ S) (k : ℕ) :
    CardAtLeast k P ↔ k ≤ S.card := by
  constructor
  · rintro ⟨s, rfl, hs⟩
    exact Finset.card_le_card fun p hp => (hS p).1 (hs p hp)
  · intro hle
    obtain ⟨s, hsS, hcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨s, hcard, fun p hp => (hS p).2 (hsS hp)⟩

/-- Cardinality-Boolean formulas over `ℕ⁺` (viewed as `Prime →₀ ℕ`). -/
inductive SF
  | tt
  | ff
  | card (k : ℕ) (φ : PF)
  | and (a b : SF)
  | or (a b : SF)
  | not (a : SF)

namespace SF

/-- Smart constructors. -/
def mkNot : SF → SF
  | tt => ff
  | ff => tt
  | not a => a
  | a => not a

def mkAnd : SF → SF → SF
  | ff, _ => ff
  | _, ff => ff
  | tt, b => b
  | a, tt => a
  | a, b => and a b

def mkOr : SF → SF → SF
  | tt, _ => tt
  | _, tt => tt
  | ff, b => b
  | a, ff => a
  | a, b => or a b

/-- Semantics of `SF` on a tuple `xs : Fin n → ℕ`. -/
def eval {n : ℕ} (xs : Fin n → ℕ) : SF → Prop
  | tt => True
  | ff => False
  | card k φ => CardAtLeast k fun p => φ.eval (expEnv xs p)
  | and a b => a.eval xs ∧ b.eval xs
  | or a b => a.eval xs ∨ b.eval xs
  | not a => ¬ a.eval xs

@[simp] theorem eval_mkNot {n : ℕ} (xs : Fin n → ℕ) (a : SF) :
    (mkNot a).eval xs ↔ ¬ a.eval xs := by
  cases a <;> simp [mkNot, eval]

@[simp] theorem eval_mkAnd {n : ℕ} (xs : Fin n → ℕ) (a b : SF) :
    (mkAnd a b).eval xs ↔ a.eval xs ∧ b.eval xs := by
  cases a <;> cases b <;> simp [mkAnd, eval]

@[simp] theorem eval_mkOr {n : ℕ} (xs : Fin n → ℕ) (a b : SF) :
    (mkOr a b).eval xs ↔ a.eval xs ∨ b.eval xs := by
  cases a <;> cases b <;> simp [mkOr, eval]

/-- Evaluate a closed `SF` (`n = 0`). -/
def evalZ : SF → Bool
  | tt => true
  | ff => false
  | card k φ => if k == 0 then true else φ.evalZ
  | and a b => a.evalZ && b.evalZ
  | or a b => a.evalZ || b.evalZ
  | not a => !a.evalZ

theorem evalZ_iff (φ : SF) : φ.evalZ = true ↔ φ.eval (default : Fin 0 → ℕ) := by
  induction φ with
  | tt => simp [evalZ, eval]
  | ff => simp [evalZ, eval]
  | card k ψ =>
    simp only [evalZ, eval, expEnv_zero]
    cases k with
    | zero => simp [cardAtLeast_zero]
    | succ k =>
      simp only [beq_iff_eq, Nat.succ_ne_zero, ite_false]
      rw [PF.evalZ_iff]
      constructor
      · intro h
        exact cardAtLeast_of_infinite (by simpa [h] using primes_infinite) (k + 1)
      · intro h
        by_contra hno
        exact not_cardAtLeast_of_empty (fun _ => hno) (Nat.succ_pos k) h
  | and a b iha ihb => simp [evalZ, eval, iha, ihb]
  | or a b iha ihb => simp [evalZ, eval, iha, ihb]
  | not a iha => rw [evalZ, eval, ← iha]; simp

/-- Substitute `x_0 := 0` in every Presburger formula inside an `SF`. -/
def substZero : SF → SF
  | tt => tt
  | ff => ff
  | card k φ => card k (substZeroPF φ)
  | and a b => mkAnd a.substZero b.substZero
  | or a b => mkOr a.substZero b.substZero
  | not a => mkNot a.substZero

theorem eval_substZero {n : ℕ} (xs : Fin n → ℕ) (φ : SF) :
    φ.substZero.eval xs ↔ φ.eval (Fin.snoc xs 0) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | card k ψ =>
    simp only [substZero, eval, expEnv_snoc, Nat.factorization_zero, Finsupp.coe_zero,
      Pi.zero_apply, Nat.cast_zero, eval_substZeroPF]
  | and a b iha ihb => simp [substZero, eval, iha, ihb]
  | or a b iha ihb => simp [substZero, eval, iha, ihb]
  | not a iha => simp [substZero, eval, iha]

/-- Conjunction of a list of `SF` formulas. -/
def conjSF : List SF → SF
  | [] => .tt
  | φ :: rest => mkAnd φ (conjSF rest)

theorem eval_conjSF {n : ℕ} (xs : Fin n → ℕ) (ls : List SF) :
    (conjSF ls).eval xs ↔ ∀ φ ∈ ls, φ.eval xs := by
  induction ls with
  | nil => simp [conjSF, eval]
  | cons φ rest ih => simp [conjSF, ih]

/-- Disjunction of a list of `SF` formulas. -/
def disjSF : List SF → SF
  | [] => .ff
  | φ :: rest => mkOr φ (disjSF rest)

theorem eval_disjSF {n : ℕ} (xs : Fin n → ℕ) (ls : List SF) :
    (disjSF ls).eval xs ↔ ∃ φ ∈ ls, φ.eval xs := by
  induction ls with
  | nil => simp [disjSF, eval]
  | cons φ rest ih => simp [disjSF, ih]

end SF

/-! ### DNF conversion -/

/-- A literal in a DNF clause: `(true, k, φ)` is `CardAtLeast k φ`, `(false, l, ψ)` is
`¬ CardAtLeast l ψ`. -/
abbrev Lit := Bool × ℕ × PF

/-- Semantics of a literal. -/
def Lit.eval {n : ℕ} (xs : Fin n → ℕ) (lit : Lit) : Prop :=
  if lit.1 then CardAtLeast lit.2.1 fun p => lit.2.2.eval (expEnv xs p)
  else ¬ CardAtLeast lit.2.1 fun p => lit.2.2.eval (expEnv xs p)

/-- Convert an `SF` (with polarity `pol`) to DNF: a list of conjunctions of literals. -/
def toDNF (pol : Bool) : SF → List (List Lit)
  | .tt => if pol then [ [] ] else []
  | .ff => if pol then [] else [ [] ]
  | .card k φ => [ [(pol, k, φ)] ]
  | .not a => toDNF (!pol) a
  | .and a b =>
    if pol then
      (toDNF true a).flatMap fun c₁ => (toDNF true b).map fun c₂ => c₁ ++ c₂
    else
      toDNF false a ++ toDNF false b
  | .or a b =>
    if pol then
      toDNF true a ++ toDNF true b
    else
      (toDNF false a).flatMap fun c₁ => (toDNF false b).map fun c₂ => c₁ ++ c₂

theorem toDNF_iff {n : ℕ} (xs : Fin n → ℕ) :
    ∀ (pol : Bool) (φ : SF),
      (∃ c ∈ toDNF pol φ, ∀ lit ∈ c, Lit.eval xs lit) ↔ (if pol then φ.eval xs else ¬ φ.eval xs)
  | pol, .tt => by cases pol <;> simp [toDNF, SF.eval]
  | pol, .ff => by cases pol <;> simp [toDNF, SF.eval]
  | pol, .card k ψ => by cases pol <;> simp [toDNF, Lit.eval, SF.eval]
  | pol, .not a => by
    rw [toDNF, toDNF_iff xs (!pol) a]
    cases pol <;> simp [SF.eval]
  | pol, .and a b => by
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ite_false, List.mem_append, or_and_right, exists_or,
        toDNF_iff xs false a, toDNF_iff xs false b, SF.eval]
      tauto
    · simp only [toDNF, ite_true, List.mem_flatMap, List.mem_map, SF.eval]
      constructor
      · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
        exact ⟨(toDNF_iff xs true a).1 ⟨c₁, hc₁, fun l hl => hall l (List.mem_append_left _ hl)⟩,
          (toDNF_iff xs true b).1 ⟨c₂, hc₂, fun l hl => hall l (List.mem_append_right _ hl)⟩⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨c₁, hc₁, h1⟩ := (toDNF_iff xs true a).2 ha
        obtain ⟨c₂, hc₂, h2⟩ := (toDNF_iff xs true b).2 hb
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
        rcases List.mem_append.1 hl with hl | hl
        · exact h1 l hl
        · exact h2 l hl
  | pol, .or a b => by
    cases pol
    · simp only [toDNF, Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_map, SF.eval]
      constructor
      · rintro ⟨c, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
        have h1 : ¬ a.eval xs :=
          (toDNF_iff xs false a).1 ⟨c₁, hc₁, fun l hl => hall l (List.mem_append_left _ hl)⟩
        have h2 : ¬ b.eval xs :=
          (toDNF_iff xs false b).1 ⟨c₂, hc₂, fun l hl => hall l (List.mem_append_right _ hl)⟩
        tauto
      · intro h
        have h1 : ¬ a.eval xs := fun ha => h (Or.inl ha)
        have h2 : ¬ b.eval xs := fun hb => h (Or.inr hb)
        obtain ⟨c₁, hc₁, hc1⟩ := (toDNF_iff xs false a).2 h1
        obtain ⟨c₂, hc₂, hc2⟩ := (toDNF_iff xs false b).2 h2
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl => ?_⟩
        rcases List.mem_append.1 hl with hl | hl
        · exact hc1 l hl
        · exact hc2 l hl
    · simp only [toDNF, ite_true, List.mem_append, or_and_right, exists_or,
        toDNF_iff xs true a, toDNF_iff xs true b, SF.eval]

/-! ### Combinatorial helpers for Hall's marriage quantifier elimination -/

/-- All bit-lists of length `w`. -/
def allBoolLists : ℕ → List (List Bool)
  | 0 => [ [] ]
  | w + 1 => (allBoolLists w).flatMap fun s => [false :: s, true :: s]

theorem length_of_mem_allBoolLists : ∀ {w : ℕ} {s : List Bool}, s ∈ allBoolLists w → s.length = w
  | 0, s, h => by simp [allBoolLists] at h; simp [h]
  | w + 1, s, h => by
    simp only [allBoolLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨r, hr, rfl | rfl⟩ := h <;> simp [length_of_mem_allBoolLists hr]

theorem mem_allBoolLists : ∀ {w : ℕ} {s : List Bool}, s.length = w → s ∈ allBoolLists w
  | 0, [], _ => by simp [allBoolLists]
  | w + 1, b :: rest, h => by
    simp only [allBoolLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨rest, mem_allBoolLists (by simpa using h), ?_⟩
    cases b <;> simp

/-- All non-all-false bit-lists of length `w`. -/
def nonemptyBoolLists (w : ℕ) : List (List Bool) :=
  (allBoolLists w).filter fun s => s.any id

/-- All lists of length at most `maxLen` drawn from `elems`. -/
def listsUpTo {α : Type} (elems : List α) : ℕ → List (List α)
  | 0 => [ [] ]
  | m + 1 =>
    let prev := listsUpTo elems m
    [] :: elems.flatMap fun x => prev.map (x :: ·)

theorem mem_listsUpTo {α : Type} {elems : List α} :
    ∀ {m : ℕ} {ls : List α}, ls.length ≤ m → (∀ x ∈ ls, x ∈ elems) → ls ∈ listsUpTo elems m
  | 0, [], _, _ => by simp [listsUpTo]
  | m + 1, [], _, _ => by simp [listsUpTo]
  | m + 1, x :: rest, hlen, hmem => by
    simp only [listsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨x, hmem x (List.mem_cons_self ..), rest,
      mem_listsUpTo (by simpa using hlen) (fun y hy => hmem y (List.mem_cons_of_mem x hy)), rfl⟩

/-- All nonempty sublists of a list. -/
def nonemptySublists {α : Type} : List α → List (List α)
  | [] => []
  | x :: rest =>
    let sub := nonemptySublists rest
    [x] :: sub ++ sub.map (x :: ·)

theorem mem_nonemptySublists_of_finset {α : Type} (ws : List α) (J : Finset (Fin ws.length))
    (hJ : J.Nonempty) :
    ∃ sub ∈ nonemptySublists ws, sub.length = J.card ∧
      ∀ a, a ∈ sub ↔ ∃ i ∈ J, ws[i.val] = a := by
  induction ws with
  | nil =>
    obtain ⟨i, -⟩ := hJ
    exact i.elim0
  | cons x rest ih =>
    let J' : Finset (Fin rest.length) :=
      Finset.univ.filter fun j => j.succ ∈ J
    by_cases h0 : (0 : Fin (rest.length + 1)) ∈ J
    · by_cases hJ' : J'.Nonempty
      · obtain ⟨sub, hsub, hlen, hmem⟩ := ih J' hJ'
        refine ⟨x :: sub, by simp [nonemptySublists, hsub], ?_, ?_⟩
        · have hcard : J.card = J'.card + 1 := by
            have h1 : J = insert (0 : Fin (rest.length + 1)) (J'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
              ext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp [h0]
              · simp [J']
            rw [h1, Finset.card_insert_of_notMem (by simp), Finset.card_map]
          simp [hlen, hcard]
        · intro a
          simp only [List.mem_cons, hmem]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨0, h0, rfl⟩
            · exact ⟨j.succ, (Finset.mem_filter.1 hj).2, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            refine Fin.cases (motive := fun i => i ∈ J → (x :: rest)[i.val] = x ∨ ∃ j ∈ J', rest[j.val] = (x :: rest)[i.val])
              (fun _ => Or.inl rfl)
              (fun j hj => Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩) i hi
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ'
        refine ⟨[x], by simp [nonemptySublists], ?_, ?_⟩
        · have hJ0 : J = {0} := by
            ext i
            refine Fin.cases (by simp [h0]) (fun j => ?_) i
            simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
            intro hj
            have : j ∈ J' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
            rw [hJ'] at this; simp at this
          simp [hJ0]
        · intro a
          simp only [List.mem_singleton]
          constructor
          · rintro rfl; exact ⟨0, h0, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            refine Fin.cases (motive := fun i => i ∈ J → (x :: rest)[i.val] = x)
              (fun _ => rfl) (fun j hj => ?_) i hi
            have : j ∈ J' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
            rw [hJ'] at this; simp at this
    · have hJ' : J'.Nonempty := by
        obtain ⟨i, hi⟩ := hJ
        refine Fin.cases (fun h => absurd h h0) (fun j hj => ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩) i hi
      obtain ⟨sub, hsub, hlen, hmem⟩ := ih J' hJ'
      refine ⟨sub, by simp [nonemptySublists, hsub], ?_, ?_⟩
      · have h1 : J = J'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          refine Fin.cases (by simp [h0]) (fun j => by simp [J']) i
        rw [h1, Finset.card_map, hlen]
      · intro a
        rw [hmem]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j.succ, (Finset.mem_filter.1 hj).2, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact Fin.cases (fun h => absurd h h0)
            (fun j hj => ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩) i hi

theorem mem_nonemptySublists_imp {α : Type} (ws : List α) {sub : List α}
    (hsub : sub ∈ nonemptySublists ws) :
    ∃ J : Finset (Fin ws.length), J.card = sub.length ∧
      ∀ a, a ∈ sub ↔ ∃ i ∈ J, ws[i.val] = a := by
  induction ws generalizing sub with
  | nil => simp [nonemptySublists] at hsub
  | cons x rest ih =>
    simp only [nonemptySublists, List.mem_cons, List.mem_append, List.mem_map] at hsub
    rcases hsub with (rfl | hsub) | ⟨sub', hsub', rfl⟩
    · refine ⟨{0}, by simp, fun a => ?_⟩
      simp [eq_comm]
    · obtain ⟨J, hcard, hmem⟩ := ih hsub
      refine ⟨J.map ⟨Fin.succ, Fin.succ_injective _⟩, by simp [hcard], fun a => ?_⟩
      rw [hmem]
      simp
    · obtain ⟨J, hcard, hmem⟩ := ih hsub'
      refine ⟨insert 0 (J.map ⟨Fin.succ, Fin.succ_injective _⟩),
        by simp [Finset.card_insert_of_notMem, hcard], fun a => ?_⟩
      simp only [List.mem_cons, hmem, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨j.succ, Or.inr ⟨j, hj, rfl⟩, rfl⟩
      · rintro ⟨i, rfl | ⟨j, hj, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hj, rfl⟩

/-! ### Hall's marriage quantifier elimination for a single clause -/

/-- The Presburger formula for a single slot bit-list `s` against `pos` and `neg`. -/
def cellPF (pos neg : List (ℕ × PF)) (s : List Bool) : PF :=
  let all := pos.map Prod.snd ++ neg.map Prod.snd
  conjPF (all.zipWith (fun φ b => if b then φ else PF.mkNot φ) s)

theorem eval_cellPF (pos neg : List (ℕ × PF)) (s : List Bool)
    (hs : s.length = pos.length + neg.length) (ρ : ℕ → ℤ) :
    (cellPF pos neg s).eval ρ ↔
      (∀ i : Fin pos.length, (pos[i.val]).2.eval ρ ↔ s[i.val]'(by omega) = true) ∧
      (∀ j : Fin neg.length, (neg[j.val]).2.eval ρ ↔ s[pos.length + j.val]'(by omega) = true) := by
  unfold cellPF
  rw [eval_conjPF]
  set all := pos.map Prod.snd ++ neg.map Prod.snd
  have hall_len : all.length = pos.length + neg.length := by simp [all]
  have hzip_len : (all.zipWith (fun φ b => if b then φ else PF.mkNot φ) s).length =
      pos.length + neg.length := by
    simp [hall_len, hs]
  have hiff : (∀ ψ ∈ all.zipWith (fun φ b => if b then φ else PF.mkNot φ) s, ψ.eval ρ) ↔
      ∀ idx : Fin (pos.length + neg.length),
        (all[idx.val]'(by omega)).eval ρ ↔ s[idx.val]'(by omega) = true := by
    constructor
    · intro h idx
      have hmem : (all.zipWith (fun φ b => if b then φ else PF.mkNot φ) s)[idx.val]'(by omega) ∈
          all.zipWith (fun φ b => if b then φ else PF.mkNot φ) s := List.getElem_mem _
      have hev := h _ hmem
      rw [List.getElem_zipWith] at hev
      cases hb : s[idx.val]'(by omega) <;> simp [hb] at hev ⊢ <;> exact hev
    · intro h ψ hψ
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hψ
      rw [List.getElem_zipWith]
      have hk' : k < pos.length + neg.length := by omega
      have hidx := h ⟨k, hk'⟩
      cases hb : s[k]'(by omega) <;> simp [hb] at hidx ⊢ <;> exact hidx
  rw [hiff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := h ⟨i.val, by omega⟩
      simpa [all, List.getElem_append_left i.isLt] using hi
    · have hj := h ⟨pos.length + j.val, by omega⟩
      have hge : ¬ pos.length + j.val < pos.length := by omega
      simpa [all, List.getElem_append_right (Nat.le_add_right _ _)] using hj
  · rintro ⟨h1, h2⟩ idx
    by_cases hlt : idx.val < pos.length
    · have hlt_map : idx.val < (pos.map Prod.snd).length := by simp [hlt]
      have := h1 ⟨idx.val, hlt⟩
      simpa [all, List.getElem_append_left hlt_map] using this
    · have hlen_map : (pos.map Prod.snd).length = pos.length := List.length_map ..
      have hj : idx.val - pos.length < neg.length := by omega
      have hsub : pos.length + (idx.val - pos.length) = idx.val := by omega
      have := h2 ⟨idx.val - pos.length, hj⟩
      simpa [all, List.getElem_append_right (by omega : (pos.map Prod.snd).length ≤ idx.val),
        hlen_map, hsub] using this

/-- Check whether a list of slots satisfies the cardinality bounds of `pos` and `neg`. -/
def validSlotList (pos neg : List (ℕ × PF)) (slots : List (List Bool)) : Bool :=
  (List.finRange pos.length).all (fun i =>
    decide (pos[i.val].1 ≤ (slots.filter fun s => s.getD i.val false).length)) &&
  (List.finRange neg.length).all (fun j =>
    decide ((slots.filter fun s => s.getD (pos.length + j.val) false).length < neg[j.val].1))

/-- Hall's marriage condition for a list of witness formulas `ws` inside a predicate `base`. -/
def hallSF (base : PF) (ws : List PF) : SF :=
  SF.conjSF ((nonemptySublists ws).map fun sub =>
    SF.card sub.length (PF.mkAnd base (disjPF sub)))

/-- Split a list by a Boolean mask into `(selected, unselected)`. -/
def splitByMask {α : Type} : List α → List Bool → List α × List α
  | [], _ => ([], [])
  | x :: xs, true :: bs => let p := splitByMask xs bs; (x :: p.1, p.2)
  | x :: xs, false :: bs => let p := splitByMask xs bs; (p.1, x :: p.2)
  | xs, [] => ([], xs)

/-- Eliminate `∃ y ∈ ℕ⁺` from a single DNF clause. -/
def elimExClause (cls : List Lit) : SF :=
  let pos0 := cls.filterMap fun l => if l.1 then some l.2 else none
  let neg := cls.filterMap fun l => if !l.1 then some l.2 else none
  if neg.any fun p => p.1 == 0 || p.2.evalZ then
    .ff
  else
    let pos := pos0.filter fun p => p.1 != 0 && !p.2.evalZ
    let goodBody : PF := conjPF (neg.map fun p => PF.mkNot p.2)
    let good : PF := elimExNat goodBody
    let bad : PF := PF.mkNot good
    let M : ℕ := (pos.map Prod.fst).sum + (neg.map fun p => p.1 - 1).sum
    let width : ℕ := pos.length + neg.length
    let allSlots := (listsUpTo (nonemptyBoolLists width) M).filter (validSlotList pos neg)
    SF.disjSF <| allSlots.map fun slots =>
      let ws : List PF := slots.map fun s => elimExNat (cellPF pos neg s)
      SF.disjSF <| (allBoolLists slots.length).map fun mask =>
        let (wsB, wsG) := splitByMask ws mask
        SF.mkAnd (SF.card wsB.length bad)
          (SF.mkAnd (SF.mkNot (SF.card (wsB.length + 1) bad))
            (SF.mkAnd (hallSF bad wsB) (hallSF good wsG)))

/-- Eliminate `∃ y ∈ ℕ⁺` from an `SF` formula. -/
def elimExSF (φ : SF) : SF :=
  SF.disjSF ((toDNF true φ).map elimExClause)

/-! ### Correctness of `hallSF` via Hall's Marriage Theorem -/

/-- Hall's marriage theorem for matching `ws` to distinct primes inside a finite `Finset` `U`
satisfying `base`. -/
theorem hallSF_iff_exists_inj_fin {n : ℕ} (xs : Fin n → ℕ) (base : PF) (ws : List PF)
    (U : Finset Prime) (hU : ∀ p, base.eval (expEnv xs p) ↔ p ∈ U) :
    (hallSF base ws).eval xs ↔
      ∃ f : Fin ws.length → Prime, Function.Injective f ∧
        ∀ i : Fin ws.length, f i ∈ U ∧ (ws[i.val]).eval (expEnv xs (f i)) := by
  classical
  unfold hallSF
  rw [SF.eval_conjSF]
  have h1 : (∀ φ ∈ (nonemptySublists ws).map (fun sub => SF.card sub.length (PF.mkAnd base (disjPF sub))),
      φ.eval xs) ↔
      ∀ J : Finset (Fin ws.length),
        J.card ≤ (J.biUnion fun i => U.filter fun p => (ws[i.val]).eval (expEnv xs p)).card := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, SF.eval]
    constructor
    · intro h J
      by_cases hJ : J.Nonempty
      · obtain ⟨sub, hsub, hlen, hmem⟩ := mem_nonemptySublists_of_finset ws J hJ
        have hc := h sub hsub
        rw [cardAtLeast_iff_finset_card (J.biUnion fun i => U.filter fun p => (ws[i.val]).eval (expEnv xs p))] at hc
        · rwa [hlen] at hc
        · intro p
          simp only [PF.eval_mkAnd, eval_disjPF, Finset.mem_biUnion, Finset.mem_filter, hU]
          constructor
          · rintro ⟨hpU, φ, hφ, hφp⟩
            obtain ⟨i, hi, rfl⟩ := (hmem φ).1 hφ
            exact ⟨i, hi, hpU, hφp⟩
          · rintro ⟨i, hi, hpU, hφp⟩
            exact ⟨hpU, ws[i.val], (hmem _).2 ⟨i, hi, rfl⟩, hφp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ; simp [hJ]
    · intro h sub hsub
      obtain ⟨J, hcard, hmem⟩ := mem_nonemptySublists_imp ws hsub
      rw [cardAtLeast_iff_finset_card (J.biUnion fun i => U.filter fun p => (ws[i.val]).eval (expEnv xs p))]
      · rw [← hcard]; exact h J
      · intro p
        simp only [PF.eval_mkAnd, eval_disjPF, Finset.mem_biUnion, Finset.mem_filter, hU]
        constructor
        · rintro ⟨hpU, φ, hφ, hφp⟩
          obtain ⟨i, hi, rfl⟩ := (hmem φ).1 hφ
          exact ⟨i, hi, hpU, hφp⟩
        · rintro ⟨i, hi, hpU, hφp⟩
          exact ⟨hpU, ws[i.val], (hmem _).2 ⟨i, hi, rfl⟩, hφp⟩
  rw [h1, Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨f, hinj, hf⟩
    exact ⟨f, hinj, fun i => by simpa using hf i⟩
  · rintro ⟨f, hinj, hf⟩
    exact ⟨f, hinj, fun i => Finset.mem_filter.2 (hf i)⟩

/-- Hall's marriage theorem for matching `ws` to distinct primes inside an arbitrary (possibly
infinite) predicate `base`. -/
theorem hallSF_iff_exists_inj {n : ℕ} (xs : Fin n → ℕ) (base : PF) (ws : List PF) :
    (hallSF base ws).eval xs ↔
      ∃ f : Fin ws.length → Prime, Function.Injective f ∧
        ∀ i : Fin ws.length, base.eval (expEnv xs (f i)) ∧ (ws[i.val]).eval (expEnv xs (f i)) := by
  classical
  constructor
  · intro h
    unfold hallSF at h
    rw [SF.eval_conjSF] at h
    -- For each nonempty sublist `sub`, pick a `Finset` of `sub.length` primes satisfying `base ∧ disjPF sub`
    have hpick : ∀ sub ∈ nonemptySublists ws, ∃ s : Finset Prime, s.card = sub.length ∧
        ∀ p ∈ s, base.eval (expEnv xs p) ∧ (disjPF sub).eval (expEnv xs p) := by
      intro sub hsub
      have hc := h (SF.card sub.length (PF.mkAnd base (disjPF sub)))
        (List.mem_map.2 ⟨sub, hsub, rfl⟩)
      simp only [SF.eval, CardAtLeast, PF.eval_mkAnd] at hc
      exact hc
    -- Take the finite union `U` of all these witness sets!
    let U : Finset Prime := (nonemptySublists ws).attach.toFinset.biUnion fun ⟨sub, hsub⟩ =>
      (hpick sub hsub).choose
    have hU_base : ∀ p ∈ U, base.eval (expEnv xs p) := by
      intro p hp
      simp only [U, Finset.mem_biUnion, List.mem_toFinset, List.mem_attach, true_and] at hp
      obtain ⟨⟨sub, hsub⟩, hp'⟩ := hp
      exact ((hpick sub hsub).choose_spec.2 p hp').1
    have hHall : ∀ J : Finset (Fin ws.length),
        J.card ≤ (J.biUnion fun i => U.filter fun p => (ws[i.val]).eval (expEnv xs p)).card := by
      intro J
      by_cases hJ : J.Nonempty
      · obtain ⟨sub, hsub, hlen, hmem⟩ := mem_nonemptySublists_of_finset ws J hJ
        let s := (hpick sub hsub).choose
        have hs_card : s.card = sub.length := (hpick sub hsub).choose_spec.1
        have hs_spec := (hpick sub hsub).choose_spec.2
        rw [← hlen, ← hs_card]
        refine Finset.card_le_card fun p hp => ?_
        have hpU : p ∈ U := Finset.mem_biUnion.2 ⟨⟨sub, hsub⟩, by simp, hp⟩
        obtain ⟨φ, hφ, hφp⟩ := (eval_disjPF sub _).1 (hs_spec p hp).2
        obtain ⟨i, hi, rfl⟩ := (hmem φ).1 hφ
        exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hpU, hφp⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ; simp [hJ]
    obtain ⟨f, hinj, hf⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (t := fun i : Fin ws.length => U.filter fun p => (ws[i.val]).eval (expEnv xs p))).1 hHall
    exact ⟨f, hinj, fun i => ⟨hU_base (f i) (Finset.mem_filter.1 (hf i)).1,
      (Finset.mem_filter.1 (hf i)).2⟩⟩
  · rintro ⟨f, hinj, hf⟩
    unfold hallSF
    rw [SF.eval_conjSF]
    intro φ hφ
    obtain ⟨sub, hsub, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨J, hcard, hmem⟩ := mem_nonemptySublists_imp ws hsub
    refine ⟨J.image f, by rw [Finset.card_image_of_injective _ hinj, hcard], fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    simp only [PF.eval_mkAnd, eval_disjPF]
    exact ⟨(hf i).1, ws[i.val], (hmem _).2 ⟨i, hi, rfl⟩, (hf i).2⟩

/-! ### Correctness of `elimExClause` and `elimExSF` -/

theorem splitByMask_spec {α : Type} :
    ∀ (ls : List α) (mask : List Bool) (h : ls.length = mask.length),
      (splitByMask ls mask).1.length + (splitByMask ls mask).2.length = ls.length ∧
      ∃ e : Fin (splitByMask ls mask).1.length ⊕ Fin (splitByMask ls mask).2.length ≃ Fin ls.length,
        (∀ i, (splitByMask ls mask).1[i.val] = ls[(e (.inl i)).val] ∧
          mask[(e (.inl i)).val]'(h ▸ (e (.inl i)).isLt) = true) ∧
        (∀ j, (splitByMask ls mask).2[j.val] = ls[(e (.inr j)).val] ∧
          mask[(e (.inr j)).val]'(h ▸ (e (.inr j)).isLt) = false)
  | [], [], _ => by
    dsimp only [splitByMask, List.length_nil]
    exact ⟨rfl, Equiv.equivOfIsEmpty _ _, fun i => i.elim0, fun j => j.elim0⟩
  | x :: xs, true :: bs, h => by
    obtain ⟨hlen, e, h1, h2⟩ := splitByMask_spec xs bs (by simpa using h)
    dsimp only [splitByMask, List.length_cons]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · refine
        { toFun := fun
            | .inl i => Fin.cases 0 (fun i' => (e (.inl i')).succ) i
            | .inr j => (e (.inr j)).succ
          invFun := Fin.cases (.inl 0) (fun k => match e.symm k with
            | .inl i' => .inl i'.succ
            | .inr j => .inr j)
          left_inv := fun
            | .inl i => Fin.cases rfl (fun i' => by simp) i
            | .inr j => by simp
          right_inv := Fin.cases rfl (fun k => by
            dsimp only
            cases hk : e.symm k with
            | inl i' =>
              have h' : e (.inl i') = k := by rw [← hk, Equiv.apply_symm_apply]
              simp [hk, h']
            | inr j =>
              have h' : e (.inr j) = k := by rw [← hk, Equiv.apply_symm_apply]
              simp [hk, h']) }
    · intro i
      exact Fin.cases ⟨rfl, rfl⟩ (fun i' => h1 i') i
    · exact h2
  | x :: xs, false :: bs, h => by
    obtain ⟨hlen, e, h1, h2⟩ := splitByMask_spec xs bs (by simpa using h)
    dsimp only [splitByMask, List.length_cons]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · refine
        { toFun := fun
            | .inl i => (e (.inl i)).succ
            | .inr j => Fin.cases 0 (fun j' => (e (.inr j')).succ) j
          invFun := Fin.cases (.inr 0) (fun k => match e.symm k with
            | .inl i => .inl i
            | .inr j' => .inr j'.succ)
          left_inv := fun
            | .inl i => by simp
            | .inr j => Fin.cases rfl (fun j' => by simp) j
          right_inv := Fin.cases rfl (fun k => by
            dsimp only
            cases hk : e.symm k with
            | inl i =>
              have h' : e (.inl i) = k := by rw [← hk, Equiv.apply_symm_apply]
              simp [hk, h']
            | inr j' =>
              have h' : e (.inr j') = k := by rw [← hk, Equiv.apply_symm_apply]
              simp [hk, h']) }
    · exact h1
    · intro j
      exact Fin.cases ⟨rfl, rfl⟩ (fun j' => h2 j') j

theorem sum_fin_eq_list_sum_map {α : Type} (ls : List α) (f : α → ℕ) :
    (∑ i : Fin ls.length, f ls[i.val]) = (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons x rest ih =>
    exact (Fin.sum_univ_succ (fun i : Fin (rest.length + 1) => f (x :: rest)[i.val])).trans
      (by simpa using congrArg (f x + ·) ih)

theorem card_fin_filter_eq_length_filter {α : Type} (ls : List α) (p : α → Bool) :
    (Finset.univ.filter fun r : Fin ls.length => p ls[r.val] = true).card =
      (ls.filter p).length := by
  induction ls with
  | nil => simp
  | cons x rest ih =>
    let S' : Finset (Fin rest.length) := Finset.univ.filter fun r => p rest[r.val] = true
    have hsplit : (Finset.univ.filter fun r : Fin (x :: rest).length => p (x :: rest)[r.val] = true) =
        if p x = true then insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective _⟩)
        else S'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext r
      refine Fin.cases ?_ (fun j => ?_) r
      · split_ifs with hx <;> simp [hx]
      · split_ifs with hx <;> simp [S']
    rw [hsplit]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, ih]
      simp [hx]
    · rw [Finset.card_map, ih]
      simp [hx]

set_option maxHeartbeats 400000 in
theorem elimExClause_iff {n : ℕ} (xs : Fin n → ℕ) (cls : List Lit) :
    (elimExClause cls).eval xs ↔ ∃ y : ℕ, 0 < y ∧ ∀ lit ∈ cls, Lit.eval (Fin.snoc xs y) lit := by
  classical
  unfold elimExClause
  set pos0 := cls.filterMap fun l => if l.1 then some l.2 else none
  set neg := cls.filterMap fun l => if !l.1 then some l.2 else none
  have hcls_iff : ∀ y : ℕ, (∀ lit ∈ cls, Lit.eval (Fin.snoc xs y) lit) ↔
      (∀ p ∈ pos0, CardAtLeast p.1 fun q => p.2.eval (expEnv (Fin.snoc xs y) q)) ∧
      (∀ p ∈ neg, ¬ CardAtLeast p.1 fun q => p.2.eval (expEnv (Fin.snoc xs y) q)) := by
    intro y
    constructor
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · simp only [pos0, List.mem_filterMap] at hp
        obtain ⟨⟨b, k, φ⟩, hmem, heq⟩ := hp
        cases b <;> simp at heq
        cases heq
        exact h (true, k, φ) hmem
      · simp only [neg, List.mem_filterMap] at hp
        obtain ⟨⟨b, k, φ⟩, hmem, heq⟩ := hp
        cases b <;> simp at heq
        cases heq
        exact h (false, k, φ) hmem
    · rintro ⟨hpos, hneg⟩ ⟨b, k, φ⟩ hmem
      cases b
      · exact hneg (k, φ) (List.mem_filterMap.2 ⟨(false, k, φ), hmem, rfl⟩)
      · exact hpos (k, φ) (List.mem_filterMap.2 ⟨(true, k, φ), hmem, rfl⟩)
  dsimp only
  split_ifs with hbad_neg
  · -- Some negated literal has `l = 0` or `β.evalZ = true`, so unsatisfiable!
    simp only [SF.eval, false_iff, not_exists, not_and]
    intro y _ h
    obtain ⟨-, hneg⟩ := (hcls_iff y).1 h
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hbad_neg
    obtain ⟨⟨l, β⟩, hmem, hl0 | hβz⟩ := hbad_neg
    · subst hl0; exact hneg (0, β) hmem (cardAtLeast_zero _)
    · have hβ0 : β.eval (fun _ => 0) := (PF.evalZ_iff β).1 hβz
      have hcof : {q : Prime | ¬ β.eval (expEnv (Fin.snoc xs y) q)}.Finite :=
        (finite_expEnv_ne_zero (Fin.snoc xs y)).subset fun q hq => fun heq => hq (heq ▸ hβ0)
      exact hneg (l, β) hmem (cardAtLeast_of_cofinite hcof l)
  · simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and, not_or] at hbad_neg
    set pos := pos0.filter fun p => p.1 != 0 && !p.2.evalZ
    set goodBody : PF := conjPF (neg.map fun p => PF.mkNot p.2)
    set good : PF := elimExNat goodBody
    set bad : PF := PF.mkNot good
    set M : ℕ := (pos.map Prod.fst).sum + (neg.map fun p => p.1 - 1).sum
    set width : ℕ := pos.length + neg.length
    have hgoodBody0 : goodBody.eval (fun _ => 0) := by
      rw [eval_conjPF]
      intro ψ hψ
      obtain ⟨⟨l, β⟩, hmem, rfl⟩ := List.mem_map.1 hψ
      rw [PF.eval_mkNot, ← PF.evalZ_iff]
      exact (hbad_neg (l, β) hmem).2
    have hcons0 : cons (0 : ℤ) (fun _ => 0) = fun _ => 0 := by
      funext j; cases j <;> rfl
    have hgood0 : good.eval (fun _ => 0) :=
      (elimExNat_iff goodBody (fun _ => 0)).2 ⟨0, by simpa [hcons0] using hgoodBody0⟩
    have hbad_fin : {q : Prime | bad.eval (expEnv xs q)}.Finite :=
      (finite_expEnv_ne_zero xs).subset fun q hq => fun heq => by
        simp only [Set.mem_ofPred_eq, bad, PF.eval_mkNot, heq] at hq
        exact hq hgood0
    let BadSet : Finset Prime := hbad_fin.toFinset
    have hBadSet : ∀ q, bad.eval (expEnv xs q) ↔ q ∈ BadSet :=
      fun q => (hbad_fin.mem_toFinset).symm
    simp only [SF.eval_disjSF, List.mem_map, exists_exists_and_eq_and, List.mem_filter]
    constructor
    · -- Forward: from a valid `slots` and `mask`, construct `y > 0`!
      rintro ⟨slots, ⟨hsl_mem, hsl_val⟩, mask, hmask_mem, hcond⟩
      simp only [SF.eval_mkAnd, SF.eval_mkNot, SF.eval] at hcond
      obtain ⟨hB_ge, hB_lt, hHallB, hHallG⟩ := hcond
      set ws : List PF := slots.map fun s => elimExNat (cellPF pos neg s)
      set wsB := (splitByMask ws mask).1
      set wsG := (splitByMask ws mask).2
      have hmask_len : mask.length = slots.length := length_of_mem_allBoolLists hmask_mem
      have hws_len : ws.length = slots.length := by simp [ws]
      obtain ⟨hsplit_len, e, he1, he2⟩ := splitByMask_spec ws mask (hws_len.trans hmask_len.symm)
      -- 1. Match `wsB` bijectively onto `BadSet`
      have hB_card : BadSet.card = wsB.length := by
        have h1 : wsB.length ≤ BadSet.card := (cardAtLeast_iff_finset_card BadSet hBadSet _).1 hB_ge
        have h2 : ¬ wsB.length + 1 ≤ BadSet.card := fun h =>
          hB_lt ((cardAtLeast_iff_finset_card BadSet hBadSet _).2 h)
        omega
      obtain ⟨fB, hfB_inj, hfB⟩ := (hallSF_iff_exists_inj_fin xs bad wsB BadSet hBadSet).1 hHallB
      have hfB_surj : ∀ q ∈ BadSet, ∃ i : Fin wsB.length, fB i = q := by
        have hEq : Finset.univ.image fB = BadSet :=
          Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => (hfB i).1)
            (by rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_fin, hB_card])
        intro q hq
        rw [← hEq] at hq
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hq
        exact ⟨i, hi⟩
      -- 2. Match `wsG` injectively into `Good` (disjoint from `BadSet`)
      obtain ⟨fG, hfG_inj, hfG⟩ := (hallSF_iff_exists_inj xs good wsG).1 hHallG
      -- 3. Combine into `f : Fin slots.length → Prime`
      let f : Fin slots.length → Prime := fun r =>
        match e.symm (r.cast hws_len.symm) with
        | .inl i => fB i
        | .inr j => fG j
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ heq
        have hsym : e.symm (r₁.cast hws_len.symm) = e.symm (r₂.cast hws_len.symm) := by
          dsimp only [f] at heq
          rcases h1 : e.symm (r₁.cast hws_len.symm) with i₁ | j₁ <;>
            rcases h2 : e.symm (r₂.cast hws_len.symm) with i₂ | j₂ <;>
            (rw [h1, h2] at heq; dsimp only at heq)
          · exact congrArg Sum.inl (hfB_inj heq)
          · exfalso
            have hbad_q : bad.eval (expEnv xs (fB i₁)) := (hBadSet (fB i₁)).2 (hfB i₁).1
            have hgood_q : good.eval (expEnv xs (fG j₂)) := (hfG j₂).1
            rw [heq] at hbad_q
            exact (PF.eval_mkNot good _).1 hbad_q hgood_q
          · exfalso
            have hbad_q : bad.eval (expEnv xs (fB i₂)) := (hBadSet (fB i₂)).2 (hfB i₂).1
            have hgood_q : good.eval (expEnv xs (fG j₁)) := (hfG j₁).1
            rw [← heq] at hbad_q
            exact (PF.eval_mkNot good _).1 hbad_q hgood_q
          · exact congrArg Sum.inr (hfG_inj heq)
        exact Fin.ext (by have := congrArg Fin.val (e.symm.injective hsym); simpa using this)
      have hf_cell : ∀ r : Fin slots.length,
          ∃ y_r : ℕ, (cellPF pos neg slots[r.val]).eval (cons (y_r : ℤ) (expEnv xs (f r))) := by
        intro r
        rw [← elimExNat_iff]
        have hws_r : ws[r.val]'(by omega) = elimExNat (cellPF pos neg slots[r.val]) := by
          simp [ws]
        rw [← hws_r]
        dsimp only [f]
        cases h : e.symm (r.cast hws_len.symm) with
        | inl i =>
          have hwi := (he1 i).1
          have hri : (e (.inl i)).val = r.val := by
            have := e.apply_symm_apply (r.cast hws_len.symm)
            rw [h] at this; exact congrArg Fin.val this
          have hEq : ws[r.val]'(by omega) = wsB[i.val] := by
            rw [hwi]; congr 1; exact hri.symm
          rw [hEq]
          exact (hfB i).2
        | inr j =>
          have hwj := (he2 j).1
          have hrj : (e (.inr j)).val = r.val := by
            have := e.apply_symm_apply (r.cast hws_len.symm)
            rw [h] at this; exact congrArg Fin.val this
          have hEq : ws[r.val]'(by omega) = wsG[j.val] := by
            rw [hwj]; congr 1; exact hrj.symm
          rw [hEq]
          exact (hfG j).2
      choose y_slot hy_slot using hf_cell
      have hf_cover_bad : ∀ q : Prime, q ∉ Set.range f → good.eval (expEnv xs q) := by
        intro q hq
        by_contra hng
        have hqB : q ∈ BadSet := (hBadSet q).1 ((PF.eval_mkNot good _).2 hng)
        obtain ⟨i, rfl⟩ := hfB_surj q hqB
        apply hq
        refine ⟨(e (.inl i)).cast hws_len, ?_⟩
        simp [f]
      have hgood_witness : ∀ q : Prime, good.eval (expEnv xs q) →
          ∃ y_q : ℕ, goodBody.eval (cons (y_q : ℤ) (expEnv xs q)) :=
        fun q hq => (elimExNat_iff goodBody _).1 hq
      -- Define `g : Prime → ℕ` with finite support
      let g : Prime → ℕ := fun q =>
        if h : ∃ r : Fin slots.length, f r = q then y_slot h.choose
        else if h0 : expEnv xs q = fun _ => 0 then 0
        else (hgood_witness q (hf_cover_bad q fun ⟨r, hr⟩ => h ⟨r, hr⟩)).choose
      have hg_fin : {q : Prime | g q ≠ 0}.Finite := by
        refine ((Finset.univ.image f).finite_toSet.union (finite_expEnv_ne_zero xs)).subset
          fun q hq => ?_
        by_contra hnot
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, not_or, not_exists, not_not] at hnot
        apply hq
        simp only [g, Set.mem_ofPred_eq]
        rw [dif_neg (by rintro ⟨r, hr⟩; exact hnot.1 r hr), dif_pos hnot.2]
      let y : ℕ := ofExp g hg_fin
      have hy_pos : 0 < y := ofExp_pos g hg_fin
      have hy_slot_eq : ∀ r : Fin slots.length,
          (cellPF pos neg slots[r.val]).eval (expEnv (Fin.snoc xs y) (f r)) := by
        intro r
        rw [expEnv_snoc, factorization_ofExp]
        have hgr : g (f r) = y_slot r := by
          simp only [g, dif_pos (⟨r, rfl⟩ : ∃ r', f r' = f r)]
          congr 1
          exact hf_inj (Exists.choose_spec (⟨r, rfl⟩ : ∃ r', f r' = f r))
        rw [hgr]
        exact hy_slot r
      have hy_other_good : ∀ q : Prime, q ∉ Set.range f →
          goodBody.eval (expEnv (Fin.snoc xs y) q) := by
        intro q hq
        rw [expEnv_snoc, factorization_ofExp]
        have hno : ¬ ∃ r : Fin slots.length, f r = q := fun ⟨r, hr⟩ => hq ⟨r, hr⟩
        simp only [g, dif_neg hno]
        split_ifs with h0
        · rw [h0]
          simpa [show cons (0 : ℤ) (fun _ => 0) = fun _ => 0 by funext j; cases j <;> rfl] using
            hgoodBody0
        · exact (hgood_witness q (hf_cover_bad q hq)).choose_spec
      have hslot_len : ∀ s ∈ slots, s.length = width := by
        intro s hs
        have hmem_ne : s ∈ nonemptyBoolLists width := by
          have : ∀ m (ls : List (List Bool)), ls ∈ listsUpTo (nonemptyBoolLists width) m →
              ∀ x ∈ ls, x ∈ nonemptyBoolLists width := by
            intro m
            induction m with
            | zero => intro ls hls; simp [listsUpTo] at hls; subst hls; simp
            | succ m ih =>
              intro ls hls
              simp only [listsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map] at hls
              rcases hls with rfl | ⟨x, hx, rest, hrest, rfl⟩
              · simp
              · rintro y hy
                rcases List.mem_cons.1 hy with rfl | hy
                · exact hx
                · exact ih rest hrest y hy
          exact this M slots hsl_mem s hs
        have hmem_all : s ∈ allBoolLists width := (List.mem_filter.1 hmem_ne).1
        exact length_of_mem_allBoolLists hmem_all
      -- Verify all literals in `cls` hold for `y`!
      refine ⟨y, hy_pos, (hcls_iff y).2 ⟨?_, ?_⟩⟩
      · intro ⟨k, α⟩ hα
        by_cases hk0 : k = 0
        · subst hk0; exact cardAtLeast_zero _
        · by_cases hαz : α.evalZ = true
          · have hα0 : α.eval (fun _ => 0) := (PF.evalZ_iff α).1 hαz
            have hcof : {q : Prime | ¬ α.eval (expEnv (Fin.snoc xs y) q)}.Finite :=
              (finite_expEnv_ne_zero (Fin.snoc xs y)).subset fun q hq => fun heq => hq (heq ▸ hα0)
            exact cardAtLeast_of_cofinite hcof k
          · have hαpos : (k, α) ∈ pos := List.mem_filter.2 ⟨hα, by simp [hk0, hαz]⟩
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hαpos
            have hval := Bool.and_eq_true_iff.1 hsl_val
            have hpos_val := (List.all_eq_true.1 hval.1) ⟨i, hi⟩ (List.mem_finRange _)
            simp only [decide_eq_true_eq] at hpos_val
            let S : Finset (Fin slots.length) :=
              Finset.univ.filter fun r => slots[r.val].getD i false = true
            have hScard : k ≤ S.card := by
              have heq_k : pos[i].1 = k := by rw [heq]
              rw [← heq_k]
              have hlen_eq : S.card = (slots.filter fun s => s.getD i false).length :=
                card_fin_filter_eq_length_filter slots (fun s => s.getD i false)
              omega
            obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
            refine ⟨T.image f, by rw [Finset.card_image_of_injective _ hf_inj, hTcard], fun q hq => ?_⟩
            obtain ⟨r, hrT, rfl⟩ := Finset.mem_image.1 hq
            have hrS : slots[r.val].getD i false = true := (Finset.mem_filter.1 (hTS hrT)).2
            have hcell := (eval_cellPF pos neg slots[r.val] (hslot_len _ (List.getElem_mem _)) _).1
              (hy_slot_eq r)
            have hi_cell := hcell.1 ⟨i, hi⟩
            have hlt_s : i < slots[r.val].length := by
              have := hslot_len slots[r.val] (List.getElem_mem _); omega
            have hget : slots[r.val][i]'hlt_s = true := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s] at hrS
              simpa using hrS
            have := hi_cell.2 hget
            rwa [heq] at this
      · intro ⟨l, β⟩ hβ
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 hβ
        have hval := Bool.and_eq_true_iff.1 hsl_val
        have hneg_val := (List.all_eq_true.1 hval.2) ⟨j, hj⟩ (List.mem_finRange _)
        simp only [decide_eq_true_eq] at hneg_val
        let S : Finset (Fin slots.length) :=
          Finset.univ.filter fun r => slots[r.val].getD (pos.length + j) false = true
        have hsub : ∀ q : Prime, β.eval (expEnv (Fin.snoc xs y) q) → q ∈ S.image f := by
          intro q hqβ
          by_cases hmem : q ∈ Set.range f
          · obtain ⟨r, rfl⟩ := hmem
            refine Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            have hcell := (eval_cellPF pos neg slots[r.val] (hslot_len _ (List.getElem_mem _)) _).1
              (hy_slot_eq r)
            have hj_cell := hcell.2 ⟨j, hj⟩
            have hlt_s : pos.length + j < slots[r.val].length := by
              have := hslot_len slots[r.val] (List.getElem_mem _); omega
            have hbit : slots[r.val][pos.length + j]'hlt_s = true :=
              hj_cell.1 (by rwa [heq])
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_s]
            simpa using hbit
          · exfalso
            have hgb := (eval_conjPF _ _).1 (hy_other_good q hmem) (PF.mkNot β)
              (List.mem_map.2 ⟨(l, β), hβ, rfl⟩)
            exact (PF.eval_mkNot β _).1 hgb hqβ
        rintro ⟨T, hTcard, hT⟩
        have hTsub : T ⊆ S.image f := fun q hq => hsub q (hT q hq)
        have hle : T.card ≤ S.card := (Finset.card_le_card hTsub).trans Finset.card_image_le
        have hlen_eq : S.card = (slots.filter fun s => s.getD (pos.length + j) false).length :=
          card_fin_filter_eq_length_filter slots (fun s => s.getD (pos.length + j) false)
        have heq_l : neg[j].1 = l := by rw [heq]
        omega
    · -- Backward: from `y > 0`, construct a valid `slots` and `mask`!
      rintro ⟨y, -, hcls⟩
      obtain ⟨hpos0, hneg⟩ := (hcls_iff y).1 hcls
      -- 1. For each `j < neg.length`, the set of primes satisfying `neg[j]` is finite of size `< l_j`
      have hneg_fin : ∀ j : Fin neg.length,
          ∃ S : Finset Prime, S.card < (neg[j.val]).1 ∧
            ∀ q, (neg[j.val]).2.eval (expEnv (Fin.snoc xs y) q) ↔ q ∈ S := by
        intro j
        have hβz : (neg[j.val]).2.evalZ = false :=
          Bool.eq_false_iff.2 (hbad_neg _ (List.getElem_mem _)).2
        have hfin : {q : Prime | (neg[j.val]).2.eval (expEnv (Fin.snoc xs y) q)}.Finite :=
          (finite_expEnv_ne_zero (Fin.snoc xs y)).subset fun q hq => fun heq => by
            simp only [Set.mem_ofPred_eq, heq] at hq
            exact Bool.false_ne_true (hβz ▸ (PF.evalZ_iff _).2 hq)
        refine ⟨hfin.toFinset, ?_, fun q => hfin.mem_toFinset.symm⟩
        by_contra hge
        push Not at hge
        exact hneg _ (List.getElem_mem _)
          ((cardAtLeast_iff_finset_card hfin.toFinset (fun q => hfin.mem_toFinset.symm) _).2 hge)
      choose Bsets hBcard hBmem using hneg_fin
      -- 2. For each `i < pos.length`, pick `k_i` primes satisfying `pos[i]`
      have hpos_pick : ∀ i : Fin pos.length,
          ∃ A : Finset Prime, A.card = (pos[i.val]).1 ∧
            ∀ q ∈ A, (pos[i.val]).2.eval (expEnv (Fin.snoc xs y) q) := by
        intro i
        have hmem : pos[i.val] ∈ pos0 := (List.mem_filter.1 (List.getElem_mem _)).1
        exact hpos0 _ hmem
      choose Asets hAcard hAmem using hpos_pick
      -- 3. Take `E = (⋃ A_i) ∪ (⋃ B_j)`
      let E : Finset Prime := (Finset.univ.biUnion Asets) ∪ (Finset.univ.biUnion Bsets)
      have hE_card : E.card ≤ M := by
        have h1 : (Finset.univ.biUnion Asets).card ≤ (pos.map Prod.fst).sum := by
          calc (Finset.univ.biUnion Asets).card
              ≤ ∑ i : Fin pos.length, (Asets i).card := Finset.card_biUnion_le
            _ = ∑ i : Fin pos.length, (pos[i.val]).1 := Finset.sum_congr rfl fun i _ => hAcard i
            _ = (pos.map Prod.fst).sum := sum_fin_eq_list_sum_map pos Prod.fst
        have h2 : (Finset.univ.biUnion Bsets).card ≤ (neg.map fun p => p.1 - 1).sum := by
          calc (Finset.univ.biUnion Bsets).card
              ≤ ∑ j : Fin neg.length, (Bsets j).card := Finset.card_biUnion_le
            _ ≤ ∑ j : Fin neg.length, ((neg[j.val]).1 - 1) :=
                Finset.sum_le_sum fun j _ => by have := hBcard j; omega
            _ = (neg.map fun p => p.1 - 1).sum := sum_fin_eq_list_sum_map neg (fun p => p.1 - 1)
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      -- 4. Enumerate `E` as `eList : List Prime` and build `slots` and `mask`
      let eList : List Prime := E.toList
      have heList_len : eList.length = E.card := Finset.length_toList E
      have heList_nodup : eList.Nodup := Finset.nodup_toList E
      let slotOf (q : Prime) : List Bool :=
        (pos.map fun p => decide (p.2.eval (expEnv (Fin.snoc xs y) q))) ++
        (neg.map fun p => decide (p.2.eval (expEnv (Fin.snoc xs y) q)))
      let slots : List (List Bool) := eList.map slotOf
      let mask : List Bool := eList.map fun q => decide (bad.eval (expEnv xs q))
      refine ⟨slots, ⟨?_, ?_⟩, mask, mem_allBoolLists (by simp [mask, slots]), ?_⟩
      · refine mem_listsUpTo (by simp [slots, heList_len, hE_card]) fun s hs => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
        refine List.mem_filter.2 ⟨mem_allBoolLists (by simp [slotOf, width]), ?_⟩
        have hqE : q ∈ E := (Finset.mem_toList).1 hq
        simp only [List.any_eq_true, id_eq, slotOf, List.mem_append, List.mem_map,
          decide_eq_true_eq]
        rcases Finset.mem_union.1 hqE with hA | hB
        · obtain ⟨i, -, hqi⟩ := Finset.mem_biUnion.1 hA
          exact ⟨true, Or.inl ⟨pos[i.val], List.getElem_mem _, decide_eq_true (hAmem i q hqi)⟩, rfl⟩
        · obtain ⟨j, -, hqj⟩ := Finset.mem_biUnion.1 hB
          exact ⟨true, Or.inr ⟨neg[j.val], List.getElem_mem _,
            decide_eq_true ((hBmem j q).2 hqj)⟩, rfl⟩
      · -- `validSlotList pos neg slots = true`
        simp only [validSlotList, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          true_implies, decide_eq_true_eq]
        constructor
        · intro i
          have hsub : Asets i ⊆ (eList.filter fun q => (slotOf q).getD i.val false).toFinset := by
            intro q hq
            simp only [List.mem_toFinset, List.mem_filter]
            refine ⟨Finset.mem_toList.2 (Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hq⟩)), ?_⟩
            have hlt : i.val < (slotOf q).length := by simp [slotOf]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp [slotOf, List.getElem_append_left i.isLt, hAmem i q hq]
          have hcard := Finset.card_le_card hsub
          rw [hAcard i] at hcard
          have hlen_le : (eList.filter fun q => (slotOf q).getD i.val false).toFinset.card ≤
              (slots.filter fun s => s.getD i.val false).length := by
            rw [List.filter_map, List.length_map]
            exact List.toFinset_card_le _
          exact hcard.trans hlen_le
        · intro j
          have hlen_eq : (slots.filter fun s => s.getD (pos.length + j.val) false).length =
              (eList.filter fun q => (slotOf q).getD (pos.length + j.val) false).toFinset.card := by
            rw [List.filter_map, List.length_map,
              List.toFinset_card_of_nodup (heList_nodup.filter _)]
            rfl
          rw [hlen_eq]
          have hsub : (eList.filter fun q => (slotOf q).getD (pos.length + j.val) false).toFinset ⊆
              Bsets j := by
            intro q hq
            simp only [List.mem_toFinset, List.mem_filter] at hq
            have hlt : pos.length + j.val < (slotOf q).length := by simp [slotOf]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hq
            have hq2 := hq.2
            simp [slotOf] at hq2
            exact (hBmem j q).1 hq2
          exact (Finset.card_le_card hsub).trans_lt (hBcard j)
      · -- Hall conditions hold for `slots` and `mask`!
        have hBad_sub_E : BadSet ⊆ E := by
          intro q hq
          by_contra hqE
          have hng : ¬ good.eval (expEnv xs q) := (PF.eval_mkNot good _).1 ((hBadSet q).2 hq)
          apply hng
          refine (elimExNat_iff goodBody _).2 ⟨y.factorization q.1, ?_⟩
          rw [← expEnv_snoc, eval_conjPF]
          intro ψ hψ
          obtain ⟨⟨l, β⟩, hβ, rfl⟩ := List.mem_map.1 hψ
          obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 hβ
          rw [PF.eval_mkNot]
          intro hqβ
          apply hqE
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩)
          exact (hBmem ⟨j, hj⟩ q).1 (by rwa [heq])
        set ws : List PF := slots.map fun s => elimExNat (cellPF pos neg s)
        have hws_len : ws.length = eList.length := by simp [ws, slots]
        have hmask_len : mask.length = eList.length := by simp [mask]
        obtain ⟨-, e, he1, he2⟩ := splitByMask_spec ws mask (hws_len.trans hmask_len.symm)
        have hcell_ok : ∀ r : Fin eList.length,
            (ws[r.val]'(by omega)).eval (expEnv xs eList[r.val]) := by
          intro r
          have hws_r : ws[r.val]'(by omega) = elimExNat (cellPF pos neg (slotOf eList[r.val])) := by
            simp [ws, slots]
          rw [hws_r, elimExNat_iff]
          refine ⟨y.factorization eList[r.val].1, ?_⟩
          rw [← expEnv_snoc, eval_cellPF pos neg (slotOf eList[r.val]) (by simp [slotOf])]
          refine ⟨fun i => ?_, fun j => ?_⟩
          · simp [slotOf, List.getElem_append_left i.isLt]
          · simp [slotOf, List.getElem_append_right (Nat.le_add_right _ _)]
        have hB_eq : (splitByMask ws mask).1.length = BadSet.card := by
          have hbij : Finset.univ.image (fun i : Fin (splitByMask ws mask).1.length =>
              eList[(e (.inl i)).val]'(by omega)) = BadSet := by
            ext q
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              have hm := (he1 i).2
              simp [mask] at hm
              exact (hBadSet _).1 hm
            · intro hqB
              have hqE : q ∈ eList := Finset.mem_toList.2 (hBad_sub_E hqB)
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hqE
              cases hs : e.symm ⟨k, by omega⟩ with
              | inl i =>
                refine ⟨i, ?_⟩
                have : (e (.inl i)).val = k := by
                  have := e.apply_symm_apply ⟨k, by omega⟩
                  rw [hs] at this; exact congrArg Fin.val this
                simp [this]
              | inr j =>
                exfalso
                have hm := (he2 j).2
                have : (e (.inr j)).val = k := by
                  have := e.apply_symm_apply ⟨k, by omega⟩
                  rw [hs] at this; exact congrArg Fin.val this
                simp [mask, this] at hm
                exact hm ((hBadSet _).2 hqB)
          rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
          intro i₁ i₂ h
          have hidx : (⟨(e (.inl i₁)).val, by omega⟩ : Fin eList.length) =
              ⟨(e (.inl i₂)).val, by omega⟩ := (List.nodup_iff_injective_getElem.1 heList_nodup) h
          exact Sum.inl.inj (e.injective (Fin.ext (congrArg (Fin.val (n := eList.length)) hidx)))
        simp only [SF.eval_mkAnd, SF.eval_mkNot, SF.eval]
        refine ⟨(cardAtLeast_iff_finset_card BadSet hBadSet _).2 (by omega),
          fun h => by have := (cardAtLeast_iff_finset_card BadSet hBadSet _).1 h; omega, ?_, ?_⟩
        · rw [hallSF_iff_exists_inj_fin xs bad _ BadSet hBadSet]
          refine ⟨fun i => eList[(e (.inl i)).val]'(by omega), ?_, fun i => ?_⟩
          · intro i₁ i₂ h
            have hidx : (⟨(e (.inl i₁)).val, by omega⟩ : Fin eList.length) =
                ⟨(e (.inl i₂)).val, by omega⟩ := (List.nodup_iff_injective_getElem.1 heList_nodup) h
            exact Sum.inl.inj (e.injective (Fin.ext (congrArg (Fin.val (n := eList.length)) hidx)))
          · refine ⟨?_, ?_⟩
            · have hm := (he1 i).2; simp [mask] at hm; exact (hBadSet _).1 hm
            · rw [(he1 i).1]; exact hcell_ok ⟨(e (.inl i)).val, by omega⟩
        · rw [hallSF_iff_exists_inj xs good]
          refine ⟨fun j => eList[(e (.inr j)).val]'(by omega), ?_, fun j => ?_⟩
          · intro j₁ j₂ h
            have hidx : (⟨(e (.inr j₁)).val, by omega⟩ : Fin eList.length) =
                ⟨(e (.inr j₂)).val, by omega⟩ := (List.nodup_iff_injective_getElem.1 heList_nodup) h
            exact Sum.inr.inj (e.injective (Fin.ext (congrArg (Fin.val (n := eList.length)) hidx)))
          · refine ⟨?_, ?_⟩
            · have hm := (he2 j).2; simp [mask, bad] at hm; exact hm
            · rw [(he2 j).1]; exact hcell_ok ⟨(e (.inr j)).val, by omega⟩

theorem elimExSF_iff {n : ℕ} (xs : Fin n → ℕ) (φ : SF) :
    (elimExSF φ).eval xs ↔ ∃ y : ℕ, 0 < y ∧ φ.eval (Fin.snoc xs y) := by
  unfold elimExSF
  rw [SF.eval_disjSF]
  simp only [List.mem_map, exists_exists_and_eq_and, elimExClause_iff]
  constructor
  · rintro ⟨cls, hcls, y, hy, hlit⟩
    exact ⟨y, hy, (toDNF_iff (Fin.snoc xs y) true φ).1 ⟨cls, hcls, hlit⟩⟩
  · rintro ⟨y, hy, hφ⟩
    obtain ⟨cls, hcls, hlit⟩ := (toDNF_iff (Fin.snoc xs y) true φ).2 hφ
    exact ⟨cls, hcls, y, hy, hlit⟩

/-! ### Translating `mulLang` formulas to `SF` and the decision procedure -/

/-- Whether a `mulLang` term evaluates to `0` under the zero-mask `z`. -/
def termHasZero {n : ℕ} (z : Fin n → Bool) : mulLang.Term (Empty ⊕ Fin n) → Bool
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => z i
  | .func .mul ts => termHasZero z (ts 0) || termHasZero z (ts 1)

/-- The linear form of prime exponents of a `mulLang` term. -/
def termLin {n : ℕ} : mulLang.Term (Empty ⊕ Fin n) → Lin
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => Lin.var (n - 1 - i.val)
  | .func .mul ts => (termLin (ts 0)).add (termLin (ts 1))

theorem termHasZero_iff {n : ℕ} (z : Fin n → Bool) (xs : Fin n → ℕ)
    (hz : ∀ i, z i = true ↔ xs i = 0) (t : mulLang.Term (Empty ⊕ Fin n)) :
    termHasZero z t = true ↔ t.realize (Sum.elim Empty.elim xs) = 0 := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i => exact hz i
  | func f ts ih =>
    cases f with
    | mul =>
      change (termHasZero z (ts 0) || termHasZero z (ts 1)) = true ↔
        (ts 0).realize (Sum.elim Empty.elim xs) * (ts 1).realize (Sum.elim Empty.elim xs) = 0
      rw [Bool.or_eq_true, ih 0, ih 1, mul_eq_zero]

theorem factorization_term {n : ℕ} (z : Fin n → Bool) (xs : Fin n → ℕ)
    (hz : ∀ i, z i = true ↔ xs i = 0) (t : mulLang.Term (Empty ⊕ Fin n))
    (ht : termHasZero z t = false) (p : Prime) :
    ((t.realize (Sum.elim Empty.elim xs)).factorization p.1 : ℤ) =
      (termLin t).eval (expEnv xs p) := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i =>
      simp only [Term.realize_var, Sum.elim_inr, termLin, expEnv]
      exact (eval_var_envOf (fun i => ((xs i).factorization p.1 : ℤ)) i).symm
  | func f ts ih =>
    cases f with
    | mul =>
      simp only [termHasZero, Bool.or_eq_false_iff] at ht
      have h0 : (ts 0).realize (Sum.elim Empty.elim xs) ≠ 0 :=
        fun h => Bool.false_ne_true (ht.1 ▸ (termHasZero_iff z xs hz (ts 0)).2 h)
      have h1 : (ts 1).realize (Sum.elim Empty.elim xs) ≠ 0 :=
        fun h => Bool.false_ne_true (ht.2 ▸ (termHasZero_iff z xs hz (ts 1)).2 h)
      change (((ts 0).realize (Sum.elim Empty.elim xs) *
        (ts 1).realize (Sum.elim Empty.elim xs)).factorization p.1 : ℤ) = _
      rw [Nat.factorization_mul h0 h1, Finsupp.coe_add, Pi.add_apply, Nat.cast_add,
        ih 0 ht.1, ih 1 ht.2, termLin, Lin.eval_add]

/-- Translate a `mulLang` bounded formula with zero-mask `z` to an `SF` formula. -/
def toSF : {n : ℕ} → (Fin n → Bool) → mulLang.BoundedFormula Empty n → SF
  | _, _, .falsum => .ff
  | _, z, .equal t₁ t₂ =>
    match termHasZero z t₁, termHasZero z t₂ with
    | true, true => .tt
    | false, false => .mkNot (.card 1 (PF.mkNot (PF.mkEq ((termLin t₁).sub (termLin t₂)))))
    | _, _ => .ff
  | _, _, .rel r _ => Empty.elim r
  | _, z, .imp φ ψ => SF.mkOr (SF.mkNot (toSF z φ)) (toSF z ψ)
  | _, z, .all φ =>
    SF.mkAnd (toSF (Fin.snoc z true) φ).substZero
      (SF.mkNot (elimExSF (SF.mkNot (toSF (Fin.snoc z false) φ))))

theorem toSF_iff : ∀ {n : ℕ} (z : Fin n → Bool) (φ : mulLang.BoundedFormula Empty n)
    (xs : Fin n → ℕ), (∀ i, z i = true ↔ xs i = 0) →
      ((toSF z φ).eval xs ↔ φ.Realize Empty.elim xs)
  | _, _, .falsum, _, _ => by simp [toSF, SF.eval, BoundedFormula.Realize]
  | _, z, .equal t₁ t₂, xs, hz => by
    simp only [toSF, BoundedFormula.Realize]
    cases h1 : termHasZero z t₁ <;> cases h2 : termHasZero z t₂
    · have hne1 : t₁.realize (Sum.elim Empty.elim xs) ≠ 0 :=
        fun h => Bool.false_ne_true (h1 ▸ (termHasZero_iff z xs hz t₁).2 h)
      have hne2 : t₂.realize (Sum.elim Empty.elim xs) ≠ 0 :=
        fun h => Bool.false_ne_true (h2 ▸ (termHasZero_iff z xs hz t₂).2 h)
      simp only [SF.eval_mkNot, SF.eval, PF.eval_mkNot, PF.eval_mkEq, Lin.eval_sub, sub_eq_zero]
      constructor
      · intro h
        apply Nat.eq_of_factorization_eq hne1 hne2
        intro p
        by_cases hp : p.Prime
        · by_contra hne
          apply h
          refine ⟨{⟨p, hp⟩}, rfl, fun q hq => ?_⟩
          dsimp only
          rw [Finset.mem_singleton.1 hq, ← factorization_term z xs hz t₁ h1 ⟨p, hp⟩,
            ← factorization_term z xs hz t₂ h2 ⟨p, hp⟩]
          exact_mod_cast hne
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
            Nat.factorization_eq_zero_of_not_prime _ hp]
      · rintro heq ⟨s, hs, hsp⟩
        obtain ⟨p, hp⟩ := Finset.card_pos.1 (hs ▸ Nat.zero_lt_one)
        have hneq := hsp p hp
        dsimp only at hneq
        rw [← factorization_term z xs hz t₁ h1 p, ← factorization_term z xs hz t₂ h2 p, heq] at hneq
        exact hneq rfl
    · have hne1 : t₁.realize (Sum.elim Empty.elim xs) ≠ 0 :=
        fun h => Bool.false_ne_true (h1 ▸ (termHasZero_iff z xs hz t₁).2 h)
      have h02 : t₂.realize (Sum.elim Empty.elim xs) = 0 := (termHasZero_iff z xs hz t₂).1 h2
      simp [SF.eval, h02, hne1]
    · have h01 : t₁.realize (Sum.elim Empty.elim xs) = 0 := (termHasZero_iff z xs hz t₁).1 h1
      have hne2 : t₂.realize (Sum.elim Empty.elim xs) ≠ 0 :=
        fun h => Bool.false_ne_true (h2 ▸ (termHasZero_iff z xs hz t₂).2 h)
      simp [SF.eval, h01, Ne.symm hne2]
    · have h01 : t₁.realize (Sum.elim Empty.elim xs) = 0 := (termHasZero_iff z xs hz t₁).1 h1
      have h02 : t₂.realize (Sum.elim Empty.elim xs) = 0 := (termHasZero_iff z xs hz t₂).1 h2
      simp [SF.eval, h01, h02]
  | _, _, .rel r _, _, _ => Empty.elim r
  | _, z, .imp φ ψ, xs, hz => by
    simp only [toSF, SF.eval_mkOr, SF.eval_mkNot, toSF_iff z φ xs hz, toSF_iff z ψ xs hz,
      BoundedFormula.realize_imp]
    tauto
  | _, z, .all φ, xs, hz => by
    simp only [toSF, SF.eval_mkAnd, SF.eval_substZero, SF.eval_mkNot, elimExSF_iff,
      BoundedFormula.realize_all]
    have hz0 : ∀ i, Fin.snoc (α := fun _ => Bool) z true i = true ↔
        Fin.snoc (α := fun _ => ℕ) xs 0 i = 0 := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hz]
    have hzpos : ∀ y, 0 < y → ∀ i, Fin.snoc (α := fun _ => Bool) z false i = true ↔
        Fin.snoc (α := fun _ => ℕ) xs y i = 0 := by
      intro y hy i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Nat.ne_of_gt hy, hz]
    rw [toSF_iff (Fin.snoc z true) φ (Fin.snoc xs 0) hz0]
    constructor
    · rintro ⟨h0, hpos⟩ y
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · exact h0
      · by_contra hny
        exact hpos ⟨y, hy, (toSF_iff (Fin.snoc z false) φ (Fin.snoc xs y) (hzpos y hy)).not.2 hny⟩
    · intro h
      refine ⟨h 0, ?_⟩
      rintro ⟨y, hy, hny⟩
      exact hny ((toSF_iff (Fin.snoc z false) φ (Fin.snoc xs y) (hzpos y hy)).2 (h y))

/-- Decision procedure for Skolem arithmetic `Th(ℕ, ×)`. -/
def dp : DecisionProcedure mulLang ℕ :=
  DecisionProcedure.ofBool (fun φ => (toSF Fin.elim0 φ).evalZ) fun φ => by
    rw [SF.evalZ_iff, toSF_iff Fin.elim0 φ default (fun i => i.elim0)]
    simp only [Sentence.Realize, Formula.Realize]
    convert Iff.rfl

theorem dp_isComplete : dp.IsComplete := DecisionProcedure.ofBool_isComplete _ _

end FODecide.Skolem
