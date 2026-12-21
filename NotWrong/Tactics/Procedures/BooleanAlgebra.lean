/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import EvenWrong.Tactics.Languages
public import EvenWrong.Tactics.SetDecisionProcedure

/-!
# Decision procedure for Boolean algebras

Tarski's decision procedure for the first-order theory of Boolean algebras, via the Ershov–Tarski
ideals `I_0 ⊆ I_1 ⊆ …` and truncated elementary invariants `Inv d`.

* `InIdeal B m x` holds when `x` lies in the `m`-th Ershov–Tarski ideal of `B`: `I_0 = {⊥}` and
  `I_{m+1}` consists of joins `a ⊔ b` of an `I_m`-atomic element `a` and an `I_m`-atomless
  element `b`.
* Every element `x ∈ B` has a depth-`d` invariant `inv B d x : Inv d` recording whether `x = ⊥`,
  `x ∉ I_d`, or `x ∈ I_{m+1} \ I_m` together with its number of `I_m`-atoms capped at
  `2 ^ (d - m)` and whether it contains a nonzero `I_m`-atomless element.
* Splitting `x = a ⊔ (x \ a)` corresponds exactly to a computable relation `Splits d`, so any
  formula of quantifier depth `≤ d` can be evaluated directly on the invariants of the `2^n`
  constituents of its free variables (`evalInv`).
* Every `z : Inv d` is realized as `inv B d ⊤` in a concrete Boolean algebra `B`, so a sentence
  holds in all Boolean algebras iff `evalInv` returns `true` on every `z : Inv (depth φ)`.
-/

@[expose] public section

namespace FODecide.BooleanAlgebraDP

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ### Ershov–Tarski ideals -/

section Ideals

variable {B : Type*} [BooleanAlgebra B]

/-- The `m`-th Ershov–Tarski ideal of a Boolean algebra `B`. -/
def InIdeal (B : Type*) [BooleanAlgebra B] : ℕ → B → Prop
  | 0, x => x = ⊥
  | m + 1, x =>
    ∃ a b : B,
      (∀ y ≤ a, ¬ InIdeal B m y → ∃ p ≤ y, ¬ InIdeal B m p ∧
        ∀ z ≤ p, InIdeal B m z ∨ InIdeal B m (p \ z)) ∧
      (∀ y ≤ b, ¬ (¬ InIdeal B m y ∧ ∀ z ≤ y, InIdeal B m z ∨ InIdeal B m (y \ z))) ∧
      x = a ⊔ b

/-- `x` is an atom modulo `I_m`. -/
def At (B : Type*) [BooleanAlgebra B] (m : ℕ) (x : B) : Prop :=
  ¬ InIdeal B m x ∧ ∀ y ≤ x, InIdeal B m y ∨ InIdeal B m (x \ y)

/-- `x` is atomless modulo `I_m`. -/
def Al (B : Type*) [BooleanAlgebra B] (m : ℕ) (x : B) : Prop :=
  ∀ y ≤ x, ¬ At B m y

/-- `x` is atomic modulo `I_m`. -/
def Atc (B : Type*) [BooleanAlgebra B] (m : ℕ) (x : B) : Prop :=
  ∀ y ≤ x, ¬ InIdeal B m y → ∃ p ≤ y, At B m p

theorem inIdeal_zero_iff (x : B) : InIdeal B 0 x ↔ x = ⊥ := Iff.rfl

theorem inIdeal_succ_iff (m : ℕ) (x : B) :
    InIdeal B (m + 1) x ↔ ∃ a b : B, Atc B m a ∧ Al B m b ∧ x = a ⊔ b := Iff.rfl

private theorem inIdeal_props (B : Type*) [BooleanAlgebra B] (m : ℕ) :
    InIdeal B m ⊥ ∧
    (∀ x y : B, y ≤ x → InIdeal B m x → InIdeal B m y) ∧
    (∀ x y : B, InIdeal B m x → InIdeal B m y → InIdeal B m (x ⊔ y)) := by
  induction m with
  | zero =>
    refine ⟨rfl, fun x y hyx hx => ?_, fun x y hx hy => ?_⟩
    · rw [inIdeal_zero_iff] at hx ⊢; rw [hx] at hyx; exact le_bot_iff.1 hyx
    · rw [inIdeal_zero_iff] at hx hy ⊢; rw [hx, hy, bot_sup_eq]
  | succ m ih =>
    obtain ⟨hbot, hle, hsup⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⊥, ⊥, fun y hy hny => ?_, fun y hy hat => ?_, by simp⟩
      · exact absurd (le_bot_iff.1 hy ▸ hbot) hny
      · exact hat.1 (le_bot_iff.1 hy ▸ hbot)
    · rintro x y hyx ⟨a, b, ha, hb, rfl⟩
      refine ⟨y ⊓ a, y ⊓ b, fun z hz => ha z (hz.trans inf_le_right),
        fun z hz => hb z (hz.trans inf_le_right), ?_⟩
      rw [← inf_sup_left, inf_eq_left.2 hyx]
    · rintro x y ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      refine ⟨a₁ ⊔ a₂, b₁ ⊔ b₂, ?_, ?_, by ac_rfl⟩
      · intro z hz hnz
        have hzeq : z = (z ⊓ a₁) ⊔ (z ⊓ a₂) := by rw [← inf_sup_left, inf_eq_left.2 hz]
        by_cases h1 : InIdeal B m (z ⊓ a₁)
        · have h2 : ¬ InIdeal B m (z ⊓ a₂) := fun h2 => hnz (hzeq ▸ hsup _ _ h1 h2)
          obtain ⟨p, hp, hat⟩ := ha₂ (z ⊓ a₂) inf_le_right h2
          exact ⟨p, hp.trans inf_le_left, hat⟩
        · obtain ⟨p, hp, hat⟩ := ha₁ (z ⊓ a₁) inf_le_right h1
          exact ⟨p, hp.trans inf_le_left, hat⟩
      · intro p hp ⟨hnp, hpat⟩
        have hpeq : p = (p ⊓ b₁) ⊔ (p ⊓ b₂) := by rw [← inf_sup_left, inf_eq_left.2 hp]
        by_cases h1 : InIdeal B m (p ⊓ b₁)
        · have h2 : ¬ InIdeal B m (p ⊓ b₂) := fun h2 => hnp (hpeq ▸ hsup _ _ h1 h2)
          refine hb₂ (p ⊓ b₂) inf_le_right ⟨h2, fun z hz => ?_⟩
          rcases hpat z (hz.trans inf_le_left) with h | h
          · exact Or.inl h
          · exact Or.inr (hle _ _ (sdiff_le_sdiff_right inf_le_left) h)
        · refine hb₁ (p ⊓ b₁) inf_le_right ⟨h1, fun z hz => ?_⟩
          rcases hpat z (hz.trans inf_le_left) with h | h
          · exact Or.inl h
          · exact Or.inr (hle _ _ (sdiff_le_sdiff_right inf_le_left) h)

theorem inIdeal_bot (m : ℕ) : InIdeal B m (⊥ : B) := (inIdeal_props B m).1

theorem inIdeal_mono_le {m : ℕ} {x y : B} (hyx : y ≤ x) (hx : InIdeal B m x) : InIdeal B m y :=
  (inIdeal_props B m).2.1 x y hyx hx

theorem inIdeal_sup {m : ℕ} {x y : B} (hx : InIdeal B m x) (hy : InIdeal B m y) :
    InIdeal B m (x ⊔ y) :=
  (inIdeal_props B m).2.2 x y hx hy

theorem inIdeal_sdiff {m : ℕ} {x y : B} (hx : InIdeal B m x) : InIdeal B m (x \ y) :=
  inIdeal_mono_le sdiff_le hx

theorem inIdeal_sup_iff {m : ℕ} {x y : B} :
    InIdeal B m (x ⊔ y) ↔ InIdeal B m x ∧ InIdeal B m y :=
  ⟨fun h => ⟨inIdeal_mono_le le_sup_left h, inIdeal_mono_le le_sup_right h⟩,
   fun ⟨hx, hy⟩ => inIdeal_sup hx hy⟩

theorem al_of_inIdeal {m : ℕ} {x : B} (hx : InIdeal B m x) : Al B m x :=
  fun _ hy hat => hat.1 (inIdeal_mono_le hy hx)

theorem atc_of_inIdeal {m : ℕ} {x : B} (hx : InIdeal B m x) : Atc B m x :=
  fun _ hy hny => absurd (inIdeal_mono_le hy hx) hny

theorem inIdeal_succ_of_inIdeal {m : ℕ} {x : B} (hx : InIdeal B m x) : InIdeal B (m + 1) x :=
  ⟨⊥, x, atc_of_inIdeal (inIdeal_bot m), al_of_inIdeal hx, by simp⟩

theorem inIdeal_mono {m k : ℕ} (hmk : m ≤ k) {x : B} (hx : InIdeal B m x) : InIdeal B k x := by
  induction hmk with
  | refl => exact hx
  | step _ ih => exact inIdeal_succ_of_inIdeal ih

theorem at_mono_le {m : ℕ} {x y : B} (hx : At B m x) (hyx : y ≤ x) (hy : ¬ InIdeal B m y) :
    At B m y := by
  refine ⟨hy, fun z hzy => ?_⟩
  rcases hx.2 z (hzy.trans hyx) with hz | hxz
  · exact Or.inl hz
  · exact Or.inr (inIdeal_mono_le (sdiff_le_sdiff_right hyx) hxz)

theorem at_of_sdiff_inIdeal {m : ℕ} {x y : B} (hx : At B m x) (hyx : y ≤ x)
    (hs : InIdeal B m (x \ y)) : At B m y := by
  refine at_mono_le hx hyx fun hy => hx.1 ?_
  have : x = y ⊔ (x \ y) := (sup_sdiff_cancel_right hyx).symm
  rw [this]; exact inIdeal_sup hy hs

theorem at_sup_inIdeal {m : ℕ} {x z : B} (hx : At B m x) (hz : InIdeal B m z) :
    At B m (x ⊔ z) := by
  refine ⟨fun h => hx.1 (inIdeal_mono_le le_sup_left h), fun y hy => ?_⟩
  rcases hx.2 (y ⊓ x) inf_le_right with h1 | h2
  · left
    have : y ≤ (y ⊓ x) ⊔ z := by
      calc y = y ⊓ (x ⊔ z) := (inf_eq_left.2 hy).symm
        _ = (y ⊓ x) ⊔ (y ⊓ z) := inf_sup_left y x z
        _ ≤ (y ⊓ x) ⊔ z := sup_le_sup_left inf_le_right _
    exact inIdeal_mono_le this (inIdeal_sup h1 hz)
  · right
    have : (x ⊔ z) \ y ≤ (x \ (y ⊓ x)) ⊔ z := by
      rw [sdiff_inf_self_right]
      exact sdiff_le_iff.2 (by
        calc x ⊔ z ≤ (y ⊔ (x \ y)) ⊔ z := sup_le_sup_right le_sup_sdiff z
          _ = y ⊔ ((x \ y) ⊔ z) := sup_assoc _ _ _)
    exact inIdeal_mono_le this (inIdeal_sup h2 hz)

theorem at_inIdeal_of_at_disjoint {m : ℕ} {p q : B} (hp : At B m p) (hq : At B m q)
    (h : ¬ InIdeal B m (p ⊓ q)) : InIdeal B m (p \ q) ∧ InIdeal B m (q \ p) := by
  constructor
  · rcases hp.2 (p ⊓ q) inf_le_left with h1 | h2
    · exact absurd h1 h
    · rwa [sdiff_inf_self_left] at h2
  · rcases hq.2 (p ⊓ q) inf_le_right with h1 | h2
    · exact absurd h1 h
    · rwa [inf_comm, sdiff_inf_self_left] at h2

theorem al_mono_le {m : ℕ} {x y : B} (hyx : y ≤ x) (hx : Al B m x) : Al B m y :=
  fun z hz => hx z (hz.trans hyx)

private theorem inf_sup_sdiff_self (x y : B) : (x ⊓ y) ⊔ (x \ y) = x := by
  rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

private theorem sdiff_sdiff_le_right (x z : B) : x \ (x \ z) ≤ z := by
  rw [sdiff_eq, sdiff_eq, compl_inf, compl_compl, inf_sup_left, inf_compl_self, bot_sup_eq]
  exact inf_le_right

theorem al_sup {m : ℕ} {x y : B} (hx : Al B m x) (hy : Al B m y) : Al B m (x ⊔ y) := by
  intro p hp hat
  have hpeq : p = (p ⊓ x) ⊔ (p ⊓ y) := by rw [← inf_sup_left, inf_eq_left.2 hp]
  by_cases h1 : InIdeal B m (p ⊓ x)
  · have h2 : ¬ InIdeal B m (p ⊓ y) := fun h2 => hat.1 (hpeq ▸ inIdeal_sup h1 h2)
    exact hy (p ⊓ y) inf_le_right (at_mono_le hat inf_le_left h2)
  · exact hx (p ⊓ x) inf_le_right (at_mono_le hat inf_le_left h1)

theorem atc_mono_le {m : ℕ} {x y : B} (hyx : y ≤ x) (hx : Atc B m x) : Atc B m y :=
  fun z hz => hx z (hz.trans hyx)

theorem atc_sup {m : ℕ} {x y : B} (hx : Atc B m x) (hy : Atc B m y) : Atc B m (x ⊔ y) := by
  intro z hz hnz
  have hzeq : z = (z ⊓ x) ⊔ (z ⊓ y) := by rw [← inf_sup_left, inf_eq_left.2 hz]
  by_cases h1 : InIdeal B m (z ⊓ x)
  · have h2 : ¬ InIdeal B m (z ⊓ y) := fun h2 => hnz (hzeq ▸ inIdeal_sup h1 h2)
    obtain ⟨p, hp, hat⟩ := hy (z ⊓ y) inf_le_right h2
    exact ⟨p, hp.trans inf_le_left, hat⟩
  · obtain ⟨p, hp, hat⟩ := hx (z ⊓ x) inf_le_right h1
    exact ⟨p, hp.trans inf_le_left, hat⟩

/-- `x` contains at least `k` pairwise disjoint `I_m`-atoms. -/
def HasAtoms (B : Type*) [BooleanAlgebra B] (m k : ℕ) (x : B) : Prop :=
  ∃ f : Fin k → B, (∀ i, f i ≤ x ∧ At B m (f i)) ∧ Pairwise fun i j => Disjoint (f i) (f j)

/-- `x` contains a nonzero (modulo `I_m`) `I_m`-atomless element. -/
def HasAl (B : Type*) [BooleanAlgebra B] (m : ℕ) (x : B) : Prop :=
  ∃ w ≤ x, ¬ InIdeal B m w ∧ Al B m w

theorem hasAtoms_zero (m : ℕ) (x : B) : HasAtoms B m 0 x :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem hasAtoms_mono_le {m k : ℕ} {x y : B} (hxy : x ≤ y) (hx : HasAtoms B m k x) :
    HasAtoms B m k y := by
  obtain ⟨f, hf, hpw⟩ := hx
  exact ⟨f, fun i => ⟨(hf i).1.trans hxy, (hf i).2⟩, hpw⟩

theorem hasAtoms_mono_k {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x : B} (hx : HasAtoms B m k₂ x) :
    HasAtoms B m k₁ x := by
  obtain ⟨f, hf, hpw⟩ := hx
  exact ⟨fun i => f (Fin.castLE hk i), fun i => hf _, fun i j hij =>
    hpw (fun h => hij (Fin.castLE_injective hk h))⟩

theorem hasAl_mono_le {m : ℕ} {x y : B} (hxy : x ≤ y) (hx : HasAl B m x) : HasAl B m y := by
  obtain ⟨w, hw, hnw, hal⟩ := hx
  exact ⟨w, hw.trans hxy, hnw, hal⟩

theorem hasAtoms_add_of_disjoint {m k₁ k₂ : ℕ} {a b : B} (hab : Disjoint a b)
    (ha : HasAtoms B m k₁ a) (hb : HasAtoms B m k₂ b) :
    HasAtoms B m (k₁ + k₂) (a ⊔ b) := by
  obtain ⟨f₁, hf₁, hpw₁⟩ := ha
  obtain ⟨f₂, hf₂, hpw₂⟩ := hb
  refine ⟨Fin.addCases f₁ f₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      exact ⟨(hf₁ i).1.trans le_sup_left, (hf₁ i).2⟩
    · simp only [Fin.addCases_right]
      exact ⟨(hf₂ j).1.trans le_sup_right, (hf₂ j).2⟩
  · intro i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · refine Fin.addCases (fun j₁ hij => ?_) (fun j₂ _ => ?_) j
      · simp only [Fin.addCases_left]
        exact hpw₁ fun h => hij (congrArg (Fin.castAdd k₂) h)
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact hab.mono (hf₁ i₁).1 (hf₂ j₂).1
    · refine Fin.addCases (fun j₁ _ => ?_) (fun j₂ hij => ?_) j
      · simp only [Fin.addCases_right, Fin.addCases_left]
        exact hab.symm.mono (hf₂ i₂).1 (hf₁ j₁).1
      · simp only [Fin.addCases_right]
        exact hpw₂ fun h => hij (congrArg (Fin.natAdd k₁) h)

/-- Every `I_m`-atomless element not in `I_m` can be split into two disjoint `I_m`-atomless
elements neither in `I_m`. -/
theorem split_al {m : ℕ} {w : B} (hnw : ¬ InIdeal B m w) (hal : Al B m w) :
    ∃ u ≤ w, ¬ InIdeal B m u ∧ ¬ InIdeal B m (w \ u) ∧ Al B m u ∧ Al B m (w \ u) := by
  have hna : ¬ At B m w := hal w le_rfl
  unfold At at hna
  push Not at hna
  obtain ⟨u, huw, hnu, hns⟩ := hna hnw
  exact ⟨u, huw, hnu, hns, al_mono_le huw hal, al_mono_le sdiff_le hal⟩

/-- If `x` has `k` pairwise disjoint `I_m`-atoms and `a ≤ x`, then they partition into atoms in `a`
and atoms in `x \ a`. -/
theorem hasAtoms_split {m k : ℕ} {x a : B} (_hax : a ≤ x) (hx : HasAtoms B m k x) :
    ∃ k₁ k₂, k₁ + k₂ = k ∧ HasAtoms B m k₁ a ∧ HasAtoms B m k₂ (x \ a) := by
  classical
  obtain ⟨f, hf, hpw⟩ := hx
  let S : Finset (Fin k) := Finset.univ.filter fun i => ¬ InIdeal B m (f i ⊓ a)
  let T : Finset (Fin k) := Finset.univ.filter fun i => InIdeal B m (f i ⊓ a)
  have hST : S.card + T.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => ¬ InIdeal B m (f i ⊓ a))
    simpa [S, T] using this
  refine ⟨S.card, T.card, hST, ?_, ?_⟩
  · let e := S.equivFin
    refine ⟨fun j => f (e.symm j).1 ⊓ a, fun j => ?_, fun i j hij => ?_⟩
    · have hj : (e.symm j).1 ∈ S := (e.symm j).2
      have hna : ¬ InIdeal B m (f (e.symm j).1 ⊓ a) := (Finset.mem_filter.1 hj).2
      exact ⟨inf_le_right, at_mono_le (hf _).2 inf_le_left hna⟩
    · have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
      exact (hpw hne).mono inf_le_left inf_le_left
  · let e := T.equivFin
    refine ⟨fun j => f (e.symm j).1 \ a, fun j => ?_, fun i j hij => ?_⟩
    · have hj : (e.symm j).1 ∈ T := (e.symm j).2
      have ha : InIdeal B m (f (e.symm j).1 ⊓ a) := (Finset.mem_filter.1 hj).2
      have hnb : ¬ InIdeal B m (f (e.symm j).1 \ a) := fun hb => (hf _).2.1 <| by
        have : f (e.symm j).1 = (f (e.symm j).1 ⊓ a) ⊔ (f (e.symm j).1 \ a) :=
          (inf_sup_sdiff_self _ _).symm
        rw [this]; exact inIdeal_sup ha hb
      exact ⟨sdiff_le_sdiff_right (hf _).1, at_mono_le (hf _).2 sdiff_le hnb⟩
    · have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
      exact (hpw hne).mono sdiff_le sdiff_le

/-- `HasAl` distributes over `a ⊔ (x \ a)`. -/
theorem hasAl_split {m : ℕ} {x a : B} (hax : a ≤ x) :
    HasAl B m x ↔ HasAl B m a ∨ HasAl B m (x \ a) := by
  constructor
  · rintro ⟨w, hwx, hnw, hal⟩
    have hweq : w = (w ⊓ a) ⊔ (w \ a) := (inf_sup_sdiff_self w a).symm
    by_cases h1 : InIdeal B m (w ⊓ a)
    · right
      have h2 : ¬ InIdeal B m (w \ a) := fun h2 => hnw (hweq ▸ inIdeal_sup h1 h2)
      exact ⟨w \ a, sdiff_le_sdiff_right hwx, h2, al_mono_le sdiff_le hal⟩
    · left
      exact ⟨w ⊓ a, inf_le_right, h1, al_mono_le inf_le_left hal⟩
  · rintro (h | h)
    · exact hasAl_mono_le hax h
    · exact hasAl_mono_le sdiff_le h

/-- Adding or removing an element of `I_m` preserves `HasAtoms B m k`. -/
theorem hasAtoms_sdiff_inIdeal {m k : ℕ} {x z : B} (hz : InIdeal B m z) :
    HasAtoms B m k (x \ z) ↔ HasAtoms B m k x := by
  constructor
  · exact hasAtoms_mono_le sdiff_le
  · rintro ⟨f, hf, hpw⟩
    refine ⟨fun i => f i \ z, fun i => ?_, fun i j hij => (hpw hij).mono sdiff_le sdiff_le⟩
    refine ⟨sdiff_le_sdiff_right (hf i).1, at_of_sdiff_inIdeal (hf i).2 sdiff_le ?_⟩
    exact inIdeal_mono_le (sdiff_sdiff_le_right _ _) hz

/-- Adding or removing an element of `I_m` preserves `HasAl B m`. -/
theorem hasAl_sdiff_inIdeal {m : ℕ} {x z : B} (hz : InIdeal B m z) :
    HasAl B m (x \ z) ↔ HasAl B m x := by
  constructor
  · exact hasAl_mono_le sdiff_le
  · rintro ⟨w, hwx, hnw, hal⟩
    refine ⟨w \ z, sdiff_le_sdiff_right hwx, fun h => hnw ?_, al_mono_le sdiff_le hal⟩
    have : w = (w ⊓ z) ⊔ (w \ z) := (inf_sup_sdiff_self w z).symm
    rw [this]; exact inIdeal_sup (inIdeal_mono_le inf_le_right hz) h

/-- If `x ∉ I_{m+1}`, then `x` has a nonzero `I_m`-atomless element. -/
theorem hasAl_of_not_inIdeal_succ {m : ℕ} {x : B} (hx : ¬ InIdeal B (m + 1) x) :
    HasAl B m x := by
  by_contra h
  unfold HasAl at h
  push Not at h
  refine hx ⟨x, ⊥, fun y hy hny => ?_, al_of_inIdeal (inIdeal_bot m), by simp⟩
  by_contra hno
  push Not at hno
  exact h y hy hny fun p hp hat =>
    let ⟨z, hz, h1, h2⟩ := hno p hp hat.1
    (hat.2 z hz).elim h1 h2

theorem hasAtoms_of_not_inIdeal_succ {m : ℕ} {x : B} (hx : ¬ InIdeal B (m + 1) x) (k : ℕ) :
    HasAtoms B m k x := by
  induction k with
  | zero => exact hasAtoms_zero m x
  | succ k ih =>
    obtain ⟨f, hf, hpw⟩ := ih
    let s : B := Finset.univ.sup f
    have hsx : s ≤ x := Finset.sup_le fun i _ => (hf i).1
    have hsatc : Atc B m s := by
      have : ∀ t : Finset (Fin k), Atc B m (t.sup f) := fun t => by
        induction t using Finset.cons_induction with
        | empty => simpa using atc_of_inIdeal (inIdeal_bot m)
        | cons a t ha ih =>
          rw [Finset.sup_cons]
          refine atc_sup (fun y hy hny => ⟨y, le_rfl, at_mono_le (hf a).2 hy hny⟩) ih
      exact this Finset.univ
    have hnal : ¬ Al B m (x \ s) := fun hal =>
      hx ⟨s, x \ s, hsatc, hal, (sup_sdiff_cancel_right hsx).symm⟩
    unfold Al at hnal
    push Not at hnal
    obtain ⟨p, hp, hpat⟩ := hnal
    refine ⟨Fin.snoc f p, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact ⟨hp.trans sdiff_le, hpat⟩
      · simp only [Fin.snoc_castSucc]; exact hf j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun hij => absurd rfl hij) (fun j' _ => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact disjoint_sdiff_self_left.mono hp (Finset.le_sup (Finset.mem_univ j'))
      · refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact disjoint_sdiff_self_left.symm.mono (Finset.le_sup (Finset.mem_univ i')) hp
        · simp only [Fin.snoc_castSucc]
          exact hpw fun h => hij (congrArg Fin.castSucc h)

/-- If `x ∈ I_{m+1}` and `x` has no `I_m`-atomless element (`¬ HasAl B m x`), then `x` is
`I_m`-atomic. -/
theorem atc_of_not_hasAl {m : ℕ} {x : B} (h : ¬ HasAl B m x) : Atc B m x := by
  intro y hy hny
  by_contra hno
  push Not at hno
  exact h ⟨y, hy, hny, hno⟩

/-- If `x ∈ I_{m+1}` and `¬ HasAtoms B m 1 x`, then `x` is `I_m`-atomless. -/
theorem al_of_not_hasAtoms_one {m : ℕ} {x : B} (h : ¬ HasAtoms B m 1 x) : Al B m x := by
  intro y hy hat
  exact h ⟨fun _ => y, fun _ => ⟨hy, hat⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- If `x ∈ I_{m+1}` has `HasAl B m x` and `HasAtoms B m k x`, we can pick a nonzero
`I_m`-atomless `w ≤ x` disjoint from `k` chosen `I_m`-atoms, wait: every `I_m`-atomless `w` is
automatically `I_m`-disjoint from every `I_m`-atom `p`, so `w \ s` is strictly disjoint from
`s = ⊔ f i` and still `¬ InIdeal B m (w \ s)` and `Al B m (w \ s)`! -/
theorem exists_disjoint_al {m k : ℕ} {x : B} (f : Fin k → B)
    (hf : ∀ i, f i ≤ x ∧ At B m (f i)) (hal : HasAl B m x) :
    ∃ w ≤ x, Disjoint w (Finset.univ.sup f) ∧ ¬ InIdeal B m w ∧ Al B m w := by
  obtain ⟨w, hwx, hnw, hwal⟩ := hal
  let s : B := Finset.univ.sup f
  have hinf : InIdeal B m (w ⊓ s) := by
    have : ∀ t : Finset (Fin k), InIdeal B m (w ⊓ t.sup f) := fun t => by
      induction t using Finset.cons_induction with
      | empty => simpa using inIdeal_bot m
      | cons a t ha ih =>
        rw [Finset.sup_cons, inf_sup_left]
        refine inIdeal_sup ?_ ih
        by_contra h
        exact hwal (w ⊓ f a) inf_le_left (at_mono_le (hf a).2 inf_le_right h)
    exact this Finset.univ
  refine ⟨w \ s, sdiff_le.trans hwx, disjoint_sdiff_self_left, fun h => hnw ?_,
    al_mono_le sdiff_le hwal⟩
  have : w = (w ⊓ s) ⊔ (w \ s) := (inf_sup_sdiff_self w s).symm
  rw [this]; exact inIdeal_sup hinf h

/-- If `x ∈ I_{m+1}` and `x` does NOT have `k + 1` disjoint `I_m`-atoms, and `f : Fin k → B` are
`k` pairwise disjoint `I_m`-atoms below `x`, then `x \ ⊔ f i` is `I_m`-atomless! -/
theorem al_sdiff_of_max_atoms {m k : ℕ} {x : B} (f : Fin k → B)
    (hf : ∀ i, f i ≤ x ∧ At B m (f i)) (hpw : Pairwise fun i j => Disjoint (f i) (f j))
    (hmax : ¬ HasAtoms B m (k + 1) x) :
    Al B m (x \ Finset.univ.sup f) := by
  intro p hp hpat
  refine hmax ⟨Fin.snoc f p, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact ⟨hp.trans sdiff_le, hpat⟩
    · simp only [Fin.snoc_castSucc]; exact hf j
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun hij => absurd rfl hij) (fun j' _ => ?_) j
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact disjoint_sdiff_self_left.mono hp (Finset.le_sup (Finset.mem_univ j'))
    · refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact disjoint_sdiff_self_left.symm.mono (Finset.le_sup (Finset.mem_univ i')) hp
      · simp only [Fin.snoc_castSucc]
        exact hpw fun h => hij (congrArg Fin.castSucc h)

/-- If `x` has `k` pairwise disjoint `I_m`-atoms and `¬ HasAtoms B m (k + 1) x`, and `a ≤ x` has
`k₁` atoms and `x \ a` has `k₂` atoms, then `k₁ + k₂ ≤ k`. In fact `k₁ + k₂ = k` when `k₁, k₂` are
maximal. -/
theorem hasAtoms_le_of_not_hasAtoms {m k₁ k₂ k : ℕ} {x a : B} (hax : a ≤ x)
    (h1 : HasAtoms B m k₁ a) (h2 : HasAtoms B m k₂ (x \ a)) (hx : ¬ HasAtoms B m k x) :
    k₁ + k₂ < k := by
  by_contra h
  push Not at h
  have hadd := hasAtoms_add_of_disjoint disjoint_sdiff_self_right h1 h2
  rw [sup_sdiff_cancel_right hax] at hadd
  exact hx (hasAtoms_mono_k h hadd)

/-- If `x ∈ I_{m+1}` and `x ∉ I_m`, then either `HasAtoms B m 1 x` or `HasAl B m x`. -/
theorem hasAtoms_or_hasAl_of_not_inIdeal {m : ℕ} {x : B} (hx : ¬ InIdeal B m x) :
    HasAtoms B m 1 x ∨ HasAl B m x := by
  by_cases h : HasAtoms B m 1 x
  · exact Or.inl h
  · exact Or.inr ⟨x, le_rfl, hx, al_of_not_hasAtoms_one h⟩

/-- Any element `x` with `HasAtoms B m k x` and `¬ HasAtoms B m (k + 1) x` can be split into
`k` atoms `s` and an `I_m`-atomless remainder `x \ s`; thus if `k = 0` and `¬ HasAl B m x`, then
`x ∈ I_m`. -/
theorem inIdeal_of_not_hasAtoms_not_hasAl {m : ℕ} {x : B}
    (h1 : ¬ HasAtoms B m 1 x) (h2 : ¬ HasAl B m x) : InIdeal B m x := by
  by_contra hx
  rcases hasAtoms_or_hasAl_of_not_inIdeal hx with h | h
  · exact h1 h
  · exact h2 h

/-- Every `x ∈ I_{m+1}` splits as a disjoint join `a ⊔ b` with `Atc B m a` and `Al B m b`. -/
theorem exists_disjoint_atc_al {m : ℕ} {x : B} (hx : InIdeal B (m + 1) x) :
    ∃ a b : B, Disjoint a b ∧ Atc B m a ∧ Al B m b ∧ x = a ⊔ b := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  refine ⟨a, b \ a, disjoint_sdiff_self_right, ha, al_mono_le sdiff_le hb, ?_⟩
  rw [sup_sdiff_self_right]

/-- An element of `I_{m+1} \ I_m` with no `I_m`-atomless part and fewer than 2 atoms is an
`I_m`-atom. -/
theorem at_of_not_hasAtoms_two_not_hasAl {m : ℕ} {x : B} (hx : ¬ InIdeal B m x)
    (h2 : ¬ HasAtoms B m 2 x) (hal : ¬ HasAl B m x) : At B m x := by
  refine ⟨hx, fun y hy => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hny, hns⟩ := hboth
  have h1a : HasAtoms B m 1 y := by
    rcases hasAtoms_or_hasAl_of_not_inIdeal hny with h | h
    · exact h
    · exact absurd (hasAl_mono_le hy h) hal
  have h1b : HasAtoms B m 1 (x \ y) := by
    rcases hasAtoms_or_hasAl_of_not_inIdeal hns with h | h
    · exact h
    · exact absurd (hasAl_mono_le sdiff_le h) hal
  have hadd := hasAtoms_add_of_disjoint disjoint_sdiff_self_right h1a h1b
  rw [sup_sdiff_cancel_right hy] at hadd
  exact h2 hadd

/-- For `a` atomic and `b` atomless (both mod `I_m`), `HasAtoms` of `a ⊔ b` is just `HasAtoms` of
`a`, and `HasAl` of `a ⊔ b` is `¬ InIdeal B m b`. -/
theorem hasAtoms_sup_al {m k : ℕ} {a b : B} (hb : Al B m b) :
    HasAtoms B m k (a ⊔ b) ↔ HasAtoms B m k a := by
  constructor
  · intro h
    obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ := hasAtoms_split (a := a) le_sup_left h
    have hk₂0 : k₂ = 0 := by
      by_contra hne
      obtain ⟨g, hg, -⟩ := hasAtoms_mono_k (k₁ := 1) (by omega) hk₂
      have hle : (a ⊔ b) \ a ≤ b := by rw [sup_sdiff_left_self]; exact sdiff_le
      exact hb (g 0) ((hg 0).1.trans hle) (hg 0).2
    rw [hk₂0, add_zero] at hsum
    rwa [← hsum]
  · exact hasAtoms_mono_le le_sup_left

theorem hasAl_sup_atc_al {m : ℕ} {a b : B} (ha : Atc B m a) (hb : Al B m b) :
    HasAl B m (a ⊔ b) ↔ ¬ InIdeal B m b := by
  constructor
  · rintro ⟨w, hw, hnw, hwal⟩ hb'
    have hwa : ¬ InIdeal B m (w ⊓ a) := fun h1 => hnw <| by
      have : w = (w ⊓ a) ⊔ (w ⊓ b) := by rw [← inf_sup_left, inf_eq_left.2 hw]
      rw [this]; exact inIdeal_sup h1 (inIdeal_mono_le inf_le_right hb')
    obtain ⟨p, hp, hpat⟩ := ha (w ⊓ a) inf_le_right hwa
    exact hwal p (hp.trans inf_le_left) hpat
  · intro hnb
    exact ⟨b, le_sup_right, hnb, hb⟩

/-- Exact cardinality of the sup of `k` disjoint `I_m`-atoms: it has `k` atoms and not `k + 1`. -/
private theorem not_hasAtoms_succ_sup {m k : ℕ} (f : Fin k → B)
    (hf : ∀ i, At B m (f i)) :
    ¬ HasAtoms B m (k + 1) (Finset.univ.sup f) := by
  rintro ⟨g, hg, hgpw⟩
  have hhit : ∀ j : Fin (k + 1), ∃ i : Fin k, ¬ InIdeal B m (g j ⊓ f i) := by
    intro j
    by_contra hall
    push Not at hall
    have : ∀ t : Finset (Fin k), InIdeal B m (g j ⊓ t.sup f) := fun t => by
      induction t using Finset.cons_induction with
      | empty => simpa using inIdeal_bot m
      | cons a t ha ih =>
        rw [Finset.sup_cons, inf_sup_left]
        exact inIdeal_sup (hall a) ih
    have hgj : g j ⊓ Finset.univ.sup f = g j := inf_eq_left.2 (hg j).1
    exact (hg j).2.1 (hgj ▸ this Finset.univ)
  choose φ hφ using hhit
  have hinj : Function.Injective φ := by
    intro j₁ j₂ heq
    by_contra hne
    have hdisj : Disjoint (g j₁) (g j₂) := hgpw hne
    have h1 := (at_inIdeal_of_at_disjoint (hg j₁).2 (hf (φ j₁)) (hφ j₁)).2
    have h2 := (at_inIdeal_of_at_disjoint (hg j₂).2 (hf (φ j₂)) (hφ j₂)).2
    rw [← heq] at h2
    have hsub : f (φ j₁) ≤ (f (φ j₁) \ g j₁) ⊔ (f (φ j₁) \ g j₂) := by
      rw [← sdiff_inf, hdisj.eq_bot, sdiff_bot]
    exact (hf (φ j₁)).1 (inIdeal_mono_le hsub (inIdeal_sup h1 h2))
  have hcard := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin] at hcard
  omega

end Ideals

/-! ### Abstract depth-`d` invariants -/

/-- The depth-`d` invariant of an element of a Boolean algebra:
* `zero`: `x = ⊥`
* `high`: `x ∉ I_d`
* `mid m n p h`: `x ∈ I_{m+1} \ I_m` (with `m < d`), `n = min (numAtoms_m x) (2 ^ (d - m))`,
  and `p = HasAl_m x`. -/
inductive Inv (d : ℕ) where
  | zero
  | high
  | mid (m : Fin d) (n : Fin (2 ^ (d - m.val) + 1)) (p : Bool) (h : n.val ≠ 0 ∨ p = true)
  deriving DecidableEq

/-- All elements of `Inv d` as a computable list. -/
def allInvs (d : ℕ) : List (Inv d) :=
  .zero :: .high ::
    (List.finRange d).flatMap fun m =>
      (List.finRange (2 ^ (d - m.val) + 1)).flatMap fun n =>
        [false, true].filterMap fun p =>
          if h : n.val ≠ 0 ∨ p = true then some (.mid m n p h) else none

theorem mem_allInvs {d : ℕ} (z : Inv d) : z ∈ allInvs d := by
  cases z with
  | zero => simp [allInvs]
  | high => simp [allInvs]
  | mid m n p h =>
    simp only [allInvs, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_filterMap]
    right; right
    refine ⟨m, n, p, ?_, ?_⟩
    · cases p <;> simp
    · simp only [dite_eq_left, h]

/-- Whether `u : Inv d` has rank strictly below `m` (i.e., corresponds to an element of `I_m`). -/
def isBelow {d : ℕ} (m : ℕ) : Inv d → Bool
  | .zero => true
  | .high => false
  | .mid r _ _ _ => decide (r.val < m)

/-- The computable splitting relation on abstract invariants: `splits d z u v = true` iff an
element with invariant `z : Inv (d + 1)` can be split as `a ⊔ (x \ a)` with invariants `u, v`. -/
def splits (d : ℕ) : Inv (d + 1) → Inv d → Inv d → Bool
  | .zero, u, v => decide (u = .zero ∧ v = .zero)
  | .high, u, v => decide (u = .high ∨ v = .high)
  | .mid m n p _, u, v =>
    if hm : m.val < d then
      let m' : Fin d := ⟨m.val, hm⟩
      let C : ℕ := 2 ^ (d - m.val)
      match u, v with
      | .mid r₁ n₁ p₁ _, .mid r₂ n₂ p₂ _ =>
        if r₁ = m' ∧ r₂ = m' then
          decide ((p₁ || p₂) = p ∧ n₁.val + n₂.val ≤ n.val ∧
            (n₁.val = C ∨ n₂.val = C ∨ n₁.val + n₂.val = n.val))
        else if r₁.val < m.val ∧ r₂ = m' then
          decide (n₂.val = min n.val C ∧ p₂ = p)
        else if r₁ = m' ∧ r₂.val < m.val then
          decide (n₁.val = min n.val C ∧ p₁ = p)
        else false
      | u, .mid r₂ n₂ p₂ _ =>
        isBelow m.val u && decide (r₂ = m' ∧ n₂.val = min n.val C ∧ p₂ = p)
      | .mid r₁ n₁ p₁ _, v =>
        isBelow m.val v && decide (r₁ = m' ∧ n₁.val = min n.val C ∧ p₁ = p)
      | _, _ => false
    else
      -- `m.val = d`
      if n.val = 1 ∧ p = false then
        decide ((u = .high ∧ v ≠ .high) ∨ (u ≠ .high ∧ v = .high))
      else
        decide (u = .high ∨ v = .high)

/-- All pairs `(u, v)` such that `splits d z u v = true`. -/
def validSplits (d : ℕ) (z : Inv (d + 1)) : List (Inv d × Inv d) :=
  (allInvs d).flatMap fun u =>
    (allInvs d).filterMap fun v =>
      if splits d z u v then some (u, v) else none

theorem mem_validSplits {d : ℕ} {z : Inv (d + 1)} {u v : Inv d} :
    (u, v) ∈ validSplits d z ↔ splits d z u v = true := by
  simp only [validSplits, List.mem_flatMap, List.mem_filterMap, mem_allInvs, true_and]
  constructor
  · rintro ⟨u', v', h⟩
    split_ifs at h with hs
    · cases h; exact hs
  · intro h
    exact ⟨u, v, by simp [h]⟩

/-! ### Computing the invariant of an element in an arbitrary Boolean algebra -/

section RealizeInv

variable (B : Type*) [BooleanAlgebra B]

/-- The capped number of disjoint `I_m`-atoms below `x`, capped at `C`. -/
noncomputable def cappedAtoms (m C : ℕ) (x : B) : Fin (C + 1) := by
  classical
  exact
    if h : ∃ k ≤ C, HasAtoms B m k x ∧ ¬ HasAtoms B m (k + 1) x then
      ⟨Nat.find h, Nat.lt_succ_of_le (Nat.find_spec h).1⟩
    else
      ⟨C, Nat.lt_succ_self C⟩

private theorem exists_max_hasAtoms {m : ℕ} {x : B} :
    ∀ C : ℕ, ¬ HasAtoms B m C x → ∃ j ≤ C, HasAtoms B m j x ∧ ¬ HasAtoms B m (j + 1) x
  | 0, hno => absurd (hasAtoms_zero m x) hno
  | C + 1, hno => by
    by_cases hC : HasAtoms B m C x
    · exact ⟨C, Nat.le_succ C, hC, hno⟩
    · obtain ⟨j, hj, h1, h2⟩ := exists_max_hasAtoms C hC
      exact ⟨j, hj.trans (Nat.le_succ C), h1, h2⟩

theorem cappedAtoms_eq_iff {m C : ℕ} {x : B} (k : ℕ) (hk : k ≤ C) :
    (cappedAtoms B m C x).val = k ↔
      HasAtoms B m k x ∧ (k < C → ¬ HasAtoms B m (k + 1) x) := by
  classical
  unfold cappedAtoms
  split_ifs with h
  · obtain ⟨hjle, hjyes, hjno⟩ := Nat.find_spec h
    constructor
    · intro heq
      dsimp only at heq
      rw [← heq]
      exact ⟨hjyes, fun _ => hjno⟩
    · rintro ⟨hyes, hno⟩
      dsimp only
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hjno (hasAtoms_mono_k (by omega) hyes)
      · exact hno (by omega) (hasAtoms_mono_k (by omega) hjyes)
  · constructor
    · intro heq
      dsimp only at heq
      rw [← heq]
      refine ⟨?_, fun hlt => absurd hlt (lt_irrefl C)⟩
      by_contra hno
      exact h (exists_max_hasAtoms B C hno)
    · rintro ⟨hyes, hno⟩
      dsimp only
      by_contra hne
      have hlt : k < C := lt_of_le_of_ne hk (Ne.symm hne)
      exact h ⟨k, hk, hyes, hno hlt⟩

theorem cappedAtoms_le_iff {m C : ℕ} {x : B} {k : ℕ} (hk : k ≤ C) :
    k ≤ (cappedAtoms B m C x).val ↔ HasAtoms B m k x := by
  have hval := (cappedAtoms_eq_iff B (cappedAtoms B m C x).val
    (Nat.le_of_lt_succ (cappedAtoms B m C x).isLt)).1 rfl
  constructor
  · intro hle
    exact hasAtoms_mono_k hle hval.1
  · intro hyes
    by_contra hgt
    push Not at hgt
    exact hval.2 (by omega) (hasAtoms_mono_k (by omega) hyes)

/-- The depth-`d` invariant of `x ∈ B`. -/
noncomputable def inv (d : ℕ) (x : B) : Inv d := by
  classical
  exact
    if x = ⊥ then .zero
    else if h : ∃ m : Fin d, InIdeal B (m.val + 1) x ∧ ¬ InIdeal B m.val x then
      let m := h.choose
      let n := cappedAtoms B m.val (2 ^ (d - m.val)) x
      let p := decide (HasAl B m.val x)
      .mid m n p (by
        by_contra hbad
        push Not at hbad
        obtain ⟨hn0, hp0⟩ := hbad
        have hpfalse : ¬ HasAl B m.val x := by simpa [p] using hp0
        have hn1 : ¬ HasAtoms B m.val 1 x := by
          intro h1
          have hle := (cappedAtoms_le_iff B (m := m.val) (C := 2 ^ (d - m.val)) (x := x)
            (k := 1) (Nat.one_le_two_pow)).2 h1
          omega
        exact h.choose_spec.2 (inIdeal_of_not_hasAtoms_not_hasAl hn1 hpfalse))
    else .high

theorem inv_eq_zero_iff {d : ℕ} {x : B} : inv B d x = .zero ↔ x = ⊥ := by
  classical
  unfold inv
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

theorem inv_eq_high_iff {d : ℕ} {x : B} : inv B d x = .high ↔ ¬ InIdeal B d x := by
  classical
  unfold inv
  split_ifs with h1 h2
  · simp [h1, inIdeal_bot]
  · simp only [false_iff, not_not]
    obtain ⟨m, hm, _⟩ := h2
    exact inIdeal_mono m.isLt hm
  · simp only [true_iff]
    intro hd
    apply h2
    have h0 : ¬ InIdeal B 0 x := h1
    clear h1 h2
    induction d with
    | zero => exact absurd hd h0
    | succ d ih =>
      by_cases h' : InIdeal B d x
      · obtain ⟨m, hm1, hm2⟩ := ih h'
        exact ⟨m.castSucc, hm1, hm2⟩
      · exact ⟨Fin.last d, hd, h'⟩

theorem inv_eq_mid_iff {d : ℕ} {x : B} {m : Fin d} {n : Fin (2 ^ (d - m.val) + 1)} {p : Bool}
    {h : n.val ≠ 0 ∨ p = true} :
    inv B d x = .mid m n p h ↔
      InIdeal B (m.val + 1) x ∧ ¬ InIdeal B m.val x ∧
      cappedAtoms B m.val (2 ^ (d - m.val)) x = n ∧
      (HasAl B m.val x ↔ p = true) := by
  classical
  unfold inv
  split_ifs with h1 h2
  · simp only [false_iff]
    rintro ⟨_, hnm, _, _⟩
    exact hnm (h1 ▸ inIdeal_bot m.val)
  · have hm_uniq : ∀ m' : Fin d, InIdeal B (m'.val + 1) x ∧ ¬ InIdeal B m'.val x →
        m' = h2.choose := by
      intro m' ⟨hm'1, hm'2⟩
      obtain ⟨hc1, hc2⟩ := h2.choose_spec
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hc2 (inIdeal_mono hlt hm'1)
      · exact hm'2 (inIdeal_mono hgt hc1)
    constructor
    · intro heq
      cases heq
      exact ⟨h2.choose_spec.1, h2.choose_spec.2, rfl, decide_eq_true_iff.symm⟩
    · rintro ⟨hm1, hm2, hn, hp⟩
      have hmeq : m = h2.choose := hm_uniq m ⟨hm1, hm2⟩
      subst hmeq
      simp only [Inv.mid.injEq, true_and]
      exact ⟨heq_of_eq hn, Bool.eq_iff_iff.2 (decide_eq_true_iff.trans hp)⟩
  · simp only [false_iff]
    rintro ⟨hm1, hm2, _, _⟩
    exact h2 ⟨m, hm1, hm2⟩

theorem isBelow_inv_iff {d : ℕ} {m : ℕ} (hm : m ≤ d) {x : B} :
    isBelow m (inv B d x) = true ↔ InIdeal B m x := by
  classical
  cases h : inv B d x with
  | zero =>
    have hx := (inv_eq_zero_iff B).1 h
    simp [isBelow, hx, inIdeal_bot]
  | high =>
    have hx := (inv_eq_high_iff B).1 h
    simp only [isBelow, Bool.false_eq_true, false_iff]
    exact fun hmx => hx (inIdeal_mono hm hmx)
  | mid r n p hp =>
    obtain ⟨hr1, hr2, -, -⟩ := (inv_eq_mid_iff B).1 h
    simp only [isBelow, decide_eq_true_eq]
    constructor
    · intro hlt; exact inIdeal_mono hlt hr1
    · intro hmx
      by_contra hge
      push Not at hge
      exact hr2 (inIdeal_mono hge hmx)

/-- Any invariant `u : Inv d` with `isBelow m u = true` can be realized below any `y ∉ I_m`! -/
theorem exists_of_isBelow {d m : ℕ} {y : B} (hy : ¬ InIdeal B m y)
    {u : Inv d} (hu : isBelow m u = true) :
    ∃ a ≤ y, inv B d a = u := by
  classical
  cases u with
  | zero =>
    exact ⟨⊥, bot_le, (inv_eq_zero_iff B).2 rfl⟩
  | high =>
    simp [isBelow] at hu
  | mid r n p hp =>
    simp only [isBelow, decide_eq_true_eq] at hu
    have hyr : ¬ InIdeal B (r.val + 1) y := fun h => hy (inIdeal_mono hu h)
    obtain ⟨f, hf, hpw⟩ := hasAtoms_of_not_inIdeal_succ hyr n.val
    let s : B := Finset.univ.sup f
    have hsle : s ≤ y := Finset.sup_le fun i _ => (hf i).1
    have hsatc : Atc B r.val s := by
      have : ∀ t : Finset (Fin n.val), Atc B r.val (t.sup f) := fun t => by
        induction t using Finset.cons_induction with
        | empty => simpa using atc_of_inIdeal (inIdeal_bot r.val)
        | cons a t ha ih =>
          rw [Finset.sup_cons]
          exact atc_sup (fun z hz hnz => ⟨z, le_rfl, at_mono_le (hf a).2 hz hnz⟩) ih
      exact this Finset.univ
    have hs_no_more : ¬ HasAtoms B r.val (n.val + 1) s := by
      rintro ⟨g, hg, hgpw⟩
      -- Each `g j` must hit some `f i` outside `I_r`, and distinct `g j` hit distinct `f i`!
      have hhit : ∀ j : Fin (n.val + 1), ∃ i : Fin n.val, ¬ InIdeal B r.val (g j ⊓ f i) := by
        intro j
        by_contra hall
        push Not at hall
        have : ∀ t : Finset (Fin n.val), InIdeal B r.val (g j ⊓ t.sup f) := fun t => by
          induction t using Finset.cons_induction with
          | empty => simpa using inIdeal_bot r.val
          | cons a t ha ih =>
            rw [Finset.sup_cons, inf_sup_left]
            exact inIdeal_sup (hall a) ih
        have hgj : g j ⊓ s = g j := inf_eq_left.2 (hg j).1
        exact (hg j).2.1 (hgj ▸ this Finset.univ)
      choose φ hφ using hhit
      have hinj : Function.Injective φ := by
        intro j₁ j₂ heq
        by_contra hne
        have hdisj : Disjoint (g j₁) (g j₂) := hgpw hne
        have h1 := (at_inIdeal_of_at_disjoint (hg j₁).2 (hf (φ j₁)).2 (hφ j₁)).2
        have h2 := (at_inIdeal_of_at_disjoint (hg j₂).2 (hf (φ j₂)).2 (hφ j₂)).2
        rw [← heq] at h2
        have hsub : f (φ j₁) ≤ (f (φ j₁) \ g j₁) ⊔ (f (φ j₁) \ g j₂) := by
          rw [← sdiff_inf, hdisj.eq_bot, sdiff_bot]
        exact (hf (φ j₁)).2.1 (inIdeal_mono_le hsub (inIdeal_sup h1 h2))
      have hcard := Fintype.card_le_of_injective φ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    cases p with
    | false =>
      have hn_pos : 0 < n.val := by
        rcases hp with h | h
        · omega
        · simp at h
      refine ⟨s, hsle, (inv_eq_mid_iff B).2 ⟨⟨s, ⊥, hsatc, al_of_inIdeal (inIdeal_bot _), by simp⟩,
        ?_, ?_, ?_⟩⟩
      · intro hs
        have h0 : Fin n.val := ⟨0, hn_pos⟩
        exact (hf h0).2.1 (inIdeal_mono_le (Finset.le_sup (Finset.mem_univ h0)) hs)
      · apply Fin.ext
        exact (cappedAtoms_eq_iff B n.val (Nat.le_of_lt_succ n.isLt)).2
          ⟨⟨f, fun i => ⟨Finset.le_sup (Finset.mem_univ i), (hf i).2⟩, hpw⟩, fun _ => hs_no_more⟩
      · simp only [Bool.false_eq_true, iff_false]
        rintro ⟨w, hws, hnw, hwal⟩
        obtain ⟨q, hqw, hqat⟩ := hsatc w hws hnw
        exact hwal q hqw hqat
    | true =>
      obtain ⟨w, hwle, _, hnw, hwal⟩ :=
        exists_disjoint_al f hf (hasAl_of_not_inIdeal_succ hyr)
      refine ⟨s ⊔ w, sup_le hsle hwle, (inv_eq_mid_iff B).2
        ⟨⟨s, w, hsatc, hwal, rfl⟩, ?_, ?_, ?_⟩⟩
      · intro hsw; exact hnw (inIdeal_mono_le le_sup_right hsw)
      · apply Fin.ext
        refine (cappedAtoms_eq_iff B n.val (Nat.le_of_lt_succ n.isLt)).2
          ⟨⟨f, fun i => ⟨(Finset.le_sup (Finset.mem_univ i)).trans le_sup_left, (hf i).2⟩, hpw⟩,
           fun _ hmore => ?_⟩
        obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ := hasAtoms_split (a := s) le_sup_left hmore
        have hk₂0 : k₂ = 0 := by
          by_contra hk2
          have h1 : HasAtoms B r.val 1 ((s ⊔ w) \ s) := hasAtoms_mono_k (by omega) hk₂
          obtain ⟨g, hg, -⟩ := h1
          have hle : (s ⊔ w) \ s ≤ w := by rw [sup_sdiff_left_self]; exact sdiff_le
          exact hwal (g 0) ((hg 0).1.trans hle) (hg 0).2
        rw [hk₂0, add_zero] at hsum
        rw [hsum] at hk₁
        exact hs_no_more hk₁
      · simp only [iff_true]
        exact ⟨w, le_sup_right, hnw, hwal⟩

/-- The main splitting theorem: `splits d (inv B (d + 1) x) u v = true` iff `x` can be split into
`a ≤ x` and `x \ a` with invariants `u` and `v`. -/
theorem splits_iff {d : ℕ} {x : B} {u v : Inv d} :
    splits d (inv B (d + 1) x) u v = true ↔ ∃ a ≤ x, inv B d a = u ∧ inv B d (x \ a) = v := by
  classical
  cases hxinv : inv B (d + 1) x with
  | zero =>
    have hx : x = ⊥ := (inv_eq_zero_iff B).1 hxinv
    subst hx
    simp only [splits, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⊥, le_rfl, (inv_eq_zero_iff B).2 rfl, by simp [(inv_eq_zero_iff B).2 rfl]⟩
    · rintro ⟨a, ha, hu, hv⟩
      have ha' : a = ⊥ := le_bot_iff.1 ha
      subst ha'
      simp only [sdiff_self] at hv
      exact ⟨hu.symm.trans ((inv_eq_zero_iff B).2 rfl), hv.symm.trans ((inv_eq_zero_iff B).2 rfl)⟩
  | high =>
    have hx : ¬ InIdeal B (d + 1) x := (inv_eq_high_iff B).1 hxinv
    simp only [splits, decide_eq_true_eq]
    constructor
    · intro hor
      by_cases hu : u = .high
      · subst hu
        by_cases hv : v = .high
        · subst hv
          obtain ⟨f, hf, hpw⟩ := hasAtoms_of_not_inIdeal_succ hx 2
          refine ⟨f 0, (hf 0).1, (inv_eq_high_iff B).2 (hf 0).2.1, (inv_eq_high_iff B).2 ?_⟩
          intro h
          have h1le : f 1 ≤ x \ f 0 := le_sdiff.2 ⟨(hf 1).1, (hpw (by decide : (1 : Fin 2) ≠ 0))⟩
          exact (hf 1).2.1 (inIdeal_mono_le h1le h)
        · have hbv : isBelow d v = true := by
            cases v with
            | zero => rfl
            | high => exact absurd rfl hv
            | mid r _ _ _ => simp [isBelow, r.isLt]
          have hxd : ¬ InIdeal B d x := fun h => hx (inIdeal_succ_of_inIdeal h)
          obtain ⟨b, hbx, hbv'⟩ := exists_of_isBelow B hxd hbv
          have hbd : InIdeal B d b := (isBelow_inv_iff B le_rfl).1 (hbv'.symm ▸ hbv)
          refine ⟨x \ b, sdiff_le, (inv_eq_high_iff B).2 fun h => hxd ?_, ?_⟩
          · rw [← sup_sdiff_cancel_right hbx]; exact inIdeal_sup hbd h
          · rwa [sdiff_sdiff_eq_self hbx]
      · have hv : v = .high := hor.resolve_left hu
        subst hv
        have hbu : isBelow d u = true := by
          cases u with
          | zero => rfl
          | high => exact absurd rfl hu
          | mid r _ _ _ => simp [isBelow, r.isLt]
        have hxd : ¬ InIdeal B d x := fun h => hx (inIdeal_succ_of_inIdeal h)
        obtain ⟨a, hax, hau'⟩ := exists_of_isBelow B hxd hbu
        have had : InIdeal B d a := (isBelow_inv_iff B le_rfl).1 (hau'.symm ▸ hbu)
        refine ⟨a, hax, hau', (inv_eq_high_iff B).2 fun h => hxd ?_⟩
        rw [← sup_sdiff_cancel_right hax]; exact inIdeal_sup had h
    · rintro ⟨a, hax, rfl, rfl⟩
      by_contra h
      push Not at h
      have h1 : InIdeal B d a := by simpa [inv_eq_high_iff] using h.1
      have h2 : InIdeal B d (x \ a) := by simpa [inv_eq_high_iff] using h.2
      exact hx (inIdeal_succ_of_inIdeal ((sup_sdiff_cancel_right hax) ▸ inIdeal_sup h1 h2))
  | mid m n p hp =>
    obtain ⟨hx1, hx2, hxn, hxp⟩ := (inv_eq_mid_iff B).1 hxinv
    by_cases hm : m.val < d
    · -- Case `m.val < d`
      let m' : Fin d := ⟨m.val, hm⟩
      let C : ℕ := 2 ^ (d - m.val)
      have h2C : 2 ^ (d + 1 - m.val) = 2 * C := by
        have : d + 1 - m.val = (d - m.val) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hn_le_2C : n.val ≤ 2 * C := by have := n.isLt; omega
      have hn_eq : ∀ k ≤ 2 * C, (k ≤ n.val ↔ HasAtoms B m.val k x) := fun k hk => by
        rw [← hxn]; exact cappedAtoms_le_iff B (by omega)
      -- Helper for `a ∈ I_m` (so `x \ a` has invariant `mid m' (min n C) p`)
      have sdiff_inIdeal_inv : ∀ a ≤ x, InIdeal B m.val a →
          ∃ (n' : Fin (2 ^ (d - m'.val) + 1)) (h' : n'.val ≠ 0 ∨ p = true),
            inv B d (x \ a) = .mid m' n' p h' ∧ n'.val = min n.val C := by
        intro a hax ham
        have h1 : InIdeal B (m'.val + 1) (x \ a) := inIdeal_sdiff hx1
        have h2 : ¬ InIdeal B m'.val (x \ a) := fun h =>
          hx2 ((sup_sdiff_cancel_right hax) ▸ inIdeal_sup ham h)
        have hcap : (cappedAtoms B m'.val C (x \ a)).val = min n.val C := by
          refine (cappedAtoms_eq_iff B (min n.val C) (min_le_right _ _)).2 ⟨?_, fun hlt hmore => ?_⟩
          · rw [hasAtoms_sdiff_inIdeal ham]
            exact (hn_eq (min n.val C) (by omega)).1 (min_le_left _ _)
          · rw [hasAtoms_sdiff_inIdeal ham] at hmore
            have hle := (hn_eq (min n.val C + 1) (by omega)).2 hmore
            omega
        have hne0 : (cappedAtoms B m'.val C (x \ a)).val ≠ 0 ∨ p = true := by
          rw [hcap]
          rcases hp with h | h
          · left; have hCpos : 0 < C := Nat.two_pow_pos _; omega
          · exact Or.inr h
        refine ⟨cappedAtoms B m'.val C (x \ a), hne0,
          (inv_eq_mid_iff B).2 ⟨h1, h2, rfl, (hasAl_sdiff_inIdeal ham).trans hxp⟩, hcap⟩
      constructor
      · -- Forward direction: `splits = true → ∃ a ≤ x, ...`
        intro hsp
        simp only [splits, hm, dite_true] at hsp
        -- Subcase 1: `isBelow m.val u = true`
        by_cases hbu : isBelow m.val u = true
        · have hv_eq : ∃ (n₂ : Fin (2 ^ (d - m'.val) + 1)) (h₂ : n₂.val ≠ 0 ∨ p = true),
              v = .mid m' n₂ p h₂ ∧ n₂.val = min n.val C := by
            cases u with
            | zero =>
              cases v with
              | mid r₂ n₂ p₂ h₂ =>
                simp only [isBelow, Bool.true_and, decide_eq_true_eq] at hsp
                obtain ⟨rfl, hn₂, rfl⟩ := hsp
                exact ⟨n₂, h₂, rfl, hn₂⟩
              | _ => simp at hsp
            | high => simp [isBelow] at hbu
            | mid r₁ n₁ p₁ h₁ =>
              have hr₁ : r₁.val < m.val := by simpa [isBelow] using hbu
              cases v with
              | mid r₂ n₂ p₂ h₂ =>
                have hr₁ne : r₁ ≠ ⟨m.val, hm⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp only [hr₁ne, false_and, ite_false, hr₁, true_and] at hsp
                split_ifs at hsp with h2
                subst h2
                simp only [decide_eq_true_eq] at hsp
                obtain ⟨hn₂, rfl⟩ := hsp
                exact ⟨n₂, h₂, rfl, hn₂⟩
              | _ =>
                have hr₁ne : r₁ ≠ ⟨m.val, hm⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [hr₁ne] at hsp
          obtain ⟨n₂, h₂, rfl, hn₂⟩ := hv_eq
          obtain ⟨a, hax, hau⟩ := exists_of_isBelow B hx2 hbu
          have ham : InIdeal B m.val a := (isBelow_inv_iff B (by omega)).1 (hau.symm ▸ hbu)
          obtain ⟨n', h', hinv, hn'⟩ := sdiff_inIdeal_inv a hax ham
          refine ⟨a, hax, hau, ?_⟩
          rw [hinv]
          have hneq : n' = n₂ := Fin.ext (hn'.trans hn₂.symm)
          subst hneq; rfl
        · -- Subcase 2: `isBelow m.val v = true`
          by_cases hbv : isBelow m.val v = true
          · have hu_eq : ∃ (n₁ : Fin (2 ^ (d - m'.val) + 1)) (h₁ : n₁.val ≠ 0 ∨ p = true),
                u = .mid m' n₁ p h₁ ∧ n₁.val = min n.val C := by
              cases v with
              | zero =>
                cases u with
                | mid r₁ n₁ p₁ h₁ =>
                  simp only [isBelow, Bool.true_and, decide_eq_true_eq] at hsp
                  obtain ⟨rfl, hn₁, rfl⟩ := hsp
                  exact ⟨n₁, h₁, rfl, hn₁⟩
                | _ => simp at hsp
              | high => simp [isBelow] at hbv
              | mid r₂ n₂ p₂ h₂ =>
                have hr₂ : r₂.val < m.val := by simpa [isBelow] using hbv
                cases u with
                | mid r₁ n₁ p₁ h₁ =>
                  have hr₂ne : r₂ ≠ ⟨m.val, hm⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  have hnotlt : ¬ r₁.val < m.val := by simpa [isBelow] using hbu
                  simp only [hr₂ne, and_false, ite_false, hnotlt, hr₂, and_true] at hsp
                  split_ifs at hsp with h1
                  subst h1
                  simp only [decide_eq_true_eq] at hsp
                  obtain ⟨hn₁, rfl⟩ := hsp
                  exact ⟨n₁, h₁, rfl, hn₁⟩
                | _ =>
                  have hr₂ne : r₂ ≠ ⟨m.val, hm⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hr₂ne] at hsp
            obtain ⟨n₁, h₁, rfl, hn₁⟩ := hu_eq
            obtain ⟨b, hbx, hbv'⟩ := exists_of_isBelow B hx2 hbv
            have hbm : InIdeal B m.val b := (isBelow_inv_iff B (by omega)).1 (hbv'.symm ▸ hbv)
            obtain ⟨n', h', hinv, hn'⟩ := sdiff_inIdeal_inv b hbx hbm
            refine ⟨x \ b, sdiff_le, ?_, by rwa [sdiff_sdiff_eq_self hbx]⟩
            rw [hinv]
            have hneq : n' = n₁ := Fin.ext (hn'.trans hn₁.symm)
            subst hneq; rfl
          · -- Subcase 3: both `u` and `v` are `.mid m' ...`
            cases u with
            | zero => simp [isBelow] at hbu
            | high =>
              cases v with
              | mid _ _ _ _ => simp [isBelow] at hsp
              | _ => simp at hsp
            | mid r₁ n₁ p₁ h₁ =>
              cases v with
              | zero => simp [isBelow] at hbv
              | high => simp [isBelow] at hsp
              | mid r₂ n₂ p₂ h₂ =>
                have hr₁ge : ¬ r₁.val < m.val := by simpa [isBelow] using hbu
                have hr₂ge : ¬ r₂.val < m.val := by simpa [isBelow] using hbv
                simp only [hr₁ge, false_and, ite_false, hr₂ge, and_false] at hsp
                split_ifs at hsp with hr
                · obtain ⟨rfl, rfl⟩ := hr
                  simp only [decide_eq_true_eq] at hsp
                  obtain ⟨hpor, hsum_le, hcase⟩ := hsp
                  obtain ⟨x_atc, x_al, hdisj_x, hatc_x, hal_x, hxeq⟩ :=
                    exists_disjoint_atc_al (B := B) hx1
                  -- Step 1: Split `x_al` into `a_al` and `x_al \ a_al` matching `(p₁, p₂)`
                  have h_al_split : ∃ a_al ≤ x_al,
                      (¬ InIdeal B m'.val a_al ↔ p₁ = true) ∧
                      (¬ InIdeal B m'.val (x_al \ a_al) ↔ p₂ = true) := by
                    have hxal_iff : ¬ InIdeal B m'.val x_al ↔ p = true := by
                      rw [← hasAl_sup_atc_al hatc_x hal_x, ← hxeq]; exact hxp
                    cases p₁ <;> cases p₂ <;> simp only [Bool.false_or, Bool.true_or] at hpor
                    · subst hpor
                      have hxal : InIdeal B m'.val x_al := by
                        by_contra h; exact Bool.false_ne_true (hxal_iff.1 h)
                      exact ⟨⊥, bot_le, by simp [inIdeal_bot], by simp [hxal]⟩
                    · subst hpor
                      have hnxal : ¬ InIdeal B m'.val x_al := hxal_iff.2 rfl
                      exact ⟨⊥, bot_le, by simp [inIdeal_bot], by simp [hnxal]⟩
                    · subst hpor
                      have hnxal : ¬ InIdeal B m'.val x_al := hxal_iff.2 rfl
                      exact ⟨x_al, le_rfl, by simp [hnxal], by simp [inIdeal_bot]⟩
                    · subst hpor
                      have hnxal : ¬ InIdeal B m'.val x_al := hxal_iff.2 rfl
                      obtain ⟨u_al, hule, hnu, hns, -, -⟩ := split_al hnxal hal_x
                      exact ⟨u_al, hule, by simp [hnu], by simp [hns]⟩
                  obtain ⟨a_al, ha_al_le, ha_al_iff, hb_al_iff⟩ := h_al_split
                  -- Step 2: Split `x_atc` into `a_atc` and `x_atc \ a_atc` matching `(n₁, n₂)`
                  have hxatc_atoms : ∀ k ≤ 2 * C, (k ≤ n.val ↔ HasAtoms B m'.val k x_atc) :=
                    fun k hk => by
                      rw [hn_eq k hk, hxeq, hasAtoms_sup_al hal_x]
                  have h_atc_split : ∃ a_atc ≤ x_atc,
                      cappedAtoms B m'.val C a_atc = n₁ ∧
                      cappedAtoms B m'.val C (x_atc \ a_atc) = n₂ := by
                    by_cases hn₁lt : n₁.val < C
                    · -- Pick `n₁` atoms in `x_atc` for `a_atc`
                      obtain ⟨f, hf, hpw⟩ := (hxatc_atoms n₁.val (by omega)).1 (by omega)
                      let a_atc : B := Finset.univ.sup f
                      have ha_le : a_atc ≤ x_atc := Finset.sup_le fun i _ => (hf i).1
                      have h1_eq : (cappedAtoms B m'.val C a_atc).val = n₁.val :=
                        (cappedAtoms_eq_iff B n₁.val (Nat.le_of_lt_succ n₁.isLt)).2
                          ⟨⟨f, fun i => ⟨Finset.le_sup (Finset.mem_univ i), (hf i).2⟩, hpw⟩,
                           fun _ => not_hasAtoms_succ_sup f fun i => (hf i).2⟩
                      have h2_eq : (cappedAtoms B m'.val C (x_atc \ a_atc)).val = n₂.val := by
                        refine (cappedAtoms_eq_iff B n₂.val (Nat.le_of_lt_succ n₂.isLt)).2 ⟨?_, fun hn₂lt hmore => ?_⟩
                        · have hx_has := (hxatc_atoms (n₁.val + n₂.val) (by omega)).1 hsum_le
                          obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ := hasAtoms_split ha_le hx_has
                          have hk₁le : k₁ ≤ n₁.val := by
                            by_contra hgt; push Not at hgt
                            exact not_hasAtoms_succ_sup f (fun i => (hf i).2)
                              (hasAtoms_mono_k (by omega) hk₁)
                          exact hasAtoms_mono_k (by omega) hk₂
                        · have hsum_eq : n₁.val + n₂.val = n.val := by
                            rcases hcase with h | h | h <;> dsimp only [C] at * <;> omega
                          have hadd := hasAtoms_add_of_disjoint disjoint_sdiff_self_right
                            (⟨f, fun i => ⟨Finset.le_sup (Finset.mem_univ i), (hf i).2⟩, hpw⟩ : HasAtoms B m'.val n₁.val a_atc)
                            hmore
                          rw [sup_sdiff_cancel_right ha_le] at hadd
                          have hle := (hxatc_atoms (n₁.val + (n₂.val + 1)) (by omega)).2 hadd
                          omega
                      exact ⟨a_atc, ha_le, Fin.ext h1_eq, Fin.ext h2_eq⟩
                    · -- `n₁.val = C`: pick `n₂` atoms in `x_atc` for `b_atc`, set `a_atc = x_atc \ b_atc`
                      have hn₁C : n₁.val = C := by have := n₁.isLt; dsimp only [C, m'] at *; omega
                      obtain ⟨f, hf, hpw⟩ := (hxatc_atoms n₂.val (by omega)).1 (by omega)
                      let b_atc : B := Finset.univ.sup f
                      have hb_le : b_atc ≤ x_atc := Finset.sup_le fun i _ => (hf i).1
                      have h2_eq : (cappedAtoms B m'.val C b_atc).val = n₂.val :=
                        (cappedAtoms_eq_iff B n₂.val (Nat.le_of_lt_succ n₂.isLt)).2
                          ⟨⟨f, fun i => ⟨Finset.le_sup (Finset.mem_univ i), (hf i).2⟩, hpw⟩,
                           fun _ => not_hasAtoms_succ_sup f fun i => (hf i).2⟩
                      have h1_eq : (cappedAtoms B m'.val C (x_atc \ b_atc)).val = n₁.val := by
                        refine (cappedAtoms_eq_iff B n₁.val (Nat.le_of_lt_succ n₁.isLt)).2
                          ⟨?_, fun hlt => by dsimp only [C, m'] at *; omega⟩
                        have hx_has := (hxatc_atoms (n₁.val + n₂.val) (by omega)).1 hsum_le
                        obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ := hasAtoms_split hb_le hx_has
                        have hk₁le : k₁ ≤ n₂.val := by
                          by_contra hgt; push Not at hgt
                          exact not_hasAtoms_succ_sup f (fun i => (hf i).2)
                            (hasAtoms_mono_k (by omega) hk₁)
                        exact hasAtoms_mono_k (by omega) hk₂
                      exact ⟨x_atc \ b_atc, sdiff_le, Fin.ext h1_eq,
                        by rw [sdiff_sdiff_eq_self hb_le]; exact Fin.ext h2_eq⟩
                  obtain ⟨a_atc, ha_atc_le, ha_atc_cap, hb_atc_cap⟩ := h_atc_split
                  -- Combine `a = a_atc ⊔ a_al`
                  let a : B := a_atc ⊔ a_al
                  have hax : a ≤ x := hxeq ▸ sup_le_sup ha_atc_le ha_al_le
                  have hxa : x \ a = (x_atc \ a_atc) ⊔ (x_al \ a_al) := by
                    rw [hxeq]
                    apply le_antisymm
                    · rw [sdiff_le_iff]
                      apply le_of_eq
                      calc x_atc ⊔ x_al
                          = (a_atc ⊔ (x_atc \ a_atc)) ⊔ (a_al ⊔ (x_al \ a_al)) := by
                              rw [sup_sdiff_cancel_right ha_atc_le, sup_sdiff_cancel_right ha_al_le]
                        _ = (a_atc ⊔ a_al) ⊔ ((x_atc \ a_atc) ⊔ (x_al \ a_al)) := by ac_rfl
                    · refine sup_le ?_ ?_
                      · exact le_sdiff.2 ⟨sdiff_le.trans le_sup_left,
                          disjoint_sup_right.2 ⟨disjoint_sdiff_self_left,
                            hdisj_x.mono sdiff_le ha_al_le⟩⟩
                      · exact le_sdiff.2 ⟨sdiff_le.trans le_sup_right,
                          disjoint_sup_right.2 ⟨hdisj_x.symm.mono sdiff_le ha_atc_le,
                            disjoint_sdiff_self_left⟩⟩
                  have ha_inv : inv B d a = .mid m' n₁ p₁ h₁ := by
                    refine (inv_eq_mid_iff B).2 ⟨inIdeal_mono_le hax hx1, ?_, ?_, ?_⟩
                    · intro ham
                      rcases h₁ with hn₁0 | hp₁t
                      · have h1 : HasAtoms B m'.val 1 a_atc :=
                          (cappedAtoms_le_iff B (Nat.one_le_two_pow)).1 (by rw [ha_atc_cap]; omega)
                        obtain ⟨g, hg, -⟩ := h1
                        exact (hg 0).2.1 (inIdeal_mono_le ((hg 0).1.trans le_sup_left) ham)
                      · exact (ha_al_iff.2 hp₁t) (inIdeal_mono_le le_sup_right ham)
                    · apply Fin.ext
                      rw [← ha_atc_cap]
                      refine (cappedAtoms_eq_iff B _ (Nat.le_of_lt_succ (cappedAtoms B m'.val C a_atc).isLt)).2 ⟨?_, fun hlt => ?_⟩
                      · rw [hasAtoms_sup_al (al_mono_le ha_al_le hal_x)]
                        exact (cappedAtoms_le_iff B (Nat.le_of_lt_succ (cappedAtoms B m'.val C a_atc).isLt)).1 le_rfl
                      · rw [hasAtoms_sup_al (al_mono_le ha_al_le hal_x)]
                        exact ((cappedAtoms_eq_iff B _ (Nat.le_of_lt_succ (cappedAtoms B m'.val C a_atc).isLt)).1 rfl).2 hlt
                    · exact (hasAl_sup_atc_al (atc_mono_le ha_atc_le hatc_x) (al_mono_le ha_al_le hal_x)).trans ha_al_iff
                  have hb_inv : inv B d (x \ a) = .mid m' n₂ p₂ h₂ := by
                    rw [hxa]
                    refine (inv_eq_mid_iff B).2 ⟨inIdeal_mono_le (hxa ▸ sdiff_le) hx1, ?_, ?_, ?_⟩
                    · intro hbm
                      rcases h₂ with hn₂0 | hp₂t
                      · have h1 : HasAtoms B m'.val 1 (x_atc \ a_atc) :=
                          (cappedAtoms_le_iff B (Nat.one_le_two_pow)).1 (by rw [hb_atc_cap]; omega)
                        obtain ⟨g, hg, -⟩ := h1
                        exact (hg 0).2.1 (inIdeal_mono_le ((hg 0).1.trans le_sup_left) hbm)
                      · exact (hb_al_iff.2 hp₂t) (inIdeal_mono_le le_sup_right hbm)
                    · apply Fin.ext
                      rw [← hb_atc_cap]
                      refine (cappedAtoms_eq_iff B _ (Nat.le_of_lt_succ (cappedAtoms B m'.val C (x_atc \ a_atc)).isLt)).2 ⟨?_, fun hlt => ?_⟩
                      · rw [hasAtoms_sup_al (al_mono_le sdiff_le hal_x)]
                        exact (cappedAtoms_le_iff B (Nat.le_of_lt_succ (cappedAtoms B m'.val C (x_atc \ a_atc)).isLt)).1 le_rfl
                      · rw [hasAtoms_sup_al (al_mono_le sdiff_le hal_x)]
                        exact ((cappedAtoms_eq_iff B _ (Nat.le_of_lt_succ (cappedAtoms B m'.val C (x_atc \ a_atc)).isLt)).1 rfl).2 hlt
                    · exact (hasAl_sup_atc_al (atc_mono_le sdiff_le hatc_x) (al_mono_le sdiff_le hal_x)).trans hb_al_iff
                  exact ⟨a, hax, ha_inv, hb_inv⟩
      · -- Backward direction: `∃ a ≤ x, inv B d a = u ∧ inv B d (x \ a) = v → splits = true`
        rintro ⟨a, hax, rfl, rfl⟩
        simp only [splits, hm, dite_true]
        by_cases ham : InIdeal B m.val a
        · have hbu : isBelow m.val (inv B d a) = true := (isBelow_inv_iff B (by omega)).2 ham
          obtain ⟨n', h', hinv, hn'⟩ := sdiff_inIdeal_inv a hax ham
          rw [hinv]
          cases hu : inv B d a with
          | zero => simp [isBelow, m', C, hn']
          | high => rw [hu] at hbu; simp [isBelow] at hbu
          | mid r₁ n₁ p₁ h₁ =>
            rw [hu] at hbu
            have hr₁ : r₁.val < m.val := by simpa [isBelow] using hbu
            have hr₁ne : r₁ ≠ ⟨m.val, hm⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [m', C, hr₁ne, hr₁, hn']
        · by_cases hbm : InIdeal B m.val (x \ a)
          · have hbv : isBelow m.val (inv B d (x \ a)) = true :=
              (isBelow_inv_iff B (by omega)).2 hbm
            obtain ⟨n', h', hinv, hn'⟩ := sdiff_inIdeal_inv (x \ a) sdiff_le hbm
            rw [sdiff_sdiff_eq_self hax] at hinv
            rw [hinv]
            cases hv : inv B d (x \ a) with
            | zero => simp [isBelow, m', C, hn']
            | high => rw [hv] at hbv; simp [isBelow] at hbv
            | mid r₂ n₂ p₂ h₂ =>
              rw [hv] at hbv
              have hr₂ : r₂.val < m.val := by simpa [isBelow] using hbv
              have hr₂ne : r₂ ≠ ⟨m.val, hm⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [m', C, hr₂ne, hr₂, hn']
          · -- Both `a ∉ I_m` and `x \ a ∉ I_m`
            have ha1 : InIdeal B (m'.val + 1) a := inIdeal_mono_le hax hx1
            have hb1 : InIdeal B (m'.val + 1) (x \ a) := inIdeal_sdiff hx1
            cases hu : inv B d a with
            | zero => exact absurd ((inv_eq_zero_iff B).1 hu ▸ inIdeal_bot m.val) ham
            | high => exact absurd (inIdeal_mono (by omega : m.val + 1 ≤ d) ha1) ((inv_eq_high_iff B).1 hu)
            | mid r₁ n₁ p₁ h₁ =>
              obtain ⟨hr₁1, hr₁2, hn₁, hp₁⟩ := (inv_eq_mid_iff B).1 hu
              have hr₁eq : r₁ = m' := Fin.ext (by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact ham (inIdeal_mono hlt hr₁1)
                · exact hr₁2 (inIdeal_mono hgt ha1))
              subst hr₁eq
              cases hv : inv B d (x \ a) with
              | zero => exact absurd ((inv_eq_zero_iff B).1 hv ▸ inIdeal_bot m.val) hbm
              | high => exact absurd (inIdeal_mono (by omega : m.val + 1 ≤ d) hb1) ((inv_eq_high_iff B).1 hv)
              | mid r₂ n₂ p₂ h₂ =>
                obtain ⟨hr₂1, hr₂2, hn₂, hp₂⟩ := (inv_eq_mid_iff B).1 hv
                have hr₂eq : r₂ = m' := Fin.ext (by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · exact hbm (inIdeal_mono hlt hr₂1)
                  · exact hr₂2 (inIdeal_mono hgt hb1))
                subst hr₂eq
                simp only [m', and_self, ite_true, decide_eq_true_eq]
                refine ⟨?_, ?_, ?_⟩
                · apply Bool.eq_iff_iff.2
                  rw [Bool.or_eq_true, ← hp₁, ← hp₂, ← hxp]
                  exact (hasAl_split hax).symm
                · have h1 := (cappedAtoms_le_iff B (Nat.le_of_lt_succ n₁.isLt)).1 (by rw [hn₁])
                  have h2 := (cappedAtoms_le_iff B (Nat.le_of_lt_succ n₂.isLt)).1 (by rw [hn₂])
                  have hadd := hasAtoms_add_of_disjoint disjoint_sdiff_self_right h1 h2
                  rw [sup_sdiff_cancel_right hax] at hadd
                  exact (hn_eq (n₁.val + n₂.val)
                    (by have := n₁.isLt; have := n₂.isLt; dsimp only [C, m'] at *; omega)).2 hadd
                · by_contra hbad
                  push Not at hbad
                  obtain ⟨h1ne, h2ne, hsumne⟩ := hbad
                  have h1lt : n₁.val < C := by have := n₁.isLt; dsimp only [C, m'] at *; omega
                  have h2lt : n₂.val < C := by have := n₂.isLt; dsimp only [C, m'] at *; omega
                  have h1no : ¬ HasAtoms B m'.val (n₁.val + 1) a :=
                    ((cappedAtoms_eq_iff B n₁.val (Nat.le_of_lt_succ n₁.isLt)).1 (congrArg Fin.val hn₁)).2 h1lt
                  have h2no : ¬ HasAtoms B m'.val (n₂.val + 1) (x \ a) :=
                    ((cappedAtoms_eq_iff B n₂.val (Nat.le_of_lt_succ n₂.isLt)).1 (congrArg Fin.val hn₂)).2 h2lt
                  have h1 := (cappedAtoms_le_iff B (Nat.le_of_lt_succ n₁.isLt)).1 (by rw [hn₁])
                  have h2 := (cappedAtoms_le_iff B (Nat.le_of_lt_succ n₂.isLt)).1 (by rw [hn₂])
                  have hadd := hasAtoms_add_of_disjoint disjoint_sdiff_self_right h1 h2
                  rw [sup_sdiff_cancel_right hax] at hadd
                  have hle := (hn_eq (n₁.val + n₂.val) (by omega)).2 hadd
                  have hlt : n₁.val + n₂.val < n.val := lt_of_le_of_ne hle hsumne
                  have hxmore : HasAtoms B m'.val (n₁.val + n₂.val + 1) x :=
                    (hn_eq (n₁.val + n₂.val + 1) (by omega)).1 (by omega)
                  obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ := hasAtoms_split hax hxmore
                  have : k₁ ≤ n₁.val := by by_contra h; exact h1no (hasAtoms_mono_k (by omega) hk₁)
                  have : k₂ ≤ n₂.val := by by_contra h; exact h2no (hasAtoms_mono_k (by omega) hk₂)
                  omega
    · -- Case `m.val = d`
      have hmd : m.val = d := by have := m.isLt; omega
      have hpow : 2 ^ (d + 1 - m.val) = 2 := by rw [hmd]; norm_num
      simp only [splits, hm, dite_false]
      by_cases hatom : n.val = 1 ∧ p = false
      · simp only [hatom, and_self, ite_true, decide_eq_true_eq]
        have hxat : At B d x := by
          rw [← hmd]
          refine at_of_not_hasAtoms_two_not_hasAl hx2 ?_ ?_
          · intro h2
            have hle : 2 ≤ n.val := by
              rw [← hxn]; exact (cappedAtoms_le_iff B (by omega)).2 h2
            omega
          · intro hal; exact Bool.false_ne_true (hatom.2 ▸ hxp.1 hal)
        constructor
        · rintro (⟨rfl, hv⟩ | ⟨hu, rfl⟩)
          · have hbv : isBelow d v = true := by
              cases v with
              | zero => rfl
              | high => exact absurd rfl hv
              | mid r _ _ _ => simp [isBelow, r.isLt]
            obtain ⟨b, hbx, hbv'⟩ := exists_of_isBelow B (hmd ▸ hx2) hbv
            have hbd : InIdeal B d b := (isBelow_inv_iff B le_rfl).1 (hbv'.symm ▸ hbv)
            refine ⟨x \ b, sdiff_le, (inv_eq_high_iff B).2 fun h => hxat.1 ?_, by rwa [sdiff_sdiff_eq_self hbx]⟩
            rw [← sup_sdiff_cancel_right hbx]; exact inIdeal_sup hbd h
          · have hbu : isBelow d u = true := by
              cases u with
              | zero => rfl
              | high => exact absurd rfl hu
              | mid r _ _ _ => simp [isBelow, r.isLt]
            obtain ⟨a, hax, hau'⟩ := exists_of_isBelow B (hmd ▸ hx2) hbu
            have had : InIdeal B d a := (isBelow_inv_iff B le_rfl).1 (hau'.symm ▸ hbu)
            refine ⟨a, hax, hau', (inv_eq_high_iff B).2 fun h => hxat.1 ?_⟩
            rw [← sup_sdiff_cancel_right hax]; exact inIdeal_sup had h
        · rintro ⟨a, hax, rfl, rfl⟩
          rcases hxat.2 a hax with had | hsd
          · right
            refine ⟨fun h => (inv_eq_high_iff B).1 h had, (inv_eq_high_iff B).2 fun h => hxat.1 ?_⟩
            rw [← sup_sdiff_cancel_right hax]; exact inIdeal_sup had h
          · left
            refine ⟨(inv_eq_high_iff B).2 fun h => hxat.1 ?_, fun h => (inv_eq_high_iff B).1 h hsd⟩
            rw [← sup_sdiff_cancel_right hax]; exact inIdeal_sup h hsd
      · simp only [hatom, ite_false, decide_eq_true_eq]
        constructor
        · intro hor
          by_cases hu : u = .high
          · subst hu
            by_cases hv : v = .high
            · subst hv
              by_cases hp_true : p = true
              · obtain ⟨w, hwx, hnw, hwal⟩ := hxp.2 hp_true
                obtain ⟨u_w, hule, hnu, hns, -, -⟩ := split_al hnw hwal
                refine ⟨u_w, hule.trans hwx, (inv_eq_high_iff B).2 (hmd ▸ hnu),
                  (inv_eq_high_iff B).2 fun h => (hmd ▸ hns) (inIdeal_mono_le (sdiff_le_sdiff_right hwx) h)⟩
              · have hn2 : n.val = 2 := by
                  have hlt : n.val < 3 := n.isLt.trans_le (by rw [hpow])
                  rcases hp with h | h
                  · have hpf : p = false := Bool.eq_false_iff.2 hp_true
                    have hne1 : n.val ≠ 1 := fun h1 => hatom ⟨h1, hpf⟩
                    omega
                  · exact absurd h hp_true
                have h2 : HasAtoms B d 2 x := by
                  rw [← hmd]
                  exact (cappedAtoms_le_iff B (C := 2 ^ (d + 1 - m.val)) (by omega)).1
                    (by rw [hxn, hn2])
                obtain ⟨f, hf, hpw⟩ := h2
                refine ⟨f 0, (hf 0).1, (inv_eq_high_iff B).2 (hf 0).2.1, (inv_eq_high_iff B).2 ?_⟩
                intro h
                have h1le : f 1 ≤ x \ f 0 :=
                  le_sdiff.2 ⟨(hf 1).1, (hpw (by decide : (1 : Fin 2) ≠ 0))⟩
                exact (hf 1).2.1 (inIdeal_mono_le h1le h)
            · have hbv : isBelow d v = true := by
                cases v with
                | zero => rfl
                | high => exact absurd rfl hv
                | mid r _ _ _ => simp [isBelow, r.isLt]
              obtain ⟨b, hbx, hbv'⟩ := exists_of_isBelow B (hmd ▸ hx2) hbv
              have hbd : InIdeal B d b := (isBelow_inv_iff B le_rfl).1 (hbv'.symm ▸ hbv)
              refine ⟨x \ b, sdiff_le, (inv_eq_high_iff B).2 fun h => (hmd ▸ hx2) ?_,
                by rwa [sdiff_sdiff_eq_self hbx]⟩
              rw [← sup_sdiff_cancel_right hbx]; exact inIdeal_sup hbd h
          · have hv : v = .high := hor.resolve_left hu
            subst hv
            have hbu : isBelow d u = true := by
              cases u with
              | zero => rfl
              | high => exact absurd rfl hu
              | mid r _ _ _ => simp [isBelow, r.isLt]
            obtain ⟨a, hax, hau'⟩ := exists_of_isBelow B (hmd ▸ hx2) hbu
            have had : InIdeal B d a := (isBelow_inv_iff B le_rfl).1 (hau'.symm ▸ hbu)
            refine ⟨a, hax, hau', (inv_eq_high_iff B).2 fun h => (hmd ▸ hx2) ?_⟩
            rw [← sup_sdiff_cancel_right hax]; exact inIdeal_sup had h
        · rintro ⟨a, hax, rfl, rfl⟩
          by_contra h
          push Not at h
          have h1 : InIdeal B d a := by simpa [inv_eq_high_iff] using h.1
          have h2 : InIdeal B d (x \ a) := by simpa [inv_eq_high_iff] using h.2
          exact (hmd ▸ hx2) ((sup_sdiff_cancel_right hax) ▸ inIdeal_sup h1 h2)

end RealizeInv

/-! ### Constituents and formula evaluation on invariants -/

/-- Quantifier depth of a `boolAlgLang` bounded formula. -/
def depth {n : ℕ} : boolAlgLang.BoundedFormula Empty n → ℕ
  | .falsum => 0
  | .equal _ _ => 0
  | .rel _ _ => 0
  | .imp φ ψ => max (depth φ) (depth ψ)
  | .all φ => depth φ + 1

/-- Evaluate a `boolAlgLang` term on a Boolean assignment `s : Fin n → Bool`. -/
def evalTerm {n : ℕ} : boolAlgLang.Term (Empty ⊕ Fin n) → (Fin n → Bool) → Bool
  | .var (.inl e), _ => Empty.elim e
  | .var (.inr i), s => s i
  | .func .bot _, _ => false
  | .func .top _, _ => true
  | .func .compl ts, s => !(evalTerm (ts 0) s)
  | .func .sup ts, s => evalTerm (ts 0) s || evalTerm (ts 1) s
  | .func .inf ts, s => evalTerm (ts 0) s && evalTerm (ts 1) s

/-- The `s`-th constituent (minterm) of a tuple `xs : Fin n → B`. -/
def constituent {B : Type*} [BooleanAlgebra B] {n : ℕ} (xs : Fin n → B) (s : Fin n → Bool) : B :=
  Finset.univ.inf fun i => if s i then xs i else (xs i)ᶜ

theorem constituent_disjoint {B : Type*} [BooleanAlgebra B] {n : ℕ} (xs : Fin n → B)
    {s t : Fin n → Bool} (h : s ≠ t) :
    Disjoint (constituent xs s) (constituent xs t) := by
  have hex : ∃ i, s i ≠ t i := by
    by_contra hall; push Not at hall; exact h (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 : constituent xs s ≤ if s i then xs i else (xs i)ᶜ := Finset.inf_le (Finset.mem_univ i)
  have h2 : constituent xs t ≤ if t i then xs i else (xs i)ᶜ := Finset.inf_le (Finset.mem_univ i)
  cases hs : s i <;> cases ht : t i
  · exact absurd (hs.trans ht.symm) hi
  · simp only [hs, Bool.false_eq_true, ite_false] at h1
    simp only [ht, ite_true] at h2
    exact disjoint_compl_left.mono h1 h2
  · simp only [hs, ite_true] at h1
    simp only [ht, Bool.false_eq_true, ite_false] at h2
    exact disjoint_compl_right.mono h1 h2
  · exact absurd (hs.trans ht.symm) hi

private theorem inf_finset_sup {B : Type*} [BooleanAlgebra B] {ι : Type*}
    (x : B) (s : Finset ι) (f : ι → B) :
    x ⊓ s.sup f = s.sup fun i => x ⊓ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

theorem sup_constituent {B : Type*} [BooleanAlgebra B] {n : ℕ} (xs : Fin n → B) :
    (Finset.univ : Finset (Fin n → Bool)).sup (constituent xs) = ⊤ := by
  induction n with
  | zero =>
    have h0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim s _
    rw [h0, Finset.sup_singleton]
    simp [constituent]
  | succ n ih =>
    have hstep : ∀ s : Fin n → Bool,
        constituent xs (Fin.snoc s true) ⊔ constituent xs (Fin.snoc s false) =
          constituent (Fin.init xs) s := by
      intro s
      have hsplit : ∀ b : Bool,
          constituent xs (Fin.snoc s b) =
            constituent (Fin.init xs) s ⊓ (if b then xs (Fin.last n) else (xs (Fin.last n))ᶜ) := by
        intro b
        simp only [constituent]
        have hU : (Finset.univ : Finset (Fin (n + 1))) =
            Finset.cons (Fin.last n) (Finset.univ.map (Fin.succAboveEmb (Fin.last n))) (by simp) :=
          Fin.univ_succAbove n (Fin.last n)
        rw [hU, Finset.inf_cons, Finset.inf_map, inf_comm]
        congr 1
        · congr 1
          funext i
          simp [Fin.init, Fin.succAbove_last, Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      rw [hsplit true, hsplit false]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    rw [← ih (Fin.init xs)]
    apply le_antisymm
    · exact le_top.trans (by rw [ih (Fin.init xs)])
    · refine Finset.sup_le fun s _ => ?_
      rw [← hstep s]
      exact sup_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

theorem realize_term_inf_constituent {B : Type*} [BooleanAlgebra B] {n : ℕ} (xs : Fin n → B)
    (t : boolAlgLang.Term (Empty ⊕ Fin n)) (s : Fin n → Bool) :
    t.realize (Sum.elim Empty.elim xs) ⊓ constituent xs s =
      if evalTerm t s then constituent xs s else ⊥ := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact Empty.elim e
    | inr i =>
      simp only [Term.realize_var, Sum.elim_inr, evalTerm]
      have hle : constituent xs s ≤ if s i then xs i else (xs i)ᶜ :=
        Finset.inf_le (Finset.mem_univ i)
      by_cases hsi : s i = true
      · simp only [hsi, ite_true] at hle ⊢
        exact inf_eq_right.2 hle
      · simp only [hsi, ite_false] at hle ⊢
        exact (disjoint_compl_right.mono_right hle).eq_bot
  | func f ts ih =>
    cases f with
    | bot =>
      change ⊥ ⊓ constituent xs s = _
      simp [evalTerm]
    | top =>
      change ⊤ ⊓ constituent xs s = _
      simp [evalTerm]
    | compl =>
      change ((ts 0).realize (Sum.elim Empty.elim xs))ᶜ ⊓ constituent xs s = _
      simp only [evalTerm]
      have h0 := ih 0
      by_cases he : evalTerm (ts 0) s = true
      · simp only [he, ite_true] at h0
        simp only [he, Bool.not_true, Bool.false_eq_true, ite_false]
        have hle : constituent xs s ≤ (ts 0).realize (Sum.elim Empty.elim xs) := inf_eq_right.1 h0
        exact (disjoint_compl_left.mono_right hle).eq_bot
      · have hef : evalTerm (ts 0) s = false := Bool.eq_false_iff.2 he
        simp only [hef, Bool.false_eq_true, ite_false] at h0
        simp only [hef, Bool.not_false, ite_true]
        rw [inf_eq_right]
        exact Disjoint.le_compl_left (disjoint_iff.2 h0)
    | sup =>
      change ((ts 0).realize (Sum.elim Empty.elim xs) ⊔ (ts 1).realize (Sum.elim Empty.elim xs)) ⊓
        constituent xs s = _
      rw [inf_sup_right, ih 0, ih 1]
      simp only [evalTerm]
      by_cases h0 : evalTerm (ts 0) s = true <;> by_cases h1 : evalTerm (ts 1) s = true <;>
        simp [h0, h1]
    | inf =>
      change ((ts 0).realize (Sum.elim Empty.elim xs) ⊓ (ts 1).realize (Sum.elim Empty.elim xs)) ⊓
        constituent xs s = _
      have : ((ts 0).realize (Sum.elim Empty.elim xs) ⊓ (ts 1).realize (Sum.elim Empty.elim xs)) ⊓
          constituent xs s =
          ((ts 0).realize (Sum.elim Empty.elim xs) ⊓ constituent xs s) ⊓
          ((ts 1).realize (Sum.elim Empty.elim xs) ⊓ constituent xs s) := by
        ac_rfl
      rw [this, ih 0, ih 1]
      simp only [evalTerm]
      by_cases h0 : evalTerm (ts 0) s = true <;> by_cases h1 : evalTerm (ts 1) s = true <;>
        simp [h0, h1]

theorem realize_term_eq_iff {B : Type*} [BooleanAlgebra B] {n : ℕ} (xs : Fin n → B)
    (t₁ t₂ : boolAlgLang.Term (Empty ⊕ Fin n)) :
    t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔
      ∀ s : Fin n → Bool, evalTerm t₁ s ≠ evalTerm t₂ s → constituent xs s = ⊥ := by
  constructor
  · intro heq s hne
    have h1 := realize_term_inf_constituent xs t₁ s
    have h2 := realize_term_inf_constituent xs t₂ s
    rw [heq] at h1
    rw [h1] at h2
    cases e1 : evalTerm t₁ s <;> cases e2 : evalTerm t₂ s
    · exact absurd (e1.trans e2.symm) hne
    · simpa [e1, e2] using h2.symm
    · simpa [e1, e2] using h2
    · exact absurd (e1.trans e2.symm) hne
  · intro hall
    have hinf : ∀ s : Fin n → Bool,
        t₁.realize (Sum.elim Empty.elim xs) ⊓ constituent xs s =
        t₂.realize (Sum.elim Empty.elim xs) ⊓ constituent xs s := by
      intro s
      rw [realize_term_inf_constituent, realize_term_inf_constituent]
      by_cases he : evalTerm t₁ s = evalTerm t₂ s
      · rw [he]
      · rw [hall s he]; split_ifs <;> rfl
    have hdecomp : ∀ x : B, x = Finset.univ.sup fun s => x ⊓ constituent xs s := fun x => by
      rw [← inf_finset_sup, sup_constituent, inf_top_eq]
    rw [hdecomp (t₁.realize _), hdecomp (t₂.realize _)]
    congr 1; funext s; exact hinf s

theorem constituent_snoc {B : Type*} [BooleanAlgebra B] {n : ℕ} (xs : Fin n → B) (y : B)
    (s : Fin (n + 1) → Bool) :
    constituent (Fin.snoc xs y) s =
      if s (Fin.last n) then constituent xs (Fin.init s) ⊓ y
      else constituent xs (Fin.init s) \ y := by
  simp only [constituent]
  have hU : (Finset.univ : Finset (Fin (n + 1))) =
      Finset.cons (Fin.last n) (Finset.univ.map (Fin.succAboveEmb (Fin.last n))) (by simp) :=
    Fin.univ_succAbove n (Fin.last n)
  rw [hU, Finset.inf_cons, Finset.inf_map]
  have h1 : (Finset.univ.inf fun i : Fin n =>
      if s ((Fin.last n).succAbove i) then (Fin.snoc xs y : Fin (n + 1) → B) ((Fin.last n).succAbove i)
      else ((Fin.snoc xs y : Fin (n + 1) → B) ((Fin.last n).succAbove i))ᶜ) =
      Finset.univ.inf fun i : Fin n => if Fin.init s i then xs i else (xs i)ᶜ := by
    congr 1; funext i; simp [Fin.init, Fin.succAbove_last, Fin.snoc_castSucc]; rfl
  change (if s (Fin.last n) then (Fin.snoc xs y : Fin (n + 1) → B) (Fin.last n)
    else ((Fin.snoc xs y : Fin (n + 1) → B) (Fin.last n))ᶜ) ⊓
    (Finset.univ.inf fun i : Fin n =>
      if s ((Fin.last n).succAbove i) then (Fin.snoc xs y : Fin (n + 1) → B) ((Fin.last n).succAbove i)
      else ((Fin.snoc xs y : Fin (n + 1) → B) ((Fin.last n).succAbove i))ᶜ) = _
  rw [Fin.snoc_last, h1]
  cases s (Fin.last n)
  · simp [sdiff_eq, inf_comm]
  · simp [inf_comm]

/-- Computable list of all `Fin n → Bool` assignments, without duplicates. -/
def allBitVecs : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allBitVecs n).flatMap fun s => [Fin.snoc s false, Fin.snoc s true]

theorem mem_allBitVecs : ∀ {n : ℕ} (s : Fin n → Bool), s ∈ allBitVecs n
  | 0, s => by simp [allBitVecs, Subsingleton.elim s Fin.elim0]
  | n + 1, s => by
    simp only [allBitVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.init s, mem_allBitVecs (Fin.init s), ?_⟩
    cases h : s (Fin.last n)
    · left; rw [← h, Fin.snoc_init_self]
    · right; rw [← h, Fin.snoc_init_self]

theorem nodup_allBitVecs : ∀ n : ℕ, (allBitVecs n).Nodup
  | 0 => by simp [allBitVecs]
  | n + 1 => by
    rw [allBitVecs, List.nodup_flatMap]
    refine ⟨fun s _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      refine ⟨fun h => ?_, not_false⟩
      have := congrFun h (Fin.last n)
      simp at this
    · refine (nodup_allBitVecs n).imp fun {s t} hst x hx1 hx2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hst (by have := congrArg Fin.init h; simpa using this)

/-- Computable equality test on `Fin n → Bool` (avoiding `Fintype`/`Quotient` in the kernel). -/
def eqBitVec {n : ℕ} (s t : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => s i == t i

theorem eqBitVec_eq_true {n : ℕ} (s t : Fin n → Bool) :
    eqBitVec s t = true ↔ s = t := by
  simp only [eqBitVec, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- Check a predicate `P` on all valid split-assignments for a list of constituents `ls`. -/
def forallSplitsAux {n d : ℕ} (σ : (Fin n → Bool) → Inv (d + 1))
    (P : ((Fin n → Bool) → Inv d × Inv d) → Bool) :
    List (Fin n → Bool) → ((Fin n → Bool) → Inv d × Inv d) → Bool
  | [], acc => P acc
  | s :: rest, acc =>
    (validSplits d (σ s)).all fun uv =>
      forallSplitsAux σ P rest (fun t => if eqBitVec t s then uv else acc t)

/-- Quantify over all valid splits `f : (Fin n → Bool) → Inv d × Inv d` of `σ`. -/
def forallSplits {n d : ℕ} (σ : (Fin n → Bool) → Inv (d + 1))
    (P : ((Fin n → Bool) → Inv d × Inv d) → Bool) : Bool :=
  forallSplitsAux σ P (allBitVecs n) (fun _ => (.zero, .zero))

theorem forallSplitsAux_eq_true {n d : ℕ} (σ : (Fin n → Bool) → Inv (d + 1))
    (P : ((Fin n → Bool) → Inv d × Inv d) → Bool) :
    ∀ (ls : List (Fin n → Bool)) (acc : (Fin n → Bool) → Inv d × Inv d),
      ls.Nodup →
      (forallSplitsAux σ P ls acc = true ↔
        ∀ f : (Fin n → Bool) → Inv d × Inv d,
          (∀ s ∈ ls, splits d (σ s) (f s).1 (f s).2 = true) →
          (∀ s ∉ ls, f s = acc s) →
          P f = true)
  | [], acc, _ => by
    simp only [forallSplitsAux, List.not_mem_nil, IsEmpty.forall_iff, implies_true, not_false_eq_true,
      true_implies]
    constructor
    · intro h f hf; rw [show f = acc from funext hf]; exact h
    · intro h; exact h acc fun _ => rfl
  | s :: rest, acc, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [forallSplitsAux, List.all_eq_true]
    constructor
    · intro h f hf hrest
      have hs : f s ∈ validSplits d (σ s) := mem_validSplits.2 (hf s (List.mem_cons_self ..))
      have hih := (forallSplitsAux_eq_true σ P rest (fun t => if eqBitVec t s then f s else acc t)
        hnd.2).1 (h (f s) hs)
      refine hih f (fun t ht => hf t (List.mem_cons_of_mem s ht)) fun t ht => ?_
      by_cases hts : t = s
      · subst hts; simp [(eqBitVec_eq_true t t).2 rfl]
      · have hne : eqBitVec t s = false := Bool.eq_false_iff.2 fun h => hts ((eqBitVec_eq_true t s).1 h)
        simp only [hne, Bool.false_eq_true, ite_false]
        exact hrest t (by simp [hts, ht])
    · intro h uv huv
      refine (forallSplitsAux_eq_true σ P rest (fun t => if eqBitVec t s then uv else acc t)
        hnd.2).2 fun f hf hrest => ?_
      refine h f (fun t ht => ?_) (fun t ht => ?_)
      · rcases List.mem_cons.1 ht with rfl | ht
        · have : f t = uv := by simpa [(eqBitVec_eq_true t t).2 rfl] using hrest t hnd.1
          rw [this]; exact mem_validSplits.1 huv
        · exact hf t ht
      · have hts : t ≠ s := fun heq => ht (heq ▸ List.mem_cons_self ..)
        have htr : t ∉ rest := fun hr => ht (List.mem_cons_of_mem s hr)
        have hne : eqBitVec t s = false := Bool.eq_false_iff.2 fun h => hts ((eqBitVec_eq_true t s).1 h)
        simpa [hne] using hrest t htr

theorem forallSplits_eq_true {n d : ℕ} (σ : (Fin n → Bool) → Inv (d + 1))
    (P : ((Fin n → Bool) → Inv d × Inv d) → Bool) :
    forallSplits σ P = true ↔
      ∀ f : (Fin n → Bool) → Inv d × Inv d,
        (∀ s, splits d (σ s) (f s).1 (f s).2 = true) → P f = true := by
  rw [forallSplits, forallSplitsAux_eq_true σ P _ _ (nodup_allBitVecs n)]
  simp only [mem_allBitVecs, forall_true_left, not_true_eq_false, IsEmpty.forall_iff,
    implies_true]

/-- Evaluate a `boolAlgLang` bounded formula directly on the depth-`d` invariants of the `2^n`
constituents of its free variables. -/
def evalInv : {n : ℕ} → (d : ℕ) → boolAlgLang.BoundedFormula Empty n →
    ((Fin n → Bool) → Inv d) → Bool
  | _, _, .falsum, _ => false
  | n, _, .equal t₁ t₂, σ =>
    (allBitVecs n).all fun s =>
      (evalTerm t₁ s == evalTerm t₂ s) || match σ s with | .zero => true | _ => false
  | _, _, .rel r _, _ => Empty.elim r
  | _, d, .imp φ ψ, σ => !evalInv d φ σ || evalInv d ψ σ
  | _, 0, .all _, _ => false
  | n, d + 1, .all φ, σ =>
    forallSplits σ fun f =>
      evalInv d φ fun s' =>
        if s' (Fin.last n) then (f (Fin.init s')).1 else (f (Fin.init s')).2

theorem evalInv_iff (B : Type*) [BooleanAlgebra B] :
    ∀ {n : ℕ} (d : ℕ) (φ : boolAlgLang.BoundedFormula Empty n),
      depth φ ≤ d → ∀ xs : Fin n → B,
        evalInv d φ (fun s => inv B d (constituent xs s)) = true ↔ φ.Realize Empty.elim xs
  | _, _, .falsum, _, _ => by simp [evalInv, BoundedFormula.Realize]
  | _, d, .equal t₁ t₂, _, xs => by
    simp only [evalInv, List.all_eq_true, mem_allBitVecs, true_implies, Bool.or_eq_true,
      beq_iff_eq, BoundedFormula.Realize]
    rw [realize_term_eq_iff]
    constructor
    · intro h s hne
      rcases h s with heq | hz
      · exact absurd heq hne
      · cases hinv : inv B d (constituent xs s) with
        | zero => exact (inv_eq_zero_iff B).1 hinv
        | high => rw [hinv] at hz; simp at hz
        | mid _ _ _ _ => rw [hinv] at hz; simp at hz
    · intro h s
      by_cases heq : evalTerm t₁ s = evalTerm t₂ s
      · exact Or.inl heq
      · right
        rw [(inv_eq_zero_iff B).2 (h s heq)]
  | _, _, .rel r _, _, _ => Empty.elim r
  | _, d, .imp φ ψ, hd, xs => by
    simp only [depth, max_le_iff] at hd
    simp only [evalInv, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      evalInv_iff B d φ hd.1 xs, evalInv_iff B d ψ hd.2 xs, BoundedFormula.realize_imp]
    tauto
  | _, 0, .all φ, hd, _ => by simp [depth] at hd
  | n, d + 1, .all φ, hd, xs => by
    simp only [depth] at hd
    rw [evalInv, forallSplits_eq_true, BoundedFormula.realize_all]
    constructor
    · intro h y
      let f : (Fin n → Bool) → Inv d × Inv d := fun s =>
        (inv B d (constituent xs s ⊓ y), inv B d (constituent xs s \ y))
      have hf : ∀ s, splits d (inv B (d + 1) (constituent xs s)) (f s).1 (f s).2 = true :=
        fun s => (splits_iff B).2 ⟨constituent xs s ⊓ y, inf_le_left, rfl, by
          rw [sdiff_inf_self_left]⟩
      have hev := h f hf
      have hfn : (fun s' => if s' (Fin.last n) then (f (Fin.init s')).1 else (f (Fin.init s')).2) =
          (fun s' => inv B d (constituent (Fin.snoc xs y) s')) := by
        funext s'
        rw [constituent_snoc]
        cases s' (Fin.last n) <;> rfl
      rw [hfn] at hev
      exact (evalInv_iff B d φ (by omega) (Fin.snoc xs y)).1 hev
    · intro h f hf
      have hex : ∀ s : Fin n → Bool,
          ∃ a ≤ constituent xs s, inv B d a = (f s).1 ∧ inv B d (constituent xs s \ a) = (f s).2 :=
        fun s => (splits_iff B).1 (hf s)
      choose a ha_le ha1 ha2 using hex
      let y : B := Finset.univ.sup a
      have hy_inf : ∀ s : Fin n → Bool, constituent xs s ⊓ y = a s := by
        intro s
        have : constituent xs s ⊓ y = Finset.univ.sup fun t => constituent xs s ⊓ a t :=
          inf_finset_sup _ _ _
        rw [this]
        apply le_antisymm
        · refine Finset.sup_le fun t _ => ?_
          by_cases hst : s = t
          · subst hst; exact inf_le_right
          · rw [(constituent_disjoint xs hst).mono_right (ha_le t) |>.eq_bot]; exact bot_le
        · have hle : constituent xs s ⊓ a s ≤ Finset.univ.sup fun t => constituent xs s ⊓ a t :=
            Finset.le_sup (f := fun t => constituent xs s ⊓ a t) (Finset.mem_univ s)
          rwa [inf_eq_right.2 (ha_le s)] at hle
      have hfn : (fun s' => if s' (Fin.last n) then (f (Fin.init s')).1 else (f (Fin.init s')).2) =
          (fun s' => inv B d (constituent (Fin.snoc xs y) s')) := by
        funext s'
        rw [constituent_snoc]
        cases s' (Fin.last n)
        · simp only [Bool.false_eq_true, ite_false]
          rw [← ha2 (Fin.init s'), ← hy_inf (Fin.init s'), sdiff_inf_self_left]
        · simp only [ite_true]
          rw [hy_inf (Fin.init s'), ha1 (Fin.init s')]
      rw [hfn]
      exact (evalInv_iff B d φ (by omega) (Fin.snoc xs y)).2 (h y)

/-! ### Realizing every abstract invariant by a concrete Boolean algebra -/

section Models

/-! #### Products of Boolean algebras -/

theorem inIdeal_prod_iff {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (m : ℕ) (x : B₁ × B₂) :
    InIdeal (B₁ × B₂) m x ↔ InIdeal B₁ m x.1 ∧ InIdeal B₂ m x.2 := by
  induction m generalizing x with
  | zero =>
    simp only [inIdeal_zero_iff, Prod.ext_iff, Prod.fst_bot, Prod.snd_bot]
  | succ m ih =>
    have hat : ∀ y : B₁ × B₂, At (B₁ × B₂) m y ↔
        (At B₁ m y.1 ∧ InIdeal B₂ m y.2) ∨ (InIdeal B₁ m y.1 ∧ At B₂ m y.2) := by
      intro y
      simp only [At, ih]
      constructor
      · rintro ⟨hny, hsplit⟩
        have h12 := hsplit (y.1, ⊥) ⟨le_rfl, bot_le⟩
        have hsd : y \ (y.1, (⊥ : B₂)) = (⊥, y.2) := Prod.ext sdiff_self sdiff_bot
        rw [hsd] at h12
        simp only [ih, inIdeal_bot, and_true, true_and] at h12
        rcases h12 with hy1 | hy2
        · right
          refine ⟨hy1, fun h => hny ⟨hy1, h⟩, fun z hz => ?_⟩
          have h3 := hsplit (⊥, z) ⟨bot_le, hz⟩
          have hsd3 : y \ ((⊥ : B₁), z) = (y.1, y.2 \ z) := Prod.ext sdiff_bot rfl
          rw [hsd3] at h3
          simpa [ih, inIdeal_bot, hy1] using h3
        · left
          refine ⟨⟨fun h => hny ⟨h, hy2⟩, fun z hz => ?_⟩, hy2⟩
          have h3 := hsplit (z, ⊥) ⟨hz, bot_le⟩
          have hsd3 : y \ (z, (⊥ : B₂)) = (y.1 \ z, y.2) := Prod.ext rfl sdiff_bot
          rw [hsd3] at h3
          simpa [ih, inIdeal_bot, hy2] using h3
      · rintro (⟨⟨h1, h1s⟩, h2⟩ | ⟨h1, ⟨h2, h2s⟩⟩)
        · refine ⟨fun h => h1 h.1, fun z hz => ?_⟩
          rcases h1s z.1 hz.1 with ha | hb
          · exact Or.inl ⟨ha, inIdeal_mono_le hz.2 h2⟩
          · exact Or.inr ⟨hb, inIdeal_sdiff h2⟩
        · refine ⟨fun h => h2 h.2, fun z hz => ?_⟩
          rcases h2s z.2 hz.2 with ha | hb
          · exact Or.inl ⟨inIdeal_mono_le hz.1 h1, ha⟩
          · exact Or.inr ⟨inIdeal_sdiff h1, hb⟩
    have hal : ∀ y : B₁ × B₂, Al (B₁ × B₂) m y ↔ Al B₁ m y.1 ∧ Al B₂ m y.2 := by
      intro y
      constructor
      · intro h
        refine ⟨fun z hz hat1 => h (z, ⊥) ⟨hz, bot_le⟩ ((hat _).2 (Or.inl ⟨hat1, inIdeal_bot m⟩)),
          fun z hz hat2 => h (⊥, z) ⟨bot_le, hz⟩ ((hat _).2 (Or.inr ⟨inIdeal_bot m, hat2⟩))⟩
      · rintro ⟨h1, h2⟩ z hz hatz
        rcases (hat z).1 hatz with ⟨hat1, _⟩ | ⟨_, hat2⟩
        · exact h1 z.1 hz.1 hat1
        · exact h2 z.2 hz.2 hat2
    have hatc : ∀ y : B₁ × B₂, Atc (B₁ × B₂) m y ↔ Atc B₁ m y.1 ∧ Atc B₂ m y.2 := by
      intro y
      constructor
      · intro h
        refine ⟨fun z hz hnz => ?_, fun z hz hnz => ?_⟩
        · obtain ⟨p, hp, hpat⟩ := h (z, ⊥) ⟨hz, bot_le⟩ (by simp [ih, hnz])
          rcases (hat p).1 hpat with ⟨hp1, _⟩ | ⟨_, hp2⟩
          · exact ⟨p.1, hp.1, hp1⟩
          · exact absurd (le_bot_iff.1 hp.2 ▸ inIdeal_bot m) hp2.1
        · obtain ⟨p, hp, hpat⟩ := h (⊥, z) ⟨bot_le, hz⟩ (by simp [ih, hnz])
          rcases (hat p).1 hpat with ⟨hp1, _⟩ | ⟨_, hp2⟩
          · exact absurd (le_bot_iff.1 hp.1 ▸ inIdeal_bot m) hp1.1
          · exact ⟨p.2, hp.2, hp2⟩
      · rintro ⟨h1, h2⟩ z hz hnz
        rw [ih] at hnz
        by_cases hz1 : InIdeal B₁ m z.1
        · have hz2 : ¬ InIdeal B₂ m z.2 := fun h => hnz ⟨hz1, h⟩
          obtain ⟨p, hp, hpat⟩ := h2 z.2 hz.2 hz2
          exact ⟨(⊥, p), ⟨bot_le, hp⟩, (hat _).2 (Or.inr ⟨inIdeal_bot m, hpat⟩)⟩
        · obtain ⟨p, hp, hpat⟩ := h1 z.1 hz.1 hz1
          exact ⟨(p, ⊥), ⟨hp, bot_le⟩, (hat _).2 (Or.inl ⟨hpat, inIdeal_bot m⟩)⟩
    simp only [inIdeal_succ_iff, hatc, hal]
    constructor
    · rintro ⟨a, b, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hx⟩
      exact ⟨⟨a.1, b.1, ha1, hb1, congrArg Prod.fst hx⟩,
        ⟨a.2, b.2, ha2, hb2, congrArg Prod.snd hx⟩⟩
    · rintro ⟨⟨a1, b1, ha1, hb1, hx1⟩, ⟨a2, b2, ha2, hb2, hx2⟩⟩
      exact ⟨(a1, a2), (b1, b2), ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, Prod.ext hx1 hx2⟩

theorem at_prod_inl {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {m : ℕ} {x : B₁} (hx : At B₁ m x) : At (B₁ × B₂) m (x, ⊥) := by
  refine ⟨fun h => hx.1 ((inIdeal_prod_iff m _).1 h).1, fun y hy => ?_⟩
  have hy2 : y.2 = ⊥ := le_bot_iff.1 hy.2
  rcases hx.2 y.1 hy.1 with h1 | h2
  · exact Or.inl ((inIdeal_prod_iff m _).2 ⟨h1, hy2 ▸ inIdeal_bot m⟩)
  · exact Or.inr ((inIdeal_prod_iff m _).2 ⟨h2, by simp [inIdeal_bot]⟩)

theorem at_prod_inr {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {m : ℕ} {x : B₂} (hx : At B₂ m x) : At (B₁ × B₂) m (⊥, x) := by
  refine ⟨fun h => hx.1 ((inIdeal_prod_iff m _).1 h).2, fun y hy => ?_⟩
  have hy1 : y.1 = ⊥ := le_bot_iff.1 hy.1
  rcases hx.2 y.2 hy.2 with h1 | h2
  · exact Or.inl ((inIdeal_prod_iff m _).2 ⟨hy1 ▸ inIdeal_bot m, h1⟩)
  · exact Or.inr ((inIdeal_prod_iff m _).2 ⟨by simp [inIdeal_bot], h2⟩)

theorem hasAl_prod_iff {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (m : ℕ) (x : B₁ × B₂) :
    HasAl (B₁ × B₂) m x ↔ HasAl B₁ m x.1 ∨ HasAl B₂ m x.2 := by
  constructor
  · rintro ⟨w, hwx, hnw, hwal⟩
    rw [inIdeal_prod_iff] at hnw
    by_cases h1 : InIdeal B₁ m w.1
    · right
      have h2 : ¬ InIdeal B₂ m w.2 := fun h => hnw ⟨h1, h⟩
      refine ⟨w.2, hwx.2, h2, fun z hz hat => hwal (⊥, z) ⟨bot_le, hz⟩ (at_prod_inr hat)⟩
    · left
      refine ⟨w.1, hwx.1, h1, fun z hz hat => hwal (z, ⊥) ⟨hz, bot_le⟩ (at_prod_inl hat)⟩
  · rintro (⟨w, hwx, hnw, hwal⟩ | ⟨w, hwx, hnw, hwal⟩)
    · refine ⟨(w, ⊥), ⟨hwx, bot_le⟩, fun h => hnw ((inIdeal_prod_iff m _).1 h).1, fun z hz hat => ?_⟩
      have hz2 : z.2 = ⊥ := le_bot_iff.1 hz.2
      refine hwal z.1 hz.1 ⟨fun h => hat.1 ((inIdeal_prod_iff m _).2 ⟨h, hz2 ▸ inIdeal_bot m⟩),
        fun u hu => ?_⟩
      rcases hat.2 (u, ⊥) ⟨hu, bot_le⟩ with ha | hb
      · exact Or.inl ((inIdeal_prod_iff m _).1 ha).1
      · exact Or.inr ((inIdeal_prod_iff m _).1 hb).1
    · refine ⟨(⊥, w), ⟨bot_le, hwx⟩, fun h => hnw ((inIdeal_prod_iff m _).1 h).2, fun z hz hat => ?_⟩
      have hz1 : z.1 = ⊥ := le_bot_iff.1 hz.1
      refine hwal z.2 hz.2 ⟨fun h => hat.1 ((inIdeal_prod_iff m _).2 ⟨hz1 ▸ inIdeal_bot m, h⟩),
        fun u hu => ?_⟩
      rcases hat.2 (⊥, u) ⟨bot_le, hu⟩ with ha | hb
      · exact Or.inl ((inIdeal_prod_iff m _).1 ha).2
      · exact Or.inr ((inIdeal_prod_iff m _).1 hb).2

theorem hasAtoms_prod_iff {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (m k : ℕ) (x : B₁ × B₂) :
    HasAtoms (B₁ × B₂) m k x ↔
      ∃ k₁ k₂, k₁ + k₂ = k ∧ HasAtoms B₁ m k₁ x.1 ∧ HasAtoms B₂ m k₂ x.2 := by
  constructor
  · intro h
    obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ :=
      hasAtoms_split (a := ((x.1, (⊥ : B₂)) : B₁ × B₂)) (show ((x.1, ⊥) : B₁ × B₂) ≤ x from ⟨le_rfl, bot_le⟩) h
    have hsdx : x \ (x.1, (⊥ : B₂)) = (⊥, x.2) := Prod.ext sdiff_self sdiff_bot
    rw [hsdx] at hk₂
    refine ⟨k₁, k₂, hsum, ?_, ?_⟩
    · obtain ⟨f, hf, hpw⟩ := hk₁
      refine ⟨fun i => (f i).1, fun i => ?_, fun i j hij =>
        disjoint_iff.2 (congrArg Prod.fst (hpw hij).eq_bot)⟩
      have hf2 : (f i).2 = ⊥ := le_bot_iff.1 (hf i).1.2
      refine ⟨(hf i).1.1, fun h1 => (hf i).2.1 ((inIdeal_prod_iff m _).2 ⟨h1, hf2 ▸ inIdeal_bot m⟩),
        fun u hu => ?_⟩
      rcases (hf i).2.2 (u, ⊥) ⟨hu, bot_le⟩ with ha | hb
      · exact Or.inl ((inIdeal_prod_iff m _).1 ha).1
      · exact Or.inr ((inIdeal_prod_iff m _).1 hb).1
    · obtain ⟨f, hf, hpw⟩ := hk₂
      refine ⟨fun i => (f i).2, fun i => ?_, fun i j hij =>
        disjoint_iff.2 (congrArg Prod.snd (hpw hij).eq_bot)⟩
      have hf1 : (f i).1 = ⊥ := le_bot_iff.1 (hf i).1.1
      refine ⟨(hf i).1.2,
        fun h2 => (hf i).2.1 ((inIdeal_prod_iff m _).2 ⟨hf1 ▸ inIdeal_bot m, h2⟩), fun u hu => ?_⟩
      rcases (hf i).2.2 (⊥, u) ⟨bot_le, hu⟩ with ha | hb
      · exact Or.inl ((inIdeal_prod_iff m _).1 ha).2
      · exact Or.inr ((inIdeal_prod_iff m _).1 hb).2
  · rintro ⟨k₁, k₂, rfl, ⟨f₁, hf₁, hpw₁⟩, ⟨f₂, hf₂, hpw₂⟩⟩
    have h1 : HasAtoms (B₁ × B₂) m k₁ (x.1, ⊥) :=
      ⟨fun i => (f₁ i, ⊥), fun i => ⟨⟨(hf₁ i).1, bot_le⟩, at_prod_inl (hf₁ i).2⟩,
        fun i j hij => disjoint_iff.2 (Prod.ext (hpw₁ hij).eq_bot (bot_inf_eq ⊥))⟩
    have h2 : HasAtoms (B₁ × B₂) m k₂ (⊥, x.2) :=
      ⟨fun i => (⊥, f₂ i), fun i => ⟨⟨bot_le, (hf₂ i).1⟩, at_prod_inr (hf₂ i).2⟩,
        fun i j hij => disjoint_iff.2 (Prod.ext (bot_inf_eq ⊥) (hpw₂ hij).eq_bot)⟩
    have hadd := hasAtoms_add_of_disjoint
      (disjoint_iff.2 (Prod.ext (inf_bot_eq x.1) (bot_inf_eq x.2))) h1 h2
    have hsup : ((x.1, (⊥ : B₂)) ⊔ ((⊥ : B₁), x.2)) = x := Prod.ext (sup_bot_eq x.1) (bot_sup_eq x.2)
    rwa [hsup] at hadd

/-! #### Interval algebra of `ℚ` (a concrete atomless subalgebra of `Set ℚ`) -/

/-- A half-open interval `[a, b)` in `ℚ`, where `a : WithBot ℚ` and `b : WithTop ℚ`. -/
def ratInterval (a : WithBot ℚ) (b : WithTop ℚ) : Set ℚ :=
  {q : ℚ | a ≤ (q : WithBot ℚ) ∧ (q : WithTop ℚ) < b}

/-- Finite unions of half-open intervals in `ℚ`. -/
def IsIntSet (S : Set ℚ) : Prop :=
  ∃ l : List (WithBot ℚ × WithTop ℚ), S = ⋃ p ∈ l, ratInterval p.1 p.2

theorem isIntSet_empty : IsIntSet ∅ := ⟨[], by simp⟩

theorem isIntSet_univ : IsIntSet Set.univ :=
  ⟨[(⊥, ⊤)], by ext q; simp [ratInterval, WithTop.coe_lt_top]⟩

theorem isIntSet_union {S T : Set ℚ} (hS : IsIntSet S) (hT : IsIntSet T) : IsIntSet (S ∪ T) := by
  obtain ⟨l₁, rfl⟩ := hS
  obtain ⟨l₂, rfl⟩ := hT
  refine ⟨l₁ ++ l₂, ?_⟩
  ext q; simp [or_and_right, exists_or]

theorem isIntSet_inter_interval {a₁ a₂ : WithBot ℚ} {b₁ b₂ : WithTop ℚ} :
    ratInterval a₁ b₁ ∩ ratInterval a₂ b₂ = ratInterval (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
  ext q; simp only [Set.mem_inter_iff, ratInterval, Set.mem_setOf_eq, sup_le_iff, lt_inf_iff]
  tauto

theorem isIntSet_inter {S T : Set ℚ} (hS : IsIntSet S) (hT : IsIntSet T) : IsIntSet (S ∩ T) := by
  obtain ⟨l₁, rfl⟩ := hS
  obtain ⟨l₂, rfl⟩ := hT
  refine ⟨l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.1 ⊔ p₂.1, p₁.2 ⊓ p₂.2), ?_⟩
  ext q
  simp only [Set.mem_inter_iff, Set.mem_iUnion, List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨⟨a₁, b₁, h₁, hq₁⟩, ⟨a₂, b₂, h₂, hq₂⟩⟩
    refine ⟨a₁ ⊔ a₂, b₁ ⊓ b₂, ⟨a₁, b₁, h₁, a₂, b₂, h₂, rfl⟩, ?_⟩
    rw [← isIntSet_inter_interval]
    exact ⟨hq₁, hq₂⟩
  · rintro ⟨a, b, ⟨a₁, b₁, h₁, a₂, b₂, h₂, heq⟩, hq⟩
    cases heq
    rw [← isIntSet_inter_interval] at hq
    exact ⟨⟨a₁, b₁, h₁, hq.1⟩, ⟨a₂, b₂, h₂, hq.2⟩⟩

theorem isIntSet_compl_interval (a : WithBot ℚ) (b : WithTop ℚ) :
    IsIntSet (ratInterval a b)ᶜ := by
  have h1 : IsIntSet {q : ℚ | ¬ a ≤ (q : WithBot ℚ)} := by
    cases a with
    | bot =>
      have : {q : ℚ | ¬ (⊥ : WithBot ℚ) ≤ (q : WithBot ℚ)} = ∅ := by ext q; simp
      rw [this]; exact isIntSet_empty
    | coe r =>
      refine ⟨[(⊥, (r : WithTop ℚ))], ?_⟩
      ext q; simp [ratInterval, not_le]
  have h2 : IsIntSet {q : ℚ | ¬ (q : WithTop ℚ) < b} := by
    cases b with
    | top =>
      have : {q : ℚ | ¬ (q : WithTop ℚ) < ⊤} = ∅ := by ext q; simp [WithTop.coe_lt_top]
      rw [this]; exact isIntSet_empty
    | coe r =>
      refine ⟨[((r : WithBot ℚ), ⊤)], ?_⟩
      ext q; simp [ratInterval, WithTop.coe_lt_top, not_lt]
  have heq : (ratInterval a b)ᶜ = {q : ℚ | ¬ a ≤ (q : WithBot ℚ)} ∪ {q : ℚ | ¬ (q : WithTop ℚ) < b} := by
    ext q; simp only [Set.mem_compl_iff, ratInterval, Set.mem_ofPred_eq, Set.mem_union, not_and_or]
  rw [heq]
  exact isIntSet_union h1 h2

theorem isIntSet_compl {S : Set ℚ} (hS : IsIntSet S) : IsIntSet Sᶜ := by
  obtain ⟨l, rfl⟩ := hS
  induction l with
  | nil => simpa using isIntSet_univ
  | cons p l ih =>
    have : (⋃ x ∈ p :: l, ratInterval x.1 x.2)ᶜ =
        (ratInterval p.1 p.2)ᶜ ∩ (⋃ x ∈ l, ratInterval x.1 x.2)ᶜ := by
      ext q; simp [not_or]
    rw [this]
    exact isIntSet_inter (isIntSet_compl_interval p.1 p.2) ih

theorem isIntSet_nonempty_split {S : Set ℚ} (hS : IsIntSet S) (hne : S.Nonempty) :
    ∃ T : Set ℚ, IsIntSet T ∧ T ⊆ S ∧ T.Nonempty ∧ (S \ T).Nonempty := by
  obtain ⟨l, rfl⟩ := hS
  obtain ⟨q₀, hq₀⟩ := hne
  simp only [Set.mem_iUnion, exists_prop] at hq₀
  obtain ⟨⟨a, b⟩, hmem, ha, hb⟩ := hq₀
  have hsub : ratInterval a b ⊆ ⋃ p ∈ l, ratInterval p.1 p.2 := fun q hq =>
    Set.mem_iUnion.2 ⟨(a, b), Set.mem_iUnion.2 ⟨hmem, hq⟩⟩
  -- Pick `r : ℚ` with `q₀ < r` and `(r : WithTop ℚ) < b`
  have hr : ∃ r : ℚ, q₀ < r ∧ (r : WithTop ℚ) < b := by
    cases b with
    | top => exact ⟨q₀ + 1, by linarith, WithTop.coe_lt_top _⟩
    | coe b' =>
      have hqb : q₀ < b' := WithTop.coe_lt_coe.1 hb
      exact ⟨(q₀ + b') / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩
  obtain ⟨r, hqr, hrb⟩ := hr
  refine ⟨ratInterval a (r : WithTop ℚ), ⟨[(a, (r : WithTop ℚ))], by simp⟩, ?_,
    ⟨q₀, ha, WithTop.coe_lt_coe.2 hqr⟩, ⟨r, hsub ⟨ha.trans (WithBot.coe_le_coe.2 hqr.le), hrb⟩,
      fun h => lt_irrefl r (WithTop.coe_lt_coe.1 h.2)⟩⟩
  intro q ⟨hqa, hqr'⟩
  exact hsub ⟨hqa, hqr'.trans hrb⟩

theorem isIntSet_infinite {S : Set ℚ} (hS : IsIntSet S) (hne : S.Nonempty) : S.Infinite := by
  intro hfin
  obtain ⟨l, rfl⟩ := hS
  obtain ⟨q₀, hq₀⟩ := hne
  simp only [Set.mem_iUnion, exists_prop] at hq₀
  obtain ⟨⟨a, b⟩, hmem, ha, hb⟩ := hq₀
  have hsub : ratInterval a b ⊆ ⋃ p ∈ l, ratInterval p.1 p.2 := fun q hq =>
    Set.mem_iUnion.2 ⟨(a, b), Set.mem_iUnion.2 ⟨hmem, hq⟩⟩
  have hfin_I : (ratInterval a b).Finite := hfin.subset hsub
  have hr : ∃ r : ℚ, q₀ < r ∧ (r : WithTop ℚ) < b := by
    cases b with
    | top => exact ⟨q₀ + 1, by linarith, WithTop.coe_lt_top _⟩
    | coe b' =>
      have hqb : q₀ < b' := WithTop.coe_lt_coe.1 hb
      exact ⟨(q₀ + b') / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩
  obtain ⟨r, hqr, hrb⟩ := hr
  have hIoo : Set.Ioo q₀ r ⊆ ratInterval a b := fun q ⟨h1, h2⟩ =>
    ⟨ha.trans (WithBot.coe_le_coe.2 h1.le), (WithTop.coe_lt_coe.2 h2).trans hrb⟩
  exact (Set.Ioo_infinite hqr) (hfin_I.subset hIoo)

/-! #### Unified `Lift` construction -/

/-- A Boolean subalgebra of `Set α` whose every nonempty member is infinite. -/
structure InfSubalg (α : Type) where
  mem : Set α → Prop
  empty : mem ∅
  univ : mem Set.univ
  union : ∀ {S T}, mem S → mem T → mem (S ∪ T)
  compl : ∀ {S}, mem S → mem Sᶜ
  inf : ∀ {S}, mem S → S.Nonempty → S.Infinite

theorem InfSubalg.inter {α : Type} (𝒜 : InfSubalg α) {S T : Set α}
    (hS : 𝒜.mem S) (hT : 𝒜.mem T) : 𝒜.mem (S ∩ T) := by
  have : S ∩ T = (Sᶜ ∪ Tᶜ)ᶜ := by ext x; simp
  rw [this]; exact 𝒜.compl (𝒜.union (𝒜.compl hS) (𝒜.compl hT))

theorem trivInfSubalg_compl : ∀ {S : Set ℕ}, (S = ∅ ∨ S = Set.univ) → Sᶜ = ∅ ∨ Sᶜ = Set.univ := by
  rintro S (rfl | rfl)
  · right; exact Set.compl_empty
  · left; exact Set.compl_univ

/-- The two-element subalgebra `{∅, Set.univ}` of `Set ℕ`. -/
def trivInfSubalg : InfSubalg ℕ where
  mem S := S = ∅ ∨ S = Set.univ
  empty := Or.inl rfl
  univ := Or.inr rfl
  union := by rintro S T (rfl | rfl) (rfl | rfl) <;> simp
  compl := trivInfSubalg_compl
  inf := by
    rintro S (rfl | rfl) hne
    · exact absurd hne (by simp)
    · exact Set.infinite_univ

/-- The atomless interval subalgebra of `Set ℚ`. -/
def ratInfSubalg : InfSubalg ℚ where
  mem := IsIntSet
  empty := isIntSet_empty
  univ := isIntSet_univ
  union := isIntSet_union
  compl := isIntSet_compl
  inf := isIntSet_infinite

/-- Subalgebra of `α → B` of functions agreeing off a finite set with `if a ∈ S then ⊤ else ⊥` for
some `S ∈ 𝒜`. -/
def Lift (B : Type) [BooleanAlgebra B] {α : Type} (𝒜 : InfSubalg α) : Type :=
  { f : α → B // ∃ S, 𝒜.mem S ∧
      {a : α | f a ≠ @ite _ (a ∈ S) (Classical.propDecidable _) ⊤ ⊥}.Finite }

namespace Lift

variable {B : Type} [BooleanAlgebra B] {α : Type} {𝒜 : InfSubalg α}

@[ext] theorem ext {f g : Lift B 𝒜} (h : ∀ a, f.1 a = g.1 a) : f = g :=
  Subtype.ext (funext h)

noncomputable instance : BooleanAlgebra (Lift B 𝒜) where
  le f g := f.1 ≤ g.1
  lt f g := f.1 < g.1
  le_refl f := le_refl f.1
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup f g := ⟨f.1 ⊔ g.1, by
    classical
    obtain ⟨S₁, hS₁, hf₁⟩ := f.2
    obtain ⟨S₂, hS₂, hf₂⟩ := g.2
    refine ⟨S₁ ∪ S₂, 𝒜.union hS₁ hS₂, (hf₁.union hf₂).subset fun a ha => ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    apply ha
    simp only [Set.mem_setOf_eq, Pi.sup_apply, h.1, h.2, Set.mem_union]
    by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf f g := ⟨f.1 ⊓ g.1, by
    classical
    obtain ⟨S₁, hS₁, hf₁⟩ := f.2
    obtain ⟨S₂, hS₂, hf₂⟩ := g.2
    refine ⟨S₁ ∩ S₂, 𝒜.inter hS₁ hS₂, (hf₁.union hf₂).subset fun a ha => ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    apply ha
    simp only [Set.mem_setOf_eq, Pi.inf_apply, h.1, h.2, Set.mem_inter_iff]
    by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨⊤, Set.univ, 𝒜.univ, by simp⟩
  le_top _ := le_top
  bot := ⟨⊥, ∅, 𝒜.empty, by simp⟩
  bot_le _ := bot_le
  compl f := ⟨f.1ᶜ, by
    classical
    obtain ⟨S, hS, hf⟩ := f.2
    refine ⟨Sᶜ, 𝒜.compl hS, hf.subset fun a ha => ?_⟩
    by_contra h
    simp only [Set.mem_setOf_eq, not_not] at h
    apply ha
    simp only [Set.mem_setOf_eq, Pi.compl_apply, h, Set.mem_compl_iff]
    by_cases h1 : a ∈ S <;> simp [h1]⟩
  sdiff f g := ⟨f.1 \ g.1, by
    classical
    obtain ⟨S₁, hS₁, hf₁⟩ := f.2
    obtain ⟨S₂, hS₂, hf₂⟩ := g.2
    refine ⟨S₁ ∩ S₂ᶜ, 𝒜.inter hS₁ (𝒜.compl hS₂), (hf₁.union hf₂).subset fun a ha => ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    apply ha
    simp only [Set.mem_setOf_eq, Pi.sdiff_apply, h.1, h.2, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]⟩
  inf_compl_le_bot f := inf_compl_eq_bot.le
  top_le_sup_compl f := sup_compl_eq_top.ge
  sdiff_eq f g := Subtype.ext sdiff_eq

@[simp] theorem val_top (a : α) : ((⊤ : Lift B 𝒜).1 a) = ⊤ := rfl
@[simp] theorem val_bot (a : α) : ((⊥ : Lift B 𝒜).1 a) = ⊥ := rfl
@[simp] theorem val_sup (f g : Lift B 𝒜) (a : α) : (f ⊔ g).1 a = f.1 a ⊔ g.1 a := rfl
@[simp] theorem val_inf (f g : Lift B 𝒜) (a : α) : (f ⊓ g).1 a = f.1 a ⊓ g.1 a := rfl
@[simp] theorem val_sdiff (f g : Lift B 𝒜) (a : α) : (f \ g).1 a = f.1 a \ g.1 a := rfl

/-- A finitely supported function `α → B` belongs to `Lift B 𝒜`. -/
def ofFinSupp (g : α → B) (hg : {a | g a ≠ ⊥}.Finite) : Lift B 𝒜 :=
  ⟨g, ∅, 𝒜.empty, by simpa using hg⟩

/-- Indicator of a single coordinate `a₀` with value `x : B`. -/
noncomputable def single (a₀ : α) (x : B) : Lift B 𝒜 := by
  classical
  exact ofFinSupp (fun a => if a = a₀ then x else ⊥)
    ((Set.finite_singleton a₀).subset fun a ha => by
      simp only [Set.mem_ofPred_eq] at ha
      by_contra hne
      have hne' : a ≠ a₀ := hne
      simp [hne'] at ha)

/-- Indicator of a set `S ∈ 𝒜`. -/
noncomputable def indicator (S : Set α) (hS : 𝒜.mem S) : Lift B 𝒜 := by
  classical
  exact ⟨fun a => if a ∈ S then ⊤ else ⊥, S, hS, by simp⟩

/-- If `f ∈ Lift B 𝒜` never takes the value `⊤`, then `f` has finite support. -/
theorem finSupp_of_ne_top (f : Lift B 𝒜) (h : ∀ a, f.1 a ≠ ⊤) : {a | f.1 a ≠ ⊥}.Finite := by
  obtain ⟨S, hS, hfin⟩ := f.2
  have hSe : S = ∅ := by
    by_contra hne
    have hinf := 𝒜.inf hS (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨a, haS, haf⟩ := (hinf.diff hfin).nonempty
    simp only [Set.mem_setOf_eq, not_not, haS, ite_true] at haf
    exact h a haf
  subst hSe
  simpa using hfin

/-- For `k ≤ m`, if `⊤_B ∉ I_k(B)` for all `k < m` and `⊤_B ∈ I_m(B)` with both `HasAtoms B (m-1) 1 ⊤`
and `HasAl B (m-1) ⊤`, we characterize `InIdeal (Lift B 𝒜) k f`! -/
theorem inIdeal_lt {m : ℕ} (hntop : ∀ k < m, ¬ InIdeal B k (⊤ : B)) :
    ∀ k ≤ m, ∀ f : Lift B 𝒜,
      (k < m → (InIdeal (Lift B 𝒜) k f ↔ ∀ a, InIdeal B k (f.1 a))) := by
  intro k _
  induction k with
  | zero =>
    intro f _
    simp only [inIdeal_zero_iff]
    exact ⟨fun h a => congrFun (congrArg Subtype.val h) a, fun h => ext h⟩
  | succ k ih =>
    intro f hklt
    have ih' : ∀ g : Lift B 𝒜, InIdeal (Lift B 𝒜) k g ↔ ∀ a, InIdeal B k (g.1 a) :=
      fun g => ih (by omega) g (by omega)
    have hat : ∀ g : Lift B 𝒜, At (Lift B 𝒜) k g ↔
        ∃ a₀, At B k (g.1 a₀) ∧ ∀ a ≠ a₀, InIdeal B k (g.1 a) := by
      intro g
      simp only [At, ih']
      constructor
      · rintro ⟨hng, hsp⟩
        push Not at hng
        obtain ⟨a₀, ha₀⟩ := hng
        refine ⟨a₀, ⟨ha₀, fun y hy => ?_⟩, fun a hne => ?_⟩
        · have hs := hsp (single a₀ y) (fun a => by
            by_cases h : a = a₀
            · subst h; simpa [single, ofFinSupp] using hy
            · simp [single, ofFinSupp, h])
          rcases hs with h1 | h2
          · left; simpa [single, ofFinSupp] using h1 a₀
          · right; have h2' := h2 a₀; rw [val_sdiff] at h2'; simpa [single, ofFinSupp] using h2'
        · have hs := hsp (single a₀ (g.1 a₀)) (fun a' => by
            by_cases h : a' = a₀
            · subst h; simp [single, ofFinSupp]
            · simp [single, ofFinSupp, h])
          rcases hs with h1 | h2
          · exact absurd (by simpa [single, ofFinSupp] using h1 a₀) ha₀
          · have h2' := h2 a; rw [val_sdiff] at h2'; simpa [single, ofFinSupp, hne] using h2'
      · rintro ⟨a₀, ha₀, hrest⟩
        refine ⟨fun hall => ha₀.1 (hall a₀), fun y hy => ?_⟩
        rcases ha₀.2 (y.1 a₀) (hy a₀) with h1 | h2
        · left; intro a
          by_cases h : a = a₀
          · subst h; exact h1
          · exact inIdeal_mono_le (hy a) (hrest a h)
        · right; intro a
          by_cases h : a = a₀
          · subst h; exact h2
          · exact inIdeal_sdiff (hrest a h)
    have hal : ∀ g : Lift B 𝒜, Al (Lift B 𝒜) k g ↔ ∀ a, Al B k (g.1 a) := by
      intro g
      constructor
      · intro h a y hy haty
        exact h (single a y) (fun a' => by
          by_cases he : a' = a
          · subst he; simpa [single, ofFinSupp] using hy
          · simp [single, ofFinSupp, he])
          ((hat _).2 ⟨a, by simpa [single, ofFinSupp] using haty,
            fun a' hne => by simp [single, ofFinSupp, hne, inIdeal_bot]⟩)
      · intro h y hy haty
        obtain ⟨a₀, ha₀, -⟩ := (hat y).1 haty
        exact h a₀ (y.1 a₀) (hy a₀) ha₀
    have hatc : ∀ g : Lift B 𝒜, Atc (Lift B 𝒜) k g ↔ ∀ a, Atc B k (g.1 a) := by
      intro g
      constructor
      · intro h a y hy hny
        obtain ⟨p, hp, hpat⟩ := h (single a y) (fun a' => by
          by_cases he : a' = a
          · subst he; simpa [single, ofFinSupp] using hy
          · simp [single, ofFinSupp, he])
          (by rw [ih']; push Not; exact ⟨a, by simpa [single, ofFinSupp] using hny⟩)
        obtain ⟨a₀, ha₀, -⟩ := (hat p).1 hpat
        have haeq : a₀ = a := by
          by_contra hne
          have hp0 : p.1 a₀ = ⊥ := le_bot_iff.1 (by simpa [single, ofFinSupp, hne] using hp a₀)
          exact ha₀.1 (by rw [hp0]; exact inIdeal_bot k)
        subst haeq
        exact ⟨p.1 a₀, by simpa [single, ofFinSupp] using hp a₀, ha₀⟩
      · intro h y hy hny
        rw [ih'] at hny; push Not at hny
        obtain ⟨a₀, ha₀⟩ := hny
        obtain ⟨p, hp, hpat⟩ := h a₀ (y.1 a₀) (hy a₀) ha₀
        refine ⟨single a₀ p, fun a => ?_, (hat _).2 ⟨a₀, by simpa [single, ofFinSupp] using hpat,
          fun a hne => by simp [single, ofFinSupp, hne, inIdeal_bot]⟩⟩
        by_cases he : a = a₀
        · subst he; simpa [single, ofFinSupp] using hp
        · simp [single, ofFinSupp, he]
    simp only [inIdeal_succ_iff, hatc, hal]
    constructor
    · rintro ⟨g, h, hg, hh, hf⟩ a
      exact ⟨g.1 a, h.1 a, hg a, hh a, congrFun (congrArg Subtype.val hf) a⟩
    · intro hall
      have hne_top : ∀ a, f.1 a ≠ ⊤ := fun a heq => hntop (k + 1) hklt (heq ▸ hall a)
      have hfin : {a | f.1 a ≠ ⊥}.Finite := finSupp_of_ne_top f hne_top
      classical
      have hdec : ∀ a, ∃ g h : B, Atc B k g ∧ Al B k h ∧ f.1 a = g ⊔ h ∧
          (f.1 a = ⊥ → g = ⊥ ∧ h = ⊥) := fun a => by
        by_cases h0 : f.1 a = ⊥
        · exact ⟨⊥, ⊥, atc_of_inIdeal (inIdeal_bot k), al_of_inIdeal (inIdeal_bot k), by simp [h0],
            fun _ => ⟨rfl, rfl⟩⟩
        · obtain ⟨g, h, hg, hh, heq⟩ := hall a
          exact ⟨g, h, hg, hh, heq, fun h' => absurd h' h0⟩
      choose g h hg hh hgh h0 using hdec
      refine ⟨ofFinSupp g (hfin.subset fun a ha => fun hf0 => ha (h0 a hf0).1),
        ofFinSupp h (hfin.subset fun a ha => fun hf0 => ha (h0 a hf0).2),
        hg, hh, ext hgh⟩

/-- At level `m + 1`: if `⊤_B ∈ I_{m+1}(B)`, `HasAtoms B m 1 ⊤_B`, `HasAl B m ⊤_B`, and
`∀ k ≤ m, ¬ InIdeal B k ⊤_B`, then `InIdeal (Lift B 𝒜) (m + 1) f ↔ {a | f.1 a ≠ ⊥}.Finite`! -/
theorem inIdeal_top_level {m : ℕ} (htop : InIdeal B (m + 1) (⊤ : B))
    (hntop : ∀ k ≤ m, ¬ InIdeal B k (⊤ : B))
    (hatoms : HasAtoms B m 1 (⊤ : B)) (hal : HasAl B m (⊤ : B)) (f : Lift B 𝒜) :
    InIdeal (Lift B 𝒜) (m + 1) f ↔ {a | f.1 a ≠ ⊥}.Finite := by
  have ih' : ∀ g : Lift B 𝒜, InIdeal (Lift B 𝒜) m g ↔ ∀ a, InIdeal B m (g.1 a) :=
    fun g => inIdeal_lt (m := m + 1) (fun k hk => hntop k (by omega)) m (Nat.le_succ m) g (Nat.lt_succ_self m)
  have hat : ∀ g : Lift B 𝒜, At (Lift B 𝒜) m g ↔
      ∃ a₀, At B m (g.1 a₀) ∧ ∀ a ≠ a₀, InIdeal B m (g.1 a) := by
    intro g
    simp only [At, ih']
    constructor
    · rintro ⟨hng, hsp⟩
      push Not at hng
      obtain ⟨a₀, ha₀⟩ := hng
      refine ⟨a₀, ⟨ha₀, fun y hy => ?_⟩, fun a hne => ?_⟩
      · have hs := hsp (single a₀ y) (fun a => by
          by_cases h : a = a₀
          · subst h; simpa [single, ofFinSupp] using hy
          · simp [single, ofFinSupp, h])
        rcases hs with h1 | h2
        · left; simpa [single, ofFinSupp] using h1 a₀
        · right; have h2' := h2 a₀; rw [val_sdiff] at h2'; simpa [single, ofFinSupp] using h2'
      · have hs := hsp (single a₀ (g.1 a₀)) (fun a' => by
          by_cases h : a' = a₀
          · subst h; simp [single, ofFinSupp]
          · simp [single, ofFinSupp, h])
        rcases hs with h1 | h2
        · exact absurd (by simpa [single, ofFinSupp] using h1 a₀) ha₀
        · have h2' := h2 a; rw [val_sdiff] at h2'; simpa [single, ofFinSupp, hne] using h2'
    · rintro ⟨a₀, ha₀, hrest⟩
      refine ⟨fun hall => ha₀.1 (hall a₀), fun y hy => ?_⟩
      rcases ha₀.2 (y.1 a₀) (hy a₀) with h1 | h2
      · left; intro a
        by_cases h : a = a₀
        · subst h; exact h1
        · exact inIdeal_mono_le (hy a) (hrest a h)
      · right; intro a
        by_cases h : a = a₀
        · subst h; exact h2
        · exact inIdeal_sdiff (hrest a h)
  have hal_iff : ∀ g : Lift B 𝒜, Al (Lift B 𝒜) m g ↔ ∀ a, Al B m (g.1 a) := by
    intro g
    constructor
    · intro h a y hy haty
      exact h (single a y) (fun a' => by
        by_cases he : a' = a
        · subst he; simpa [single, ofFinSupp] using hy
        · simp [single, ofFinSupp, he])
        ((hat _).2 ⟨a, by simpa [single, ofFinSupp] using haty,
          fun a' hne => by simp [single, ofFinSupp, hne, inIdeal_bot]⟩)
    · intro h y hy haty
      obtain ⟨a₀, ha₀, -⟩ := (hat y).1 haty
      exact h a₀ (y.1 a₀) (hy a₀) ha₀
  have hatc_iff : ∀ g : Lift B 𝒜, Atc (Lift B 𝒜) m g ↔ ∀ a, Atc B m (g.1 a) := by
    intro g
    constructor
    · intro h a y hy hny
      obtain ⟨p, hp, hpat⟩ := h (single a y) (fun a' => by
        by_cases he : a' = a
        · subst he; simpa [single, ofFinSupp] using hy
        · simp [single, ofFinSupp, he])
        (by rw [ih']; push Not; exact ⟨a, by simpa [single, ofFinSupp] using hny⟩)
      obtain ⟨a₀, ha₀, -⟩ := (hat p).1 hpat
      have haeq : a₀ = a := by
        by_contra hne
        have hp0 : p.1 a₀ = ⊥ := le_bot_iff.1 (by simpa [single, ofFinSupp, hne] using hp a₀)
        exact ha₀.1 (by rw [hp0]; exact inIdeal_bot m)
      subst haeq
      exact ⟨p.1 a₀, by simpa [single, ofFinSupp] using hp a₀, ha₀⟩
    · intro h y hy hny
      rw [ih'] at hny; push Not at hny
      obtain ⟨a₀, ha₀⟩ := hny
      obtain ⟨p, hp, hpat⟩ := h a₀ (y.1 a₀) (hy a₀) ha₀
      refine ⟨single a₀ p, fun a => ?_, (hat _).2 ⟨a₀, by simpa [single, ofFinSupp] using hpat,
        fun a hne => by simp [single, ofFinSupp, hne, inIdeal_bot]⟩⟩
      by_cases he : a = a₀
      · subst he; simpa [single, ofFinSupp] using hp
      · simp [single, ofFinSupp, he]
  simp only [inIdeal_succ_iff, hatc_iff, hal_iff]
  constructor
  · rintro ⟨g, h, hg, hh, rfl⟩
    have hg_fin : {a | g.1 a ≠ ⊥}.Finite := finSupp_of_ne_top g fun a heq => by
      obtain ⟨w, -, hnw, hwal⟩ := hal
      obtain ⟨p, hp, hpat⟩ := hg a w (by rw [heq]; exact le_top) hnw
      exact hwal p hp hpat
    have hh_fin : {a | h.1 a ≠ ⊥}.Finite := finSupp_of_ne_top h fun a heq => by
      obtain ⟨k, hk, -⟩ := hatoms
      exact hh a (k 0) (by rw [heq]; exact le_top) (hk 0).2
    exact (hg_fin.union hh_fin).subset fun a ha => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      apply ha
      simp only [val_sup, hnot.1, hnot.2, bot_sup_eq]
  · intro hfin
    classical
    have hdec : ∀ a, ∃ g h : B, Atc B m g ∧ Al B m h ∧ f.1 a = g ⊔ h ∧
        (f.1 a = ⊥ → g = ⊥ ∧ h = ⊥) := fun a => by
      by_cases h0 : f.1 a = ⊥
      · exact ⟨⊥, ⊥, atc_of_inIdeal (inIdeal_bot m), al_of_inIdeal (inIdeal_bot m), by simp [h0],
          fun _ => ⟨rfl, rfl⟩⟩
      · obtain ⟨g, h, hg, hh, heq⟩ := inIdeal_mono_le (le_top : f.1 a ≤ ⊤) htop
        exact ⟨g, h, hg, hh, heq, fun h' => absurd h' h0⟩
    choose g h hg hh hgh h0 using hdec
    exact ⟨ofFinSupp g (hfin.subset fun a ha => fun hf0 => ha (h0 a hf0).1),
      ofFinSupp h (hfin.subset fun a ha => fun hf0 => ha (h0 a hf0).2),
      hg, hh, ext hgh⟩

end Lift

/-! #### Inductive family `A_m` (invariant `(m, 1, false)`) and `E_m` (invariant `(m, 0, true)`) -/

/-- The standard Boolean algebra of rank `m` with 1 atom and no atomless part (`A_m`), and the
standard atomless Boolean algebra of rank `m` (`E_m`), packaged with their BooleanAlgebra
instances. -/
structure BA where
  carrier : Type
  inst : BooleanAlgebra carrier

attribute [instance] BA.inst

/-- The concrete Boolean algebra of finite unions of half-open intervals in `ℚ`. -/
def RatAlg : BA where
  carrier := { S : Set ℚ // IsIntSet S }
  inst := {
    le := fun S T => S.1 ⊆ T.1
    lt := fun S T => S.1 ⊂ T.1
    le_refl := fun _ => Set.Subset.rfl
    le_trans := fun _ _ _ => Set.Subset.trans
    lt_iff_le_not_ge := fun _ _ => Set.ssubset_iff_subset_ne.trans (by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Set.Subset.antisymm h1 h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (h ▸ Set.Subset.rfl)⟩)
    le_antisymm := fun _ _ h1 h2 => Subtype.ext (Set.Subset.antisymm h1 h2)
    sup := fun S T => ⟨S.1 ∪ T.1, isIntSet_union S.2 T.2⟩
    le_sup_left := fun _ _ => Set.subset_union_left
    le_sup_right := fun _ _ => Set.subset_union_right
    sup_le := fun _ _ _ => Set.union_subset
    inf := fun S T => ⟨S.1 ∩ T.1, isIntSet_inter S.2 T.2⟩
    inf_le_left := fun _ _ => Set.inter_subset_left
    inf_le_right := fun _ _ => Set.inter_subset_right
    le_inf := fun _ _ _ => Set.subset_inter
    le_sup_inf := fun S T U => by
      change (S.1 ∪ T.1) ∩ (S.1 ∪ U.1) ⊆ S.1 ∪ (T.1 ∩ U.1)
      intro x ⟨h1, h2⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩
    top := ⟨Set.univ, isIntSet_univ⟩
    le_top := fun _ => Set.subset_univ _
    bot := ⟨∅, isIntSet_empty⟩
    bot_le := fun _ => Set.empty_subset _
    compl := fun S => ⟨S.1ᶜ, isIntSet_compl S.2⟩
    sdiff := fun S T => ⟨S.1 \ T.1, isIntSet_inter S.2 (isIntSet_compl T.2)⟩
    inf_compl_le_bot := fun S => by change S.1 ∩ S.1ᶜ ⊆ ∅; simp
    top_le_sup_compl := fun S => by change Set.univ ⊆ S.1 ∪ S.1ᶜ; simp
    sdiff_eq := fun S T => Subtype.ext (Set.diff_eq S.1 T.1)
  }

/-- `pairBA m` is `(A_m, E_m)` where `A_m` has `(m, 1, false)` and `E_m` has `(m, 0, true)`. -/
@[reducible] noncomputable def pairBA : ℕ → BA × BA
  | 0 => (⟨Bool, inferInstance⟩, RatAlg)
  | m + 1 =>
    let P : BA := ⟨(pairBA m).1.carrier × (pairBA m).2.carrier, inferInstance⟩
    (⟨Lift P.carrier trivInfSubalg, inferInstance⟩,
     ⟨Lift P.carrier ratInfSubalg, inferInstance⟩)

theorem pairBA_spec (m : ℕ) :
    (InIdeal (pairBA m).1.carrier (m + 1) ⊤ ∧
      At (pairBA m).1.carrier m ⊤ ∧
      ¬ HasAtoms (pairBA m).1.carrier m 2 ⊤ ∧
      ¬ HasAl (pairBA m).1.carrier m ⊤) ∧
    (InIdeal (pairBA m).2.carrier (m + 1) ⊤ ∧
      ¬ InIdeal (pairBA m).2.carrier m ⊤ ∧
      Al (pairBA m).2.carrier m ⊤) := by
  induction m with
  | zero =>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · refine ⟨⊤, ⊥, fun y hy hny => ⟨y, le_rfl, hny, fun z hz => ?_⟩,
        al_of_inIdeal (inIdeal_bot 0), by simp⟩
      cases y <;> cases z <;> simp_all [inIdeal_zero_iff]
    · refine ⟨by simp [inIdeal_zero_iff], fun y _ => ?_⟩
      cases y <;> simp [inIdeal_zero_iff]
    · rintro ⟨f, hf, hpw⟩
      have h0 : f 0 = true := by
        cases h : f 0
        · exact absurd (by simpa [h] using (inIdeal_zero_iff (⊥ : Bool)).2 rfl) (hf 0).2.1
        · rfl
      have h1 : f 1 = true := by
        cases h : f 1
        · exact absurd (by simpa [h] using (inIdeal_zero_iff (⊥ : Bool)).2 rfl) (hf 1).2.1
        · rfl
      have hd := (hpw (by decide : (0 : Fin 2) ≠ 1)).eq_bot
      rw [h0, h1] at hd; simp at hd
    · rintro ⟨w, -, hnw, hwal⟩
      have hwt : w = true := by cases w <;> simp_all [inIdeal_zero_iff]
      subst hwt
      exact hwal true le_rfl ⟨by simp [inIdeal_zero_iff], fun y _ => by cases y <;> simp [inIdeal_zero_iff]⟩
    · refine ⟨⊥, ⊤, atc_of_inIdeal (inIdeal_bot 0), fun y _ hat => ?_, by simp⟩
      have hne : y.1.Nonempty := Set.nonempty_iff_ne_empty.2 fun h =>
        hat.1 ((inIdeal_zero_iff y).2 (Subtype.ext h))
      obtain ⟨T, hT, hTS, hTne, hSne⟩ := isIntSet_nonempty_split y.2 hne
      rcases hat.2 ⟨T, hT⟩ hTS with h1 | h2
      · exact hTne.ne_empty (congrArg Subtype.val h1)
      · exact hSne.ne_empty (congrArg Subtype.val h2)
    · intro h
      have h' : (Set.univ : Set ℚ) = ∅ := congrArg Subtype.val h
      exact Set.univ_nonempty.ne_empty h'
    · intro y _ hat
      have hne : y.1.Nonempty := Set.nonempty_iff_ne_empty.2 fun h =>
        hat.1 ((inIdeal_zero_iff y).2 (Subtype.ext h))
      obtain ⟨T, hT, hTS, hTne, hSne⟩ := isIntSet_nonempty_split y.2 hne
      rcases hat.2 ⟨T, hT⟩ hTS with h1 | h2
      · exact hTne.ne_empty (congrArg Subtype.val h1)
      · exact hSne.ne_empty (congrArg Subtype.val h2)
  | succ m ih =>
    obtain ⟨⟨hA1, hAat, -, -⟩, ⟨hE1, hE2, hEal⟩⟩ := ih
    let B := (pairBA m).1.carrier × (pairBA m).2.carrier
    have hBtop : InIdeal B (m + 1) ⊤ := (inIdeal_prod_iff (m + 1) (⊤, ⊤)).2 ⟨hA1, hE1⟩
    have hBntop : ∀ k ≤ m, ¬ InIdeal B k ⊤ := fun k hk h =>
      hAat.1 (inIdeal_mono hk ((inIdeal_prod_iff k (⊤, ⊤)).1 h).1)
    have hBatoms : HasAtoms B m 1 ⊤ :=
      (hasAtoms_prod_iff m 1 (⊤, ⊤)).2 ⟨1, 0, rfl,
        ⟨fun _ => ⊤, fun _ => ⟨le_rfl, hAat⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩,
        hasAtoms_zero m ⊤⟩
    have hBal : HasAl B m ⊤ :=
      (hasAl_prod_iff m (⊤, ⊤)).2 (Or.inr ⟨⊤, le_rfl, hE2, hEal⟩)
    have hA_ideal : ∀ f : Lift B trivInfSubalg,
        InIdeal (Lift B trivInfSubalg) (m + 1) f ↔ {a | f.1 a ≠ ⊥}.Finite :=
      Lift.inIdeal_top_level hBtop hBntop hBatoms hBal
    have hE_ideal : ∀ f : Lift B ratInfSubalg,
        InIdeal (Lift B ratInfSubalg) (m + 1) f ↔ {a | f.1 a ≠ ⊥}.Finite :=
      Lift.inIdeal_top_level hBtop hBntop hBatoms hBal
    have hBne : (⊤ : B) ≠ ⊥ := fun h => hBntop 0 (Nat.zero_le m) (h ▸ inIdeal_bot 0)
    have hA_at : At (Lift B trivInfSubalg) (m + 1) ⊤ := by
      refine ⟨fun h => ?_, fun y _ => ?_⟩
      · have hfin := (hA_ideal ⊤).1 h
        have : {a : ℕ | (⊤ : Lift B trivInfSubalg).1 a ≠ ⊥} = Set.univ := by ext a; simp [hBne]
        rw [this] at hfin
        exact Set.infinite_univ hfin
      · obtain ⟨S, hS, hfin⟩ := y.2
        rcases hS with rfl | rfl
        · left; rw [hA_ideal]; simpa using hfin
        · right; rw [hA_ideal]
          exact hfin.subset fun a ha => by
            intro heq; apply ha
            simp only [Set.mem_ofPred_eq, Lift.val_sdiff, Lift.val_top, not_not]
            simp only [Set.mem_univ, ite_true] at heq
            rw [heq, sdiff_self]
    have hE_ntop : ¬ InIdeal (Lift B ratInfSubalg) (m + 1) ⊤ := by
      intro h
      have hfin := (hE_ideal ⊤).1 h
      have : {a : ℚ | (⊤ : Lift B ratInfSubalg).1 a ≠ ⊥} = Set.univ := by ext a; simp [hBne]
      rw [this] at hfin
      exact ratInfSubalg.inf isIntSet_univ Set.univ_nonempty hfin
    have hE_al : Al (Lift B ratInfSubalg) (m + 1) ⊤ := by
      classical
      intro y _ hat
      have hinf : {a | y.1 a ≠ ⊥}.Infinite := fun hfin => hat.1 ((hE_ideal y).2 hfin)
      obtain ⟨S, hS, hfin⟩ := y.2
      have hSne : S.Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        subst he
        exact hinf (by simpa using hfin)
      obtain ⟨T, hT, hTS, hTne, hSne'⟩ := isIntSet_nonempty_split hS hSne
      let z : Lift B ratInfSubalg := y ⊓ Lift.indicator T hT
      have hzy : z ≤ y := inf_le_left
      rcases hat.2 z hzy with h1 | h2
      · have hzfin := (hE_ideal z).1 h1
        have hTinf := isIntSet_infinite hT hTne
        obtain ⟨a, haT, haf⟩ := (hTinf.sdiff (hfin.union hzfin)).nonempty
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at haf
        have hy_top : y.1 a = ⊤ := by simpa [hTS haT] using haf.1
        have hz_bot : y.1 a ⊓ (Lift.indicator (B := B) (𝒜 := ratInfSubalg) T hT).1 a = ⊥ := haf.2
        have hind : (Lift.indicator (B := B) (𝒜 := ratInfSubalg) T hT).1 a = (⊤ : B) := by
          simp [Lift.indicator, haT]
        rw [hy_top, hind, inf_top_eq] at hz_bot
        exact hBne hz_bot
      · have hsfin := (hE_ideal (y \ z)).1 h2
        have hSTinf := isIntSet_infinite (isIntSet_inter hS (isIntSet_compl hT))
          (by simpa [Set.sdiff_eq] using hSne')
        obtain ⟨a, ⟨haS, haT⟩, haf⟩ := (hSTinf.sdiff (hfin.union hsfin)).nonempty
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at haf
        have hy_top : y.1 a = ⊤ := by simpa [haS] using haf.1
        have hs_bot :
            y.1 a \ (y.1 a ⊓ (Lift.indicator (B := B) (𝒜 := ratInfSubalg) T hT).1 a) = ⊥ := haf.2
        have hind : (Lift.indicator (B := B) (𝒜 := ratInfSubalg) T hT).1 a = (⊥ : B) := by
          simp [Lift.indicator, (Set.mem_compl_iff T a).1 haT]
        rw [hy_top, hind, inf_bot_eq, sdiff_bot] at hs_bot
        exact hBne hs_bot
    refine ⟨⟨?_, hA_at, ?_, ?_⟩, ⟨?_, hE_ntop, hE_al⟩⟩
    · exact ⟨⊤, ⊥, fun y _ hny => ⟨y, le_rfl, at_mono_le hA_at le_top hny⟩,
        al_of_inIdeal (inIdeal_bot _), by simp⟩
    · rintro ⟨f, hf, hpw⟩
      rcases hA_at.2 (f 0) le_top with h0 | h0'
      · exact (hf 0).2.1 h0
      · have h1le : f 1 ≤ ⊤ \ f 0 := le_sdiff.2 ⟨le_top, hpw (by decide : (1 : Fin 2) ≠ 0)⟩
        exact (hf 1).2.1 (inIdeal_mono_le h1le h0')
    · rintro ⟨w, -, hnw, hwal⟩
      exact hwal w le_rfl (at_mono_le hA_at le_top hnw)
    · exact ⟨⊥, ⊤, atc_of_inIdeal (inIdeal_bot _), hE_al, by simp⟩

/-- `n`-fold product of a Boolean algebra `B` (as `A × (A × … × PUnit)`). -/
@[reducible] def powBA (B : BA) : ℕ → BA
  | 0 => ⟨PUnit, inferInstance⟩
  | n + 1 => ⟨B.carrier × (powBA B n).carrier, inferInstance⟩

theorem powBA_spec (m n : ℕ) :
    InIdeal (powBA (pairBA m).1 n).carrier (m + 1) ⊤ ∧
    HasAtoms (powBA (pairBA m).1 n).carrier m n ⊤ ∧
    ¬ HasAtoms (powBA (pairBA m).1 n).carrier m (n + 1) ⊤ ∧
    ¬ HasAl (powBA (pairBA m).1 n).carrier m ⊤ := by
  obtain ⟨⟨hA1, hAat, hAno2, hAnoAl⟩, -⟩ := pairBA_spec m
  induction n with
  | zero =>
    refine ⟨inIdeal_bot _, hasAtoms_zero m ⊤, ?_, ?_⟩
    · rintro ⟨f, hf, -⟩
      exact (hf 0).2.1 (by rw [Subsingleton.elim (f 0) ⊥]; exact inIdeal_bot m)
    · rintro ⟨w, -, hnw, -⟩
      exact hnw (by rw [Subsingleton.elim w ⊥]; exact inIdeal_bot m)
  | succ n ih =>
    obtain ⟨h1, hhas, hno, hnoal⟩ := ih
    refine ⟨(inIdeal_prod_iff (m + 1) (⊤, ⊤)).2 ⟨hA1, h1⟩, ?_, ?_, ?_⟩
    · rw [hasAtoms_prod_iff]
      exact ⟨1, n, by omega,
        ⟨fun _ => ⊤, fun _ => ⟨le_rfl, hAat⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩,
        hhas⟩
    · rw [hasAtoms_prod_iff]
      rintro ⟨k₁, k₂, hsum, hk₁, hk₂⟩
      have hk₁le : k₁ ≤ 1 := by by_contra h; exact hAno2 (hasAtoms_mono_k (by omega) hk₁)
      have hk₂le : k₂ ≤ n := by by_contra h; exact hno (hasAtoms_mono_k (by omega) hk₂)
      omega
    · rw [hasAl_prod_iff]
      rintro (h | h)
      · exact hAnoAl h
      · exact hnoal h

/-- Every abstract invariant `z : Inv d` is realized as `inv B d ⊤` in some Boolean algebra `B`. -/
theorem exists_model_of_inv (d : ℕ) (z : Inv d) :
    ∃ (B : Type) (_ : BooleanAlgebra B), inv B d (⊤ : B) = z := by
  cases z with
  | zero =>
    exact ⟨PUnit, inferInstance, (inv_eq_zero_iff PUnit).2 rfl⟩
  | high =>
    exact ⟨(pairBA d).1.carrier, (pairBA d).1.inst,
      (inv_eq_high_iff _).2 (pairBA_spec d).1.2.1.1⟩
  | mid m n p hp =>
    obtain ⟨hP1, hPhas, hPno, hPnoal⟩ := powBA_spec m.val n.val
    obtain ⟨-, ⟨hE1, hE2, hEal⟩⟩ := pairBA_spec m.val
    cases p with
    | false =>
      have hn_pos : 0 < n.val := by rcases hp with h | h; omega; simp at h
      refine ⟨(powBA (pairBA m.val).1 n.val).carrier, (powBA (pairBA m.val).1 n.val).inst,
        (inv_eq_mid_iff _).2 ⟨hP1, ?_, ?_, ?_⟩⟩
      · intro hbot
        obtain ⟨f, hf, -⟩ := hasAtoms_mono_k (k₁ := 1) hn_pos hPhas
        exact (hf 0).2.1 (inIdeal_mono_le le_top hbot)
      · apply Fin.ext
        exact (cappedAtoms_eq_iff _ n.val (Nat.le_of_lt_succ n.isLt)).2 ⟨hPhas, fun _ => hPno⟩
      · simp [hPnoal]
    | true =>
      let B := (powBA (pairBA m.val).1 n.val).carrier × (pairBA m.val).2.carrier
      refine ⟨B, inferInstance, (inv_eq_mid_iff B).2 ⟨?_, ?_, ?_, ?_⟩⟩
      · exact (inIdeal_prod_iff (m.val + 1) (⊤, ⊤)).2 ⟨hP1, hE1⟩
      · intro h
        exact hE2 ((inIdeal_prod_iff m.val (⊤, ⊤)).1 h).2
      · apply Fin.ext
        refine (cappedAtoms_eq_iff B n.val (Nat.le_of_lt_succ n.isLt)).2 ⟨?_, fun _ hmore => ?_⟩
        · exact (hasAtoms_prod_iff m.val n.val (⊤, ⊤)).2 ⟨n.val, 0, by omega, hPhas, hasAtoms_zero _ _⟩
        · obtain ⟨k₁, k₂, hsum, hk₁, hk₂⟩ := (hasAtoms_prod_iff m.val (n.val + 1) (⊤, ⊤)).1 hmore
          have hk₂0 : k₂ = 0 := by
            by_contra hne
            obtain ⟨f, hf, -⟩ := hasAtoms_mono_k (k₁ := 1) (by omega) hk₂
            exact hEal (f 0) le_top (hf 0).2
          have hk₁le : k₁ ≤ n.val := by by_contra h; exact hPno (hasAtoms_mono_k (by omega) hk₁)
          omega
      · simp only [iff_true]
        exact (hasAl_prod_iff m.val (⊤, ⊤)).2 (Or.inr ⟨⊤, le_rfl, hE2, hEal⟩)

end Models

/-! ### Decision procedure for Boolean algebras -/

/-- Run the decision procedure on a `boolAlgLang` sentence: check `evalInv` on every depth-`d`
invariant. -/
def runSentence (φ : boolAlgLang.Sentence) : Bool :=
  let d := depth φ
  (allInvs d).all fun z => evalInv d φ (fun _ => z)

theorem runSentence_iff (φ : boolAlgLang.Sentence) :
    runSentence φ = true ↔ ∀ (B : Type) [BooleanAlgebra B], B ⊨ φ := by
  simp only [runSentence, List.all_eq_true, mem_allInvs, true_implies]
  have hreal : ∀ (B : Type) [BooleanAlgebra B],
      evalInv (depth φ) φ (fun _ => inv B (depth φ) (⊤ : B)) = true ↔ B ⊨ φ := by
    intro B _
    have hconst : (fun s : Fin 0 → Bool => inv B (depth φ) (constituent (default : Fin 0 → B) s)) =
        (fun _ => inv B (depth φ) (⊤ : B)) := by
      funext s; simp [constituent]
    rw [← hconst, evalInv_iff B (depth φ) φ le_rfl (default : Fin 0 → B)]
    simp only [Sentence.Realize, Formula.Realize]
    convert Iff.rfl
  constructor
  · intro h B _
    exact (hreal B).1 (h (inv B (depth φ) ⊤))
  · intro h z
    obtain ⟨B, _, hB⟩ := exists_model_of_inv (depth φ) z
    rw [← hB, hreal B]
    exact h B

/-- Decision procedure for the first-order theory of Boolean algebras. -/
def dp : SetDecisionProcedure {φ : boolAlgLang.Sentence |
    ∀ (B : Type) [BooleanAlgebra B], B ⊨ φ} where
  run φ := some (runSentence φ)
  sound φ b hb := by
    cases hb
    exact (runSentence_iff φ).symm

theorem dp_isComplete : dp.IsComplete := fun _ => rfl

end FODecide.BooleanAlgebraDP
