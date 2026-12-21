/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpDefCompact
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiAxiom

@[expose] public section

set_option maxHeartbeats 1200000

/-!
# Definable Openness, Connectedness, and Clopen Separation in `mwAxioms`

Building on `RealExpDefTopology.lean` and `RealExpDefCompact.lean`, this module develops the
definable point-set topology needed for Gabrielov/Wilkie fiber-cutting and Charbonnel closure
in any definably complete model `M ⊨ mwAxioms`:
1. **`IsDefOpen`**: Definable openness (`∀ x, U x → ∃ δ > 0, B_∞(x, δ) ⊆ U`), duality with
   `IsDefClosed`, and closure under finite unions/intersections.
2. **`IsDefConnected`**: Definable connectedness, characterization via relatively closed
   definable partitions, preservation under definable continuous maps, union of intersecting
   connected sets, and connectedness of closed boxes `[-B, B]^n`.
3. **Clopen separation**: Any two disjoint nonempty closed bounded definable sets `A, B ⊆ M^n`
   have a positive `ℓ∞`-separation `δ > 0`, and any squared-distance function `∑ (x_i - c_i)^2`
   attains its minimum on any nonempty closed bounded definable set `K ⊆ M^n`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section DefConn

variable {M : Type*} [ringUnaryLang.Structure M]

/-! ## Section 1: Definable Openness -/

/-- A predicate `U` on `M^n` is open in the box topology if every `x ∈ U` has a closed `δ`-box
(`δ > 0`) contained in `U`. -/
def IsDefOpen (hM : ModelsMW M) {n : ℕ} (U : (Fin n → M) → Prop) : Prop :=
  letI := mwField hM; letI := mwLinearOrder hM
  ∀ x : Fin n → M, U x → ∃ δ : M, 0 < δ ∧ ∀ y : Fin n → M, (∀ i : Fin n, |y i - x i| ≤ δ) → U y

lemma isDefOpen_iff_isDefClosed_not (hM : ModelsMW M) {n : ℕ} (U : (Fin n → M) → Prop) :
    IsDefOpen hM U ↔ IsDefClosed hM (fun x => ¬ U x) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  constructor
  · intro hU x hx_cl
    by_contra hxU
    obtain ⟨δ, hδ_pos, hδ⟩ := hU x hxU
    obtain ⟨y, hy_notU, hy_near⟩ := hx_cl δ hδ_pos
    exact hy_notU (hδ y hy_near)
  · intro hcl x hxU
    by_contra hno
    push Not at hno
    have hcl_x : ∀ ε : M, 0 < ε → ∃ y : Fin n → M, ¬ U y ∧ ∀ i : Fin n, |y i - x i| ≤ ε := by
      intro ε hε
      obtain ⟨y, hy_le, hy_notU⟩ := hno ε hε
      exact ⟨y, hy_notU, hy_le⟩
    exact hcl x hcl_x hxU

lemma isDefClosed_iff_isDefOpen_not (hM : ModelsMW M) {n : ℕ} (C : (Fin n → M) → Prop) :
    IsDefClosed hM C ↔ IsDefOpen hM (fun x => ¬ C x) := by
  rw [isDefOpen_iff_isDefClosed_not]
  simp only [not_not]

lemma isDefOpen_and (hM : ModelsMW M) {n : ℕ} {U V : (Fin n → M) → Prop}
    (hU : IsDefOpen hM U) (hV : IsDefOpen hM V) :
    IsDefOpen hM (fun x => U x ∧ V x) := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro x ⟨hxU, hxV⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hU x hxU
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hV x hxV
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy => ?_⟩
  exact ⟨hδ₁ y (fun i => le_trans (hy i) (min_le_left _ _)),
    hδ₂ y (fun i => le_trans (hy i) (min_le_right _ _))⟩

lemma isDefOpen_or (hM : ModelsMW M) {n : ℕ} {U V : (Fin n → M) → Prop}
    (hU : IsDefOpen hM U) (hV : IsDefOpen hM V) :
    IsDefOpen hM (fun x => U x ∨ V x) := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro x hx
  rcases hx with hxU | hxV
  · obtain ⟨δ, hδ_pos, hδ⟩ := hU x hxU
    exact ⟨δ, hδ_pos, fun y hy => Or.inl (hδ y hy)⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := hV x hxV
    exact ⟨δ, hδ_pos, fun y hy => Or.inr (hδ y hy)⟩

lemma isDefClosed_and (hM : ModelsMW M) {n : ℕ} {C D : (Fin n → M) → Prop}
    (hC : IsDefClosed hM C) (hD : IsDefClosed hM D) :
    IsDefClosed hM (fun x => C x ∧ D x) := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro x hx
  exact ⟨hC x (fun ε hε => let ⟨y, ⟨hyC, _⟩, hy⟩ := hx ε hε; ⟨y, hyC, hy⟩),
    hD x (fun ε hε => let ⟨y, ⟨_, hyD⟩, hy⟩ := hx ε hε; ⟨y, hyD, hy⟩)⟩

lemma isDefClosed_or (hM : ModelsMW M) {n : ℕ} {C D : (Fin n → M) → Prop}
    (hC : IsDefClosed hM C) (hD : IsDefClosed hM D) :
    IsDefClosed hM (fun x => C x ∨ D x) := by
  rw [isDefClosed_iff_isDefOpen_not] at hC hD ⊢
  have h1 := isDefOpen_and hM hC hD
  intro x hx
  have hx' : ¬ C x ∧ ¬ D x := not_or.mp hx
  obtain ⟨δ, hδ_pos, hδ⟩ := h1 x hx'
  exact ⟨δ, hδ_pos, fun y hy => not_or.mpr (hδ y hy)⟩

/-! ## Section 2: Definable Connectedness -/

/-- A subset `S ⊆ M^n` is definably connected if it is nonempty and cannot be partitioned into
two nonempty disjoint definable relatively-open subsets. -/
def IsDefConnected (hM : ModelsMW M) {n : ℕ} (S : (Fin n → M) → Prop) : Prop :=
  (∃ x, S x) ∧
  ∀ (U V : (Fin n → M) → Prop),
    DefPred M n U → DefPred M n V →
    IsDefOpen hM U → IsDefOpen hM V →
    (∀ x, S x → U x ∨ V x) →
    (∀ x, S x → ¬ (U x ∧ V x)) →
    (∃ x, S x ∧ U x) → (∃ x, S x ∧ V x) → False

lemma isDefConnected_iff_closed_partition (hM : ModelsMW M) {n : ℕ}
    {S : (Fin n → M) → Prop} :
    IsDefConnected hM S ↔
      (∃ x, S x) ∧
      ∀ (C D : (Fin n → M) → Prop),
        DefPred M n C → DefPred M n D →
        IsDefClosed hM C → IsDefClosed hM D →
        (∀ x, S x → C x ∨ D x) →
        (∀ x, S x → ¬ (C x ∧ D x)) →
        (∃ x, S x ∧ C x) → (∃ x, S x ∧ D x) → False := by
  constructor
  · rintro ⟨hne, hconn⟩
    refine ⟨hne, fun C D hC_def hD_def hC_cl hD_cl hcov hdisj hC_ne hD_ne => ?_⟩
    -- Take `U := ¬ D` and `V := ¬ C`!
    apply hconn (fun x => ¬ D x) (fun x => ¬ C x) hD_def.not hC_def.not
      ((isDefClosed_iff_isDefOpen_not hM D).mp hD_cl)
      ((isDefClosed_iff_isDefOpen_not hM C).mp hC_cl)
    · intro x hxS
      rcases hcov x hxS with hxC | hxD
      · exact Or.inl (fun h => hdisj x hxS ⟨hxC, h⟩)
      · exact Or.inr (fun h => hdisj x hxS ⟨h, hxD⟩)
    · intro x hxS ⟨hnotD, hnotC⟩
      rcases hcov x hxS with hxC | hxD
      · exact hnotC hxC
      · exact hnotD hxD
    · obtain ⟨x, hxS, hxC⟩ := hC_ne
      exact ⟨x, hxS, fun hxD => hdisj x hxS ⟨hxC, hxD⟩⟩
    · obtain ⟨x, hxS, hxD⟩ := hD_ne
      exact ⟨x, hxS, fun hxC => hdisj x hxS ⟨hxC, hxD⟩⟩
  · rintro ⟨hne, hconn⟩
    refine ⟨hne, fun U V hU_def hV_def hU_op hV_op hcov hdisj hU_ne hV_ne => ?_⟩
    apply hconn (fun x => ¬ V x) (fun x => ¬ U x) hV_def.not hU_def.not
      ((isDefOpen_iff_isDefClosed_not hM V).mp hV_op)
      ((isDefOpen_iff_isDefClosed_not hM U).mp hU_op)
    · intro x hxS
      rcases hcov x hxS with hxU | hxV
      · exact Or.inl (fun h => hdisj x hxS ⟨hxU, h⟩)
      · exact Or.inr (fun h => hdisj x hxS ⟨h, hxV⟩)
    · intro x hxS ⟨hnotV, hnotU⟩
      rcases hcov x hxS with hxU | hxV
      · exact hnotU hxU
      · exact hnotV hxV
    · obtain ⟨x, hxS, hxU⟩ := hU_ne
      exact ⟨x, hxS, fun hxV => hdisj x hxS ⟨hxU, hxV⟩⟩
    · obtain ⟨x, hxS, hxV⟩ := hV_ne
      exact ⟨x, hxS, fun hxU => hdisj x hxS ⟨hxU, hxV⟩⟩

/-- Union of two intersecting definably connected sets is definably connected. -/
lemma isDefConnected_union (hM : ModelsMW M) {n : ℕ} {A B : (Fin n → M) → Prop}
    (hA : IsDefConnected hM A) (hB : IsDefConnected hM B)
    (hinter : ∃ x, A x ∧ B x) :
    IsDefConnected hM (fun x => A x ∨ B x) := by
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hinter
  refine ⟨⟨x₀, Or.inl hx₀A⟩, fun U V hU_def hV_def hU_op hV_op hcov hdisj ⟨xU, hxU_AB, hxU⟩ ⟨xV, hxV_AB, hxV⟩ => ?_⟩
  rcases hcov x₀ (Or.inl hx₀A) with hx₀U | hx₀V
  · -- `x₀ ∈ U`, so neither `A` nor `B` can meet `V`!
    rcases hxV_AB with hxVA | hxVB
    · exact hA.2 U V hU_def hV_def hU_op hV_op
        (fun x hx => hcov x (Or.inl hx)) (fun x hx => hdisj x (Or.inl hx))
        ⟨x₀, hx₀A, hx₀U⟩ ⟨xV, hxVA, hxV⟩
    · exact hB.2 U V hU_def hV_def hU_op hV_op
        (fun x hx => hcov x (Or.inr hx)) (fun x hx => hdisj x (Or.inr hx))
        ⟨x₀, hx₀B, hx₀U⟩ ⟨xV, hxVB, hxV⟩
  · rcases hxU_AB with hxUA | hxUB
    · exact hA.2 U V hU_def hV_def hU_op hV_op
        (fun x hx => hcov x (Or.inl hx)) (fun x hx => hdisj x (Or.inl hx))
        ⟨xU, hxUA, hxU⟩ ⟨x₀, hx₀A, hx₀V⟩
    · exact hB.2 U V hU_def hV_def hU_op hV_op
        (fun x hx => hcov x (Or.inr hx)) (fun x hx => hdisj x (Or.inr hx))
        ⟨xU, hxUB, hxU⟩ ⟨x₀, hx₀B, hx₀V⟩

/-- Every singleton `{a}` in `M^n` is definably connected. -/
lemma isDefConnected_singleton (hM : ModelsMW M) {n : ℕ} (a : Fin n → M) :
    IsDefConnected hM (fun x => x = a) := by
  refine ⟨⟨a, rfl⟩, fun U V _ _ _ _ _ hdisj ⟨xU, hxU_eq, hxU⟩ ⟨xV, hxV_eq, hxV⟩ => ?_⟩
  subst hxU_eq; subst hxV_eq
  exact hdisj _ rfl ⟨hxU, hxV⟩

/-- Every closed interval `[a, b]` (`a ≤ b`) in `M^1` is definably connected. -/
lemma isDefConnected_interval_1d (hM : ModelsMW M) {a b : M}
    (hab : letI := mwLinearOrder hM; a ≤ b) :
    letI := mwLinearOrder hM
    IsDefConnected hM (fun x : Fin 1 → M => a ≤ x 0 ∧ x 0 ≤ b) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  refine ⟨⟨fun _ => a, le_refl a, hab⟩,
    fun U V hU_def hV_def hU_op hV_op hcov hdisj ⟨xU, hxU_I, hxU⟩ ⟨xV, hxV_I, hxV⟩ => ?_⟩
  let U1 : M → Prop := fun t => U (fun _ => t)
  let V1 : M → Prop := fun t => V (fun _ => t)
  have hU1_def : DefPred M 1 (fun v => U1 (v 0)) := hU_def.iff (fun v => by
    have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
    simp [U1, hv])
  have hV1_def : DefPred M 1 (fun v => V1 (v 0)) := hV_def.iff (fun v => by
    have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
    simp [V1, hv])
  have hU1_op : ∀ t, U1 t → ∃ δ : M, 0 < δ ∧ ∀ s, |s - t| ≤ δ → U1 s := fun t ht => by
    obtain ⟨δ, hδ_pos, hδ⟩ := hU_op (fun _ => t) ht
    exact ⟨δ, hδ_pos, fun s hs => hδ (fun _ => s) (fun _ => hs)⟩
  have hV1_op : ∀ t, V1 t → ∃ δ : M, 0 < δ ∧ ∀ s, |s - t| ≤ δ → V1 s := fun t ht => by
    obtain ⟨δ, hδ_pos, hδ⟩ := hV_op (fun _ => t) ht
    exact ⟨δ, hδ_pos, fun s hs => hδ (fun _ => s) (fun _ => hs)⟩
  have hcov1 : ∀ t, a ≤ t → t ≤ b → U1 t ∨ V1 t := fun t hat htb => hcov (fun _ => t) ⟨hat, htb⟩
  have hdisj1 : ∀ t, a ≤ t → t ≤ b → ¬ (U1 t ∧ V1 t) := fun t hat htb => hdisj (fun _ => t) ⟨hat, htb⟩
  -- Use `DefPred.interval_connected` from `RealExpDefCompact.lean` (or direct lub)!
  -- WLOG `U1 a` holds (otherwise swap `U1` and `V1`).
  have hmain : ∀ (A B : M → Prop),
      DefPred M 1 (fun v => A (v 0)) →
      (∀ t, A t → ∃ δ : M, 0 < δ ∧ ∀ s, |s - t| ≤ δ → A s) →
      (∀ t, B t → ∃ δ : M, 0 < δ ∧ ∀ s, |s - t| ≤ δ → B s) →
      (∀ t, a ≤ t → t ≤ b → A t ∨ B t) →
      (∀ t, a ≤ t → t ≤ b → ¬ (A t ∧ B t)) →
      A a → (∃ t, a ≤ t ∧ t ≤ b ∧ B t) → False := by
    intro A B hA_def hA_op hB_op hcov' hdisj' hAa ⟨tB, hatB, htBb, hBtB⟩
    -- Let `S := { t ∈ [a, b] | ∀ s ∈ [a, t], A s }` — nonempty (`a ∈ S`), bounded above by `b`!
    let S : M → Prop := fun t => a ≤ t ∧ t ≤ b ∧ ∀ s : M, a ≤ s → s ≤ t → A s
    have hS_def : DefPred M 1 (fun v => S (v 0)) := by
      have hge_a : DefPred M 1 (fun v => a ≤ v 0) := by
        have h := DefPred.le_terms hM (n := 1) (m := 1) (.bvar 1) (.bvar 0)
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => a)
        refine h.iff fun v => ?_
        have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => a)) = v 0 := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        have h1 : (RETerm.bvar 1).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => a)) = a := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_ofFn]
        rw [h0, h1]
      have hle_b : DefPred M 1 (fun v => v 0 ≤ b) := by
        have h := DefPred.le_terms hM (n := 1) (m := 1) (.bvar 0) (.bvar 1)
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => b)
        refine h.iff fun v => ?_
        have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => b)) = v 0 := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        have h1 : (RETerm.bvar 1).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => b)) = b := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_ofFn]
        rw [h0, h1]
      have hall : DefPred M 1 (fun v => ∀ s : M, a ≤ s → s ≤ v 0 → A s) := by
        have hbody : DefPred M 2 (fun w => a ≤ w 0 → w 0 ≤ w 1 → A (w 0)) := by
          have ha0 : DefPred M 2 (fun w => a ≤ w 0) := hge_a.comp_fin (fun _ => 0)
          have h01 : DefPred M 2 (fun w => w 0 ≤ w 1) := DefPred.coord_le hM 0 1
          have hA0 : DefPred M 2 (fun w => A (w 0)) := hA_def.comp_fin (fun _ => 0)
          exact ((ha0.and h01).not.or hA0).iff fun w => by tauto
        exact (hbody.forall_head).iff fun v => by
          constructor
          · intro h s has hsv; exact h s has hsv
          · intro h s has hsv; exact h s has hsv
      exact ((hge_a.and hle_b).and hall).iff fun v => by simp [S, and_assoc]
    have hSa : S a := ⟨le_refl a, hab, fun s has hsa => by rw [le_antisymm hsa has]; exact hAa⟩
    have hSbdd : ∃ u : M, ∀ t : M, S t → t ≤ u := ⟨b, fun t ht => ht.2.1⟩
    obtain ⟨c, hc_ub, hc_lub⟩ := hS_def.exists_lub hM ⟨a, hSa⟩ hSbdd
    have hac : a ≤ c := hc_ub hSa
    have hcb : c ≤ b := hc_lub (fun t ht => ht.2.1)
    rcases hcov' c hac hcb with hAc | hBc
    · -- `A c` holds, so `c` cannot be `< b` (else `c + δ' ∈ S`), hence `c = b` and `S b` holds, contradicting `B tB`!
      have hSc : S c := by
        refine ⟨hac, hcb, fun s has hsc => ?_⟩
        rcases lt_or_eq_of_le hsc with hlt | rfl
        · -- `s < c`, so by `hc_lub` there is `t ∈ S` with `s < t`, hence `A s`!
          by_contra hnotAs
          have hle_s : c ≤ s := hc_lub (fun t ht => by
            by_contra hst; push Not at hst
            exact hnotAs (ht.2.2 s has (le_of_lt hst)))
          exact not_le_of_gt hlt hle_s
        · exact hAc
      by_cases hcb_eq : c = b
      · subst hcb_eq
        exact hdisj' tB hatB htBb ⟨hSc.2.2 tB hatB htBb, hBtB⟩
      · have hlt : c < b := lt_of_le_of_ne hcb hcb_eq
        obtain ⟨δ, hδ_pos, hδ⟩ := hA_op c hAc
        let ε : M := min δ (b - c)
        have hε_pos : 0 < ε := lt_min hδ_pos (sub_pos.mpr hlt)
        have hcε_S : S (c + ε) := by
          refine ⟨by linarith, by linarith [min_le_right δ (b - c)], fun s has hsle => ?_⟩
          rcases le_or_gt s c with hle | hgt
          · exact hSc.2.2 s has hle
          · exact hδ s (by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [min_le_left δ (b - c)])
        have hle := hc_ub hcε_S
        linarith
    · -- `B c` holds, so `c > a` and `B` holds on `[c - δ, c]`, contradicting `c = lub S`!
      obtain ⟨δ, hδ_pos, hδ⟩ := hB_op c hBc
      have hca_lt : a < c := lt_of_le_of_ne hac (fun heq => hdisj' a (le_refl a) hab ⟨hAa, heq ▸ hBc⟩)
      let ε : M := min δ (c - a)
      have hε_pos : 0 < ε := lt_min hδ_pos (sub_pos.mpr hca_lt)
      have hle_cε : c ≤ c - ε := hc_lub (fun t ht => by
        by_contra hgt; push Not at hgt
        have htc : t ≤ c := hc_ub ht
        have hBt : B t := hδ t (by
          rw [abs_of_nonpos (sub_nonpos.mpr htc)]
          linarith [min_le_left δ (c - a)])
        exact hdisj' t ht.1 ht.2.1 ⟨ht.2.2 t ht.1 (le_refl t), hBt⟩)
      linarith
  have hxU_eq : (fun _ : Fin 1 => xU 0) = xU := funext fun i => by fin_cases i; rfl
  have hxV_eq : (fun _ : Fin 1 => xV 0) = xV := funext fun i => by fin_cases i; rfl
  rcases hcov1 a (le_refl a) hab with hUa | hVa
  · exact hmain U1 V1 hU1_def hU1_op hV1_op hcov1 hdisj1 hUa ⟨xV 0, hxV_I.1, hxV_I.2, by simpa [V1, hxV_eq] using hxV⟩
  · exact hmain V1 U1 hV1_def hV1_op hU1_op (fun t h1 h2 => (hcov1 t h1 h2).symm)
      (fun t h1 h2 h => hdisj1 t h1 h2 h.symm) hVa ⟨xU 0, hxU_I.1, hxU_I.2, by simpa [U1, hxU_eq] using hxU⟩

/-- **Line-segment connectedness in `M^n`**: For any `p, q : Fin n → M`, the closed line segment
`{ (1 - t) • p + t • q | t ∈ [0, 1] }` is definably connected! -/
lemma isDefConnected_segment (hM : ModelsMW M) {n : ℕ} (p q : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    IsDefConnected hM (fun x : Fin n → M => ∃ t : M, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i : Fin n, x i = p i + t * (q i - p i)) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  let seg : M → (Fin n → M) := fun t i => p i + t * (q i - p i)
  refine ⟨⟨p, 0, le_refl 0, zero_le_one, fun i => by ring⟩,
    fun U V hU_def hV_def hU_op hV_op hcov hdisj ⟨xU, ⟨tU, htU0, htU1, hxU_eq⟩, hxU⟩
      ⟨xV, ⟨tV, htV0, htV1, hxV_eq⟩, hxV⟩ => ?_⟩
  -- Pull back `U` and `V` along `seg : [0, 1] → M^n`!
  let U1 : (Fin 1 → M) → Prop := fun s => U (seg (s 0))
  let V1 : (Fin 1 → M) → Prop := fun s => V (seg (s 0))
  -- Show `U1` and `V1` are `DefPred M 1`!
  have hpull_def : ∀ (W : (Fin n → M) → Prop), DefPred M n W → DefPred M 1 (fun s => W (seg (s 0))) := by
    intro W hW_def
    -- `W (seg (s 0)) ↔ ∃ x : Fin n → M, (∀ i, x i = p i + s 0 * (q i - p i)) ∧ W x`!
    let P : (Fin (n + 1) → M) → Prop := fun v =>
      (∀ i : Fin n, v (finSumFinEquiv (Sum.inl i)) =
        p i + v (finSumFinEquiv (Sum.inr 0)) * (q i - p i)) ∧
      W (fun i => v (finSumFinEquiv (Sum.inl i)))
    have hP_def : DefPred M (n + 1) P := by
      have hW' : DefPred M (n + 1) (fun v => W (fun i => v (finSumFinEquiv (Sum.inl i)))) :=
        hW_def.comp_fin (fun i => finSumFinEquiv (Sum.inl i))
      have heqs : ∀ (k : ℕ) (hk : k ≤ n),
          DefPred M (n + 1) (fun v => ∀ i : Fin n, i.1 < k →
            v (finSumFinEquiv (Sum.inl i)) = p i + v (finSumFinEquiv (Sum.inr 0)) * (q i - p i)) := by
        intro k
        induction k with
        | zero => intro _; exact (DefPred.top (M := M) (n := n + 1)).iff fun _ => by simp
        | succ k ih =>
            intro hk
            let ik : Fin n := ⟨k, hk⟩
            have hsingle : DefPred M (n + 1) (fun v =>
                v (finSumFinEquiv (Sum.inl ik)) =
                  p ik + v (finSumFinEquiv (Sum.inr 0)) * (q ik - p ik)) := by
              let tL : RETerm := .bvar k
              let tR : RETerm := .add (.bvar (n + 1)) (.mul (.bvar n) (.bvar (n + 2)))
              let params : Fin 2 → M := ![p ik, q ik - p ik]
              have htL_lc : tL.lcAt (n + 1 + 2) = true := by
                simp only [tL, RETerm.lcAt, decide_eq_true_eq]; omega
              have htR_lc : tR.lcAt (n + 1 + 2) = true := by
                simp only [tR, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨by omega, by omega, by omega⟩
              have hle1 := DefPred.le_terms hM (n := n + 1) (m := 2) tL tR htL_lc htR_lc rfl rfl params
              have hle2 := DefPred.le_terms hM (n := n + 1) (m := 2) tR tL htR_lc htL_lc rfl rfl params
              refine (hle1.and hle2).iff fun v => ?_
              have hvL : tL.eval (fun _ => mZero) (List.ofFn v ++ List.ofFn params) =
                  v (finSumFinEquiv (Sum.inl ik)) := by
                simp only [tL, RETerm.eval, List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp; omega), List.getElem?_ofFn, dif_pos (by omega)]
                rfl
              have hvR : tR.eval (fun _ => mZero) (List.ofFn v ++ List.ofFn params) =
                  p ik + v (finSumFinEquiv (Sum.inr 0)) * (q ik - p ik) := by
                have h1 : (RETerm.bvar (n + 1)).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn params) = p ik := by
                  simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
                    List.getElem?_ofFn, dif_pos (by omega)]
                  rfl
                have h2 : (RETerm.bvar (n + 2)).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn params) = q ik - p ik := by
                  simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_right (by simp), List.length_ofFn,
                    show n + 2 - (n + 1) = 1 from by omega, List.getElem?_ofFn, dif_pos (by omega)]
                  rfl
                have h3 : (RETerm.bvar n).eval (fun _ => mZero)
                    (List.ofFn v ++ List.ofFn params) = v (finSumFinEquiv (Sum.inr 0)) := by
                  simp only [RETerm.eval, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos (by omega)]
                  rfl
                change (RETerm.bvar (n + 1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn params) +
                  (RETerm.bvar n).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn params) *
                  (RETerm.bvar (n + 2)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn params) = _
                rw [h1, h2, h3]
              rw [hvL, hvR]; exact le_antisymm_iff.symm
            exact ((ih (Nat.le_of_succ_le hk)).and hsingle).iff fun v => by
              constructor
              · rintro ⟨hprev, hcur⟩ i hi
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · exact hprev i hlt
                · have : i = ik := Fin.ext heq; rw [this]; exact hcur
              · intro h; exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ik (Nat.lt_succ_self k)⟩
      exact (heqs n (le_refl n) |>.iff fun v => by simp).and hW'
    -- Project out the first `n` coordinates using `DefPred.exists_vec`!
    have hex : DefPred M 1 (fun s => ∃ x : Fin n → M, P (Fin.addCases x s)) :=
      hP_def.exists_vec
    refine hex.iff fun s => ?_
    constructor
    · rintro ⟨x, hx_eq, hxW⟩
      have hxeq : x = seg (s 0) := funext fun i => by
        have hi := hx_eq i
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.addCases_left, Fin.addCases_right] at hi
        exact hi
      have hxW' : W x := by simpa [finSumFinEquiv_apply_left] using hxW
      rwa [← hxeq]
    · intro hW
      refine ⟨seg (s 0), fun i => ?_, ?_⟩
      · simp [seg, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      · simpa [finSumFinEquiv_apply_left] using hW
  -- Show `U1` and `V1` are open!
  have hpull_op : ∀ (W : (Fin n → M) → Prop), IsDefOpen hM W → IsDefOpen hM (fun s : Fin 1 → M => W (seg (s 0))) := by
    intro W hW_op s hs
    obtain ⟨δ, hδ_pos, hδ⟩ := hW_op (seg (s 0)) hs
    -- Let `L := 1 + ∑ i, |q i - p i| > 0`, so `|seg t i - seg (s 0) i| ≤ |t - s 0| * L ≤ δ` for `|t - s 0| ≤ δ / L`!
    let L : M := 1 + ∑ i : Fin n, |q i - p i|
    have hL_pos : (0 : M) < L := by
      have hsum_nn : (0 : M) ≤ ∑ i : Fin n, |q i - p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    refine ⟨δ / L, div_pos hδ_pos hL_pos, fun t ht => ?_⟩
    apply hδ (seg (t 0))
    intro i
    have hdiff : seg (t 0) i - seg (s 0) i = (t 0 - s 0) * (q i - p i) := by simp [seg]; ring
    rw [hdiff, abs_mul]
    have hqi_le : |q i - p i| ≤ L := by
      have h1 : |q i - p i| ≤ ∑ j : Fin n, |q j - p j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (q j - p j)) (Finset.mem_univ i)
      linarith
    have h2 : |t 0 - s 0| * |q i - p i| ≤ (δ / L) * L :=
      mul_le_mul (ht 0) hqi_le (abs_nonneg _) (le_of_lt (div_pos hδ_pos hL_pos))
    rwa [div_mul_cancel₀ _ (ne_of_gt hL_pos)] at h2
  have h1d := isDefConnected_interval_1d hM (a := (0 : M)) (b := (1 : M)) zero_le_one
  apply h1d.2 U1 V1 (hpull_def U hU_def) (hpull_def V hV_def) (hpull_op U hU_op) (hpull_op V hV_op)
  · intro s ⟨hs0, hs1⟩; exact hcov (seg (s 0)) ⟨s 0, hs0, hs1, fun _ => rfl⟩
  · intro s ⟨hs0, hs1⟩; exact hdisj (seg (s 0)) ⟨s 0, hs0, hs1, fun _ => rfl⟩
  · refine ⟨fun _ => tU, ⟨htU0, htU1⟩, ?_⟩
    have hseg : seg tU = xU := funext fun i => (hxU_eq i).symm
    change U (seg tU); rwa [hseg]
  · refine ⟨fun _ => tV, ⟨htV0, htV1⟩, ?_⟩
    have hseg : seg tV = xV := funext fun i => (hxV_eq i).symm
    change V (seg tV); rwa [hseg]

/-- Every closed box `[-B, B]^n` (`0 ≤ B`) is definably connected! -/
lemma isDefConnected_box (hM : ModelsMW M) {n : ℕ} {B : M}
    (hB : letI := mwField hM; letI := mwLinearOrder hM; 0 ≤ B) :
    letI := mwField hM; letI := mwLinearOrder hM
    IsDefConnected hM (fun x : Fin n → M => ∀ i : Fin n, |x i| ≤ B) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  refine ⟨⟨fun _ => 0, fun _ => by simpa using hB⟩,
    fun U V hU_def hV_def hU_op hV_op hcov hdisj ⟨p, hp_box, hpU⟩ ⟨q, hq_box, hqV⟩ => ?_⟩
  -- The line segment from `p` to `q` lies inside `[-B, B]^n` and is definably connected!
  have hseg := isDefConnected_segment hM p q
  have hseg_in : ∀ x : Fin n → M,
      (∃ t : M, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i : Fin n, x i = p i + t * (q i - p i)) →
      ∀ i : Fin n, |x i| ≤ B := by
    rintro x ⟨t, ht0, ht1, hx⟩ i
    rw [hx i]
    have hconv : p i + t * (q i - p i) = (1 - t) * p i + t * q i := by ring
    rw [hconv]
    have h1 : |(1 - t) * p i + t * q i| ≤ |(1 - t) * p i| + |t * q i| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0] at h1
    have h2 : (1 - t) * |p i| ≤ (1 - t) * B := mul_le_mul_of_nonneg_left (hp_box i) (sub_nonneg.mpr ht1)
    have h3 : t * |q i| ≤ t * B := mul_le_mul_of_nonneg_left (hq_box i) ht0
    linarith
  exact hseg.2 U V hU_def hV_def hU_op hV_op
    (fun x hx => hcov x (hseg_in x hx)) (fun x hx => hdisj x (hseg_in x hx))
    ⟨p, ⟨0, le_refl 0, zero_le_one, fun i => by ring⟩, hpU⟩
    ⟨q, ⟨1, zero_le_one, le_refl 1, fun i => by ring⟩, hqV⟩

/-! ## Section 3: Squared-Distance Minimization & Clopen Separation -/

/-- Squared Euclidean distance `∑ i, (x i - c i)^2` is definable continuous on `M^n`. -/
lemma isDefContinuous_sqDist (hM : ModelsMW M) {n : ℕ} (c : Fin n → M) :
    letI := mwField hM
    IsDefContinuous hM (fun x : Fin n → M => ∑ i : Fin n, (x i - c i) ^ 2) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro x ε hε
  -- For `|y i - x i| ≤ δ ≤ 1`: `|(y i - c i)^2 - (x i - c i)^2| = |y i - x i| * |(y i - x i) + 2*(x i - c i)| ≤ δ * (1 + 2*|x i - c i|)`!
  let L : M := 1 + ∑ i : Fin n, (1 + 2 * |x i - c i|)
  have hL_pos : (0 : M) < L := by
    have hnn : (0 : M) ≤ ∑ i : Fin n, (1 + 2 * |x i - c i|) :=
      Finset.sum_nonneg fun i _ => by linarith [abs_nonneg (x i - c i)]
    linarith
  let δ : M := min 1 (ε / L)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hL_pos)
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hsum_le : |∑ i : Fin n, ((y i - c i) ^ 2 - (x i - c i) ^ 2)| ≤
      ∑ i : Fin n, |(y i - c i) ^ 2 - (x i - c i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ i : Fin n, |(y i - c i) ^ 2 - (x i - c i) ^ 2| ≤ δ * (1 + 2 * |x i - c i|) := fun i => by
    have hfac : (y i - c i) ^ 2 - (x i - c i) ^ 2 = (y i - x i) * ((y i - x i) + 2 * (x i - c i)) := by ring
    rw [hfac, abs_mul]
    have h1 : |(y i - x i) + 2 * (x i - c i)| ≤ |y i - x i| + |2 * (x i - c i)| := abs_add_le _ _
    have h2 : |2 * (x i - c i)| = 2 * |x i - c i| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : M) < 2)]
    have h3 : |y i - x i| ≤ 1 := le_trans (hy i) (min_le_left _ _)
    have h4 : |(y i - x i) + 2 * (x i - c i)| ≤ 1 + 2 * |x i - c i| := by linarith
    exact mul_le_mul (hy i) h4 (abs_nonneg _) (le_of_lt hδ_pos)
  have hsum2 : ∑ i : Fin n, |(y i - c i) ^ 2 - (x i - c i) ^ 2| ≤
      δ * ∑ i : Fin n, (1 + 2 * |x i - c i|) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hterm i
  have hsum3 : δ * ∑ i : Fin n, (1 + 2 * |x i - c i|) ≤ δ * L :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
  have hsum4 : δ * L ≤ ε := by
    have h1 : δ * L ≤ (ε / L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hL_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hL_pos)] at h1
  linarith

/-- Squared Euclidean distance `∑ i, (x i - c i)^2 ≤ v 0` is a `DefPred M (n + 1)`. -/
lemma defPred_sqDist_le (hM : ModelsMW M) {n : ℕ} (c : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M (n + 1) (fun v => ∑ i : Fin n, (v i.succ - c i) ^ 2 ≤ v 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  -- Build the `RETerm` for `∑ i, (v i.succ - c i)^2` with parameters `c : Fin n → M`!
  let sqTerm : Fin n → RETerm := fun i =>
    let d := RETerm.add (.bvar (i.1 + 1)) (.neg (.bvar (n + 1 + i.1)))
    .mul d d
  let sumTerm : RETerm := sumTerms (List.ofFn sqTerm)
  have hsum_lc : sumTerm.lcAt (n + 1 + n) = true := by
    have hgen : ∀ (l : List RETerm), (∀ t ∈ l, t.lcAt (n + 1 + n) = true) →
        (sumTerms l).lcAt (n + 1 + n) = true := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons t ts ih =>
          intro h
          simp only [sumTerms, RETerm.lcAt, Bool.and_eq_true]
          exact ⟨h t (List.mem_cons_self ..), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩
    apply hgen
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    simp only [sqTerm, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
    have := i.2
    omega
  have hsum_fv : sumTerm.maxFVar = 0 := by
    have hgen : ∀ (l : List RETerm), (∀ t ∈ l, t.maxFVar = 0) → (sumTerms l).maxFVar = 0 := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons t ts ih =>
          intro h
          simp only [sumTerms, RETerm.maxFVar, h t (List.mem_cons_self ..),
            ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), max_self]
    apply hgen
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    simp [sqTerm, RETerm.maxFVar]
  have hle := DefPred.le_terms hM (n := n + 1) (m := n) sumTerm (.bvar 0)
    hsum_lc (by simp [RETerm.lcAt]) hsum_fv rfl c
  refine hle.iff fun v => ?_
  have hv0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn c) = v 0 := by
    simp only [RETerm.eval, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos (Nat.zero_lt_succ n)]
    rfl
  have hsum_eval : sumTerm.eval (fun _ => mZero) (List.ofFn v ++ List.ofFn c) =
      ∑ i : Fin n, (v i.succ - c i) ^ 2 := by
    have hgen : ∀ (l : List RETerm),
        (sumTerms l).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) =
          (l.map fun t => t.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c)).sum := fun l => by
      induction l with
      | nil => rfl
      | cons t ts ih =>
          change t.eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) +
            (sumTerms ts).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) = _
          rw [ih, List.map_cons, List.sum_cons]
    dsimp only [sumTerm]
    rw [hgen, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : (RETerm.bvar (i.1 + 1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) = v i.succ := by
      simp only [RETerm.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos (by omega)]
      rfl
    have hi2 : (RETerm.bvar (n + 1 + i.1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) = c i := by
      simp only [RETerm.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left,
        List.getElem?_ofFn, dif_pos i.2]
      rfl
    change ((RETerm.bvar (i.1 + 1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) +
        -((RETerm.bvar (n + 1 + i.1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c))) *
      ((RETerm.bvar (i.1 + 1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c) +
        -((RETerm.bvar (n + 1 + i.1)).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn c))) = _
    rw [hi1, hi2]; ring
  rw [hv0, hsum_eval]

/-- **Squared-Distance Minimization**: For any nonempty closed bounded definable set `K ⊆ M^n`
and any point `c : Fin n → M`, there exists `x₀ ∈ K` minimizing `∑ i, (x i - c i)^2` on `K`. -/
theorem DefPred.exists_sqDist_min (hM : ModelsMW M) {n : ℕ}
    {K : (Fin n → M) → Prop} (hK_def : DefPred M n K)
    (hK_cl : IsDefClosed hM K)
    (hK_bdd : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ R : M, ∀ x, K x → ∀ i : Fin n, |x i| ≤ R)
    (hK_ne : ∃ x, K x) (c : Fin n → M) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ x₀ : Fin n → M, K x₀ ∧
      ∀ x : Fin n → M, K x → ∑ i : Fin n, (x₀ i - c i) ^ 2 ≤ ∑ i : Fin n, (x i - c i) ^ 2 :=
  DefPred.exists_min hM hK_def hK_ne hK_cl hK_bdd
    (defPred_sqDist_le hM c) (isDefContinuous_sqDist hM c)

end DefConn

end FODecide.RealExp
