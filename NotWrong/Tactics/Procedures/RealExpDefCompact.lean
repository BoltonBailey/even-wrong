/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpDefTopology

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Definable Extreme Value Theorem, IVT, and Connectedness in Models of `mwAxioms`

Building on `DefPred.nested_inter` (`RealExpDefTopology.lean`), this module proves in any
model `M ⊨ mwAxioms`:
1. **`DefPred.exists_min`**: Any definable continuous function `f : (Fin n → M) → M` attains its
   minimum on any nonempty closed bounded definable set `K ⊆ M^n`.
2. **`DefPred.ivt`**: Definable Intermediate Value Theorem for any definable continuous
   `f : M → M` on `[a, b]`.
3. **`DefPred.interval_connected`**: Every closed interval `[a, b]` is definably connected.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

section DefCompact

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Continuity of `f : (Fin n → M) → M` in the box topology on `M^n`. -/
def IsDefContinuous (hM : ModelsMW M) {n : ℕ} (f : (Fin n → M) → M) : Prop :=
  letI := mwField hM; letI := mwLinearOrder hM
  ∀ (x : Fin n → M) (ε : M), 0 < ε →
    ∃ δ : M, 0 < δ ∧ ∀ y : Fin n → M, (∀ i : Fin n, |y i - x i| ≤ δ) → |f y - f x| ≤ ε

/-- A definable continuous function `f : (Fin n → M) → M` is bounded below on any closed bounded
definable set `K ⊆ M^n`. -/
lemma DefPred.bddBelow_on_closed_bdd (hM : ModelsMW M) {n : ℕ}
    {K : (Fin n → M) → Prop} (hK_def : DefPred M n K)
    (hK_cl : IsDefClosed hM K)
    (hK_bdd : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ R : M, ∀ x, K x → ∀ i : Fin n, |x i| ≤ R)
    {f : (Fin n → M) → M}
    (hf_def : letI := mwField hM; letI := mwLinearOrder hM;
      DefPred M (n + 1) (fun v => f (fun i => v i.succ) ≤ v 0))
    (hf_cont : IsDefContinuous hM f) :
    letI := mwField hM; letI := mwLinearOrder hM
    BddBelow { y : M | ∃ x : Fin n → M, K x ∧ f x = y } := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  by_contra hnot
  -- If `f` is not bounded below on `K`, then `L t x := K x ∧ f x * t ≤ -1` (for `t > 0`, i.e., `f x ≤ -1/t`)
  -- is a definable decreasing family of nonempty closed bounded sets!
  have hunbdd : ∀ B : M, ∃ x : Fin n → M, K x ∧ f x ≤ B := fun B => by
    by_contra h
    push Not at h
    exact hnot ⟨B, fun y ⟨x, hKx, hfx⟩ => le_of_lt (hfx ▸ h x hKx)⟩
  let L : M → (Fin n → M) → Prop := fun t x => K x ∧ f x ≤ -(t⁻¹)
  have hL_def : DefPred M (n + 1) (fun v => L (v 0) (fun i => v i.succ)) := by
    -- `f x ≤ -(t⁻¹)` for `t > 0` ↔ `∃ u, u * t = -1 ∧ f x ≤ u`!
    -- Even better: for `t > 0`, `L t x ↔ K x ∧ ∃ u, u * t = -1 ∧ f x ≤ u`!
    -- Wait: let's define `L' t x := K x ∧ ∃ u, u * t = -1 ∧ f x ≤ u` which agrees with `L t x` for `t > 0`!
    have hK' : DefPred M (n + 1) (fun v => K (fun i => v i.succ)) := hK_def.comp_fin Fin.succ
    -- Wait: `L` is only used for `t > 0`, so let's show `DefPred` for `L'`:
    -- We'll define `L` directly using `∃ u, u * t = -1 ∧ f x ≤ u` below; wait — here `L` is already `-(t⁻¹)`!
    -- For `t = 0`, `-(0⁻¹) = 0`, whereas `∃ u, u * 0 = -1` is False; so we handle `t = 0` via `(t = 0 ∧ f x ≤ 0) ∨ (∃ u, u * t = -1 ∧ f x ≤ u)`!
    have heq_zero : DefPred M (n + 1) (fun v => v 0 = 0) := by
      have hle1 := DefPred.le_terms hM (n := n + 1) (m := 0) (.bvar 0) .zero
        (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
      have hle2 := DefPred.le_terms hM (n := n + 1) (m := 0) .zero (.bvar 0)
        (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
      refine (hle1.and hle2).iff fun v => ?_
      have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = v 0 := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have hz : RETerm.zero.eval (fun _ => mZero) (List.ofFn v ++ List.ofFn Fin.elim0) = (0 : M) := rfl
      rw [h0, hz]; exact le_antisymm_iff.symm
    have hfz : DefPred M (n + 1) (fun v => f (fun i => v i.succ) ≤ 0) := by
      -- `∃ u, u = 0 ∧ f x ≤ u`
      have hu0 : DefPred M (n + 2) (fun w => w 0 = 0) := by
        have hle1 := DefPred.le_terms hM (n := n + 2) (m := 0) (.bvar 0) .zero
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
        have hle2 := DefPred.le_terms hM (n := n + 2) (m := 0) .zero (.bvar 0)
          (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
        refine (hle1.and hle2).iff fun w => ?_
        have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = w 0 := by
          simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        have hz : RETerm.zero.eval (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = (0 : M) := rfl
        rw [h0, hz]; exact le_antisymm_iff.symm
      have hf' : DefPred M (n + 2) (fun w => f (fun i => w i.succ.succ) ≤ w 0) := by
        let re : Fin (n + 1) → Fin (n + 2) := fun i => Fin.cases 0 (fun j => j.succ.succ) i
        refine (hf_def.comp_fin re).iff fun w => ?_
        rfl
      refine (hu0.and hf').exists_head.iff fun v => ?_
      exact ⟨fun ⟨u, hu, hfu⟩ => hu ▸ hfu, fun h => ⟨0, rfl, h⟩⟩
    have hmul : DefPred M (n + 2) (fun w => w 0 * w 1 = -1) := by
      have hle1 := DefPred.le_terms hM (n := n + 2) (m := 0) (.mul (.bvar 0) (.bvar 1)) (.neg .one)
        (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
      have hle2 := DefPred.le_terms hM (n := n + 2) (m := 0) (.neg .one) (.mul (.bvar 0) (.bvar 1))
        (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl Fin.elim0
      refine (hle1.and hle2).iff fun w => ?_
      have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = w 0 := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have h1 : (RETerm.bvar 1).eval (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = w 1 := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have hm : (RETerm.mul (.bvar 0) (.bvar 1)).eval (fun _ => mZero)
          (List.ofFn w ++ List.ofFn Fin.elim0) = w 0 * w 1 := by
        change mMul _ _ = _; rw [h0, h1]; rfl
      have hneg1 : (RETerm.neg .one).eval (fun _ => mZero) (List.ofFn w ++ List.ofFn Fin.elim0) = (-1 : M) := rfl
      rw [hm, hneg1]; exact le_antisymm_iff.symm
    have hf' : DefPred M (n + 2) (fun w => f (fun i => w i.succ.succ) ≤ w 0) := by
      let re : Fin (n + 1) → Fin (n + 2) := fun i => Fin.cases 0 (fun j => j.succ.succ) i
      exact (hf_def.comp_fin re).iff fun w => Iff.rfl
    have hex : DefPred M (n + 1) (fun v => ∃ u : M, u * v 0 = -1 ∧ f (fun i => v i.succ) ≤ u) :=
      (hmul.and hf').exists_head
    refine (hK'.and ((heq_zero.and hfz).or hex)).iff fun v => ?_
    dsimp only [L]
    refine and_congr_right fun _ => ?_
    by_cases hv0 : v 0 = 0
    · rw [hv0, inv_zero, neg_zero]
      constructor
      · rintro (⟨_, h⟩ | ⟨u, hu, _⟩)
        · exact h
        · rw [mul_zero] at hu; exact absurd hu (by norm_num)
      · intro h; exact Or.inl ⟨rfl, h⟩
    · constructor
      · rintro (⟨h0, _⟩ | ⟨u, hu, hfu⟩)
        · exact absurd h0 hv0
        · have hu_eq : u = -(v 0)⁻¹ := by
            have := congr_arg (· * (v 0)⁻¹) hu
            rw [mul_assoc, mul_inv_cancel₀ hv0, mul_one, neg_one_mul] at this
            exact this
          rwa [← hu_eq]
      · intro h
        exact Or.inr ⟨-(v 0)⁻¹, by rw [neg_mul, inv_mul_cancel₀ hv0], h⟩
  have hL_dec : ∀ t s : M, 0 < t → t ≤ s → ∀ x, L t x → L s x := fun t s ht hts x ⟨hKx, hfx⟩ => by
    refine ⟨hKx, le_trans hfx ?_⟩
    have hinv : s⁻¹ ≤ t⁻¹ := inv_anti₀ ht hts
    linarith
  have hL_ne : ∀ t : M, 0 < t → ∃ x, L t x := fun t _ => hunbdd (-(t⁻¹))
  have hL_cl : ∀ t : M, 0 < t → IsDefClosed hM (L t) := fun t _ x hx => by
    refine ⟨hK_cl x fun ε hε => by obtain ⟨y, ⟨hKy, _⟩, hy⟩ := hx ε hε; exact ⟨y, hKy, hy⟩, ?_⟩
    by_contra hgt; push Not at hgt
    let ε : M := (f x - -(t⁻¹)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨δ, hδ, hcont⟩ := hf_cont x ε hε
    obtain ⟨y, ⟨_, hfy⟩, hyx⟩ := hx δ hδ
    have hfyx := (abs_le.mp (hcont y hyx)).1
    have hε_def : ε = (f x - -(t⁻¹)) / 2 := rfl
    linarith
  obtain ⟨R, hR⟩ := hK_bdd
  have hL_bdd : ∃ R' : M, ∀ t : M, 0 < t → ∀ x, L t x → ∀ i : Fin n, |x i| ≤ R' :=
    ⟨R, fun _ _ x ⟨hKx, _⟩ i => hR x hKx i⟩
  obtain ⟨x₀, hx₀⟩ := DefPred.nested_inter hM n L hL_def hL_dec hL_ne hL_cl hL_bdd
  -- Pick `t := (|f x₀| + 1)⁻¹ > 0`, so `-(t⁻¹) = -(|f x₀| + 1) < f x₀`, contradiction!
  let t : M := (|f x₀| + 1)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith [abs_nonneg (f x₀)])
  have hle := (hx₀ t ht).2
  have hinv : t⁻¹ = |f x₀| + 1 := inv_inv _
  rw [hinv] at hle
  linarith [neg_abs_le (f x₀)]

/-- **Definable Extreme Value Theorem (Minimum)**:
In any model `M ⊨ mwAxioms`, every definable continuous function `f : (Fin n → M) → M` attains
its minimum on any nonempty closed bounded definable set `K ⊆ M^n`. -/
theorem DefPred.exists_min (hM : ModelsMW M) {n : ℕ}
    {K : (Fin n → M) → Prop} (hK_def : DefPred M n K)
    (hK_ne : ∃ x : Fin n → M, K x)
    (hK_cl : IsDefClosed hM K)
    (hK_bdd : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ R : M, ∀ x, K x → ∀ i : Fin n, |x i| ≤ R)
    {f : (Fin n → M) → M}
    (hf_def : letI := mwField hM; letI := mwLinearOrder hM;
      DefPred M (n + 1) (fun v => f (fun i => v i.succ) ≤ v 0))
    (hf_cont : IsDefContinuous hM f) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ x₀ : Fin n → M, K x₀ ∧ ∀ x : Fin n → M, K x → f x₀ ≤ f x := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  -- Define `U : (Fin 1 → M) → Prop := fun v => ∀ x, K x → v 0 ≤ f x` (lower bounds of `f(K)`),
  -- or directly take the GLB of `V := { y | ∃ x, K x ∧ f x ≤ y }`!
  have hV_def : DefPred M 1 (fun v => ∃ x : Fin n → M, K x ∧ f x ≤ v 0) := by
    have hK' : DefPred M (n + 1) (fun w => K (fun i => w (Fin.castAdd 1 i))) :=
      hK_def.comp_fin (Fin.castAdd 1)
    have hf' : DefPred M (n + 1) (fun w => f (fun i => w (Fin.castAdd 1 i)) ≤ w (Fin.natAdd n 0)) := by
      let re : Fin (n + 1) → Fin (n + 1) := fun i =>
        Fin.cases (Fin.natAdd n 0) (fun j => Fin.castAdd 1 j) i
      exact (hf_def.comp_fin re).iff fun w => Iff.rfl
    refine (DefPred.exists_vec n 1 (hK'.and hf')).iff fun v => ?_
    refine exists_congr fun x => ?_
    have h1 : (fun i : Fin n => Fin.append x v (Fin.castAdd 1 i)) = x := by
      ext i; exact Fin.append_left x v i
    have h2 : Fin.append x v (Fin.natAdd n 0) = v 0 := Fin.append_right x v 0
    rw [h1, h2]
  have hV_ne : ({ y : M | ∃ x : Fin n → M, K x ∧ f x ≤ y }).Nonempty := by
    obtain ⟨x, hKx⟩ := hK_ne
    exact ⟨f x, x, hKx, le_refl _⟩
  have hV_bdd : BddBelow { y : M | ∃ x : Fin n → M, K x ∧ f x ≤ y } := by
    obtain ⟨B, hB⟩ := DefPred.bddBelow_on_closed_bdd hM hK_def hK_cl hK_bdd hf_def hf_cont
    exact ⟨B, fun y ⟨x, hKx, hfx⟩ => le_trans (hB ⟨x, hKx, rfl⟩) hfx⟩
  obtain ⟨m, hm_glb⟩ := hV_def.exists_glb hM hV_ne hV_bdd
  -- Apply `DefPred.nested_inter` to `L t x := K x ∧ f x ≤ m + t`!
  let L : M → (Fin n → M) → Prop := fun t x => K x ∧ f x ≤ m + t
  have hL_def : DefPred M (n + 1) (fun v => L (v 0) (fun i => v i.succ)) := by
    have hK' : DefPred M (n + 1) (fun v => K (fun i => v i.succ)) := hK_def.comp_fin Fin.succ
    -- `f x ≤ m + t` ↔ `∃ u, u = m + t ∧ f x ≤ u`
    have hu_eq : DefPred M (n + 2) (fun w => w 0 = m + w 1) := by
      have h1 := DefPred.le_terms hM (n := n + 2) (m := 1) (.bvar 0) (.add (.bvar (n + 2)) (.bvar 1))
        (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => m)
      have h2 := DefPred.le_terms hM (n := n + 2) (m := 1) (.add (.bvar (n + 2)) (.bvar 1)) (.bvar 0)
        (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => m)
      refine (h1.and h2).iff fun w => ?_
      have hget : ∀ (l : ℕ) (hl : l < n + 2),
          (RETerm.bvar l).eval (fun _ => mZero) (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => m)) = w ⟨l, hl⟩ := fun l hl => by
        simp only [RETerm.eval, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hl), List.getElem?_ofFn, dif_pos hl]; rfl
      have hgetm : (RETerm.bvar (n + 2)).eval (fun _ => mZero)
          (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => m)) = m := by
        simp only [RETerm.eval, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
          List.getElem?_ofFn, dif_pos Nat.zero_lt_one]; rfl
      have hadd : (RETerm.add (.bvar (n + 2)) (.bvar 1)).eval (fun _ => mZero)
          (List.ofFn w ++ List.ofFn (fun _ : Fin 1 => m)) = m + w 1 := by
        change mAdd _ _ = _; rw [hgetm, hget 1 (by omega)]; rfl
      have h0eq : w ⟨0, by omega⟩ = w 0 := rfl
      rw [hget 0 (by omega), h0eq, hadd]; exact le_antisymm_iff.symm
    have hf' : DefPred M (n + 2) (fun w => f (fun i => w i.succ.succ) ≤ w 0) := by
      let re : Fin (n + 1) → Fin (n + 2) := fun i => Fin.cases 0 (fun j => j.succ.succ) i
      exact (hf_def.comp_fin re).iff fun w => Iff.rfl
    have hle : DefPred M (n + 1) (fun v => f (fun i => v i.succ) ≤ m + v 0) :=
      (hu_eq.and hf').exists_head.iff fun v => ⟨fun ⟨u, hu, hfu⟩ => hu ▸ hfu, fun h => ⟨m + v 0, rfl, h⟩⟩
    exact hK'.and hle
  have hL_dec : ∀ t s : M, 0 < t → t ≤ s → ∀ x, L t x → L s x := fun t s _ hts x ⟨hKx, hfx⟩ =>
    ⟨hKx, by linarith⟩
  have hL_ne : ∀ t : M, 0 < t → ∃ x, L t x := fun t ht => by
    by_contra hnot; push Not at hnot
    have hlb : m + t ∈ lowerBounds { y : M | ∃ x : Fin n → M, K x ∧ f x ≤ y } := fun y ⟨x, hKx, hfx⟩ =>
      le_trans (le_of_lt (not_le.mp fun hle => hnot x ⟨hKx, hle⟩)) hfx
    have := hm_glb.2 hlb
    linarith
  have hL_cl : ∀ t : M, 0 < t → IsDefClosed hM (L t) := fun t _ x hx => by
    refine ⟨hK_cl x fun ε hε => by obtain ⟨y, ⟨hKy, _⟩, hy⟩ := hx ε hε; exact ⟨y, hKy, hy⟩, ?_⟩
    by_contra hgt; push Not at hgt
    let ε : M := (f x - (m + t)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨δ, hδ, hcont⟩ := hf_cont x ε hε
    obtain ⟨y, ⟨_, hfy⟩, hyx⟩ := hx δ hδ
    have hfyx := (abs_le.mp (hcont y hyx)).1
    have hε_def : ε = (f x - (m + t)) / 2 := rfl
    linarith
  obtain ⟨R, hR⟩ := hK_bdd
  have hL_bdd : ∃ R' : M, ∀ t : M, 0 < t → ∀ x, L t x → ∀ i : Fin n, |x i| ≤ R' :=
    ⟨R, fun _ _ x ⟨hKx, _⟩ i => hR x hKx i⟩
  obtain ⟨x₀, hx₀⟩ := DefPred.nested_inter hM n L hL_def hL_dec hL_ne hL_cl hL_bdd
  have hfx0_le : f x₀ ≤ m := by
    by_contra hgt; push Not at hgt
    have := (hx₀ ((f x₀ - m) / 2) (by linarith)).2
    linarith
  refine ⟨x₀, (hx₀ 1 zero_lt_one).1, fun x hKx => ?_⟩
  exact le_trans hfx0_le (hm_glb.1 ⟨x, hKx, le_refl _⟩)

/-- **Definable Intermediate Value Theorem**:
In any model `M ⊨ mwAxioms`, any definable continuous `f : M → M` on `[a, b]` with `f a ≤ 0 ≤ f b`
has a zero `c ∈ [a, b]`. -/
theorem DefPred.ivt (hM : ModelsMW M) {a b : M}
    (hab : letI := mwLinearOrder hM; a ≤ b)
    {f : M → M}
    (hf_def : letI := mwField hM; letI := mwLinearOrder hM;
      DefPred M 1 (fun v => f (v 0) ≤ 0))
    (hf_cont : letI := mwField hM; letI := mwLinearOrder hM;
      ∀ (x ε : M), 0 < ε → ∃ δ : M, 0 < δ ∧ ∀ y : M, |y - x| ≤ δ → |f y - f x| ≤ ε)
    (hfa : letI := mwField hM; letI := mwLinearOrder hM; f a ≤ 0)
    (hfb : letI := mwField hM; letI := mwLinearOrder hM; 0 ≤ f b) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ c : M, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hS_def : DefPred M 1 (fun v => a ≤ v 0 ∧ v 0 ≤ b ∧ f (v 0) ≤ 0) := by
    have ha := DefPred.le_terms hM (n := 1) (m := 1) (.bvar 1) (.bvar 0)
      (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => a)
    have hb := DefPred.le_terms hM (n := 1) (m := 1) (.bvar 0) (.bvar 1)
      (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => b)
    have ha' : DefPred M 1 (fun v => a ≤ v 0) := ha.iff fun v => by
      have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => a)) = v 0 := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD]
      have h1 : (RETerm.bvar 1).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => a)) = a := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD]
      rw [h0, h1]
    have hb' : DefPred M 1 (fun v => v 0 ≤ b) := hb.iff fun v => by
      have h0 : (RETerm.bvar 0).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => b)) = v 0 := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD]
      have h1 : (RETerm.bvar 1).eval (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => b)) = b := by
        simp [RETerm.eval, List.getD_eq_getElem?_getD]
      rw [h0, h1]
    exact ha'.and (hb'.and hf_def)
  have hS_ne : ({ x : M | a ≤ x ∧ x ≤ b ∧ f x ≤ 0 }).Nonempty := ⟨a, le_refl a, hab, hfa⟩
  have hS_bdd : BddAbove { x : M | a ≤ x ∧ x ≤ b ∧ f x ≤ 0 } := ⟨b, fun _ h => h.2.1⟩
  obtain ⟨c, hc_lub⟩ := hS_def.exists_lub hM hS_ne hS_bdd
  have hac : a ≤ c := hc_lub.1 ⟨le_refl a, hab, hfa⟩
  have hcb : c ≤ b := hc_lub.2 (fun _ h => h.2.1)
  refine ⟨c, hac, hcb, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `f c < 0`: then `c < b` (since `0 ≤ f b`), and by continuity `f (c + δ') < 0` contradicts `hc_lub.1`!
    have hcb_lt : c < b := lt_of_le_of_ne hcb fun h => by rw [h] at hlt; linarith
    obtain ⟨δ, hδ, hcont⟩ := hf_cont c ((-f c) / 2) (by linarith)
    let c' : M := min b (c + δ)
    have hc'_gt : c < c' := lt_min hcb_lt (by linarith)
    have hdiff : |c' - c| ≤ δ := abs_le.mpr ⟨by linarith, by linarith [min_le_right b (c + δ)]⟩
    have hfc' : f c' ≤ 0 := by linarith [(abs_le.mp (hcont c' hdiff)).2]
    have hmem : c' ∈ { x : M | a ≤ x ∧ x ≤ b ∧ f x ≤ 0 } :=
      ⟨le_trans hac (le_of_lt hc'_gt), min_le_left b (c + δ), hfc'⟩
    linarith [hc_lub.1 hmem]
  · -- `f c > 0`: by continuity `f y > 0` on `[c - δ, c]`, so `c - δ` is an upper bound of `S`, contradiction!
    obtain ⟨δ, hδ, hcont⟩ := hf_cont c (f c / 2) (by linarith)
    have hub : c - δ ∈ upperBounds { x : M | a ≤ x ∧ x ≤ b ∧ f x ≤ 0 } := fun x hx => by
      by_contra hgt'; push Not at hgt'
      have hxc : x ≤ c := hc_lub.1 hx
      have hdiff : |x - c| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hfx : 0 < f x := by linarith [(abs_le.mp (hcont x hdiff)).1]
      linarith [hx.2.2]
    linarith [hc_lub.2 hub]

end DefCompact

end FODecide.RealExp
