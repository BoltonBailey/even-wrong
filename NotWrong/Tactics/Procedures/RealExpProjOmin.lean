/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpUnpertBound

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Projection Clopen-Partition Bound and 1D Existential O-Minimality (`RealExpProjOmin`)

From `expPoly_unperturbed_clopen_bound` (`RealExpUnpertBound.lean`), this module proves:
1. **`expPoly_proj_clopen_bound`**: In any model `M ⊨ mwSardAxioms`, for any bounded `ExpPoly`
   zero set `Z = { (x, y) ∈ [-B, B]^{k+m} | P(x, y, e^x, e^y) = 0 } ⊆ (-B, B)^{k+m}` (`k + m ≥ 1`,
   `deg P ≤ d`), its projection `π(Z) ⊆ (-B, B)^k` cannot be partitioned into more than
   `khovanskiiBound' (k + m) (k + m) (2 * d + 2)` pairwise disjoint nonempty definable closed sets.
2. **`expPoly_proj_1d_finite_intervals`**: In particular, for `k = 1`, any bounded existential set
   `S = π(Z) ⊆ (-B, B)` is a finite union of at most `khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)`
   closed intervals `[a_t, b_t]` (`a_0 ≤ b_0 < a_1 ≤ b_1 < ...`).
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section ProjOmin

variable {M : Type*} [ringUnaryLang.Structure M]

/-- **Projection Clopen-Partition Bound**:
If `Z = { z ∈ [-B, B]^{k+m} | P(z, e^z) = 0 } ⊆ (-B, B)^{k+m}` (`k + m ≥ 1`, `deg P ≤ d`),
then any `r` pairwise disjoint nonempty definable closed subsets `C_0, ..., C_{r-1}` of `M^k`
partitioning `π(Z)` satisfy `r ≤ khovanskiiBound' (k + m) (k + m) (2 * d + 2)`. -/
theorem expPoly_proj_clopen_bound
    (hM : ∀ idx φ, mwSardAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv []) :
    let hMW : ModelsMW M := fun idx φ h =>
      hM (2 * (2 * idx)) φ (mwFullAxioms_subset_mwSardAxioms _ _ (mwAxioms_subset_mwFullAxioms idx φ h))
    letI := mwField hMW; letI := mwLinearOrder hMW
    ∀ {k m d : ℕ} (hkm : 0 < k + m)
      (P : MvPolynomial (Fin ((k + m) + (k + m))) M)
      (_hdeg : P.totalDegree ≤ d)
      (B : M), 0 < B →
      (∀ z : Fin (k + m) → M, (∀ l, |z l| ≤ B) →
        aeval (expLiftRing (mExp (M := M)) (k + m) z) P = 0 → ∀ l, |z l| < B) →
      ∀ {r : ℕ} (C : Fin r → (Fin k → M) → Prop),
        (∀ t, DefPred M k (C t)) →
        (∀ t, IsDefClosed hMW (C t)) →
        (∀ t, ∃ x, C t x) →
        (∀ t₁ t₂, t₁ ≠ t₂ → ∀ x, ¬ (C t₁ x ∧ C t₂ x)) →
        (∀ t x, C t x → ∃ y : Fin m → M, (∀ l, |Fin.append x y l| ≤ B) ∧
          aeval (expLiftRing (mExp (M := M)) (k + m) (Fin.append x y)) P = 0) →
        (∀ z : Fin (k + m) → M, (∀ l, |z l| ≤ B) →
          aeval (expLiftRing (mExp (M := M)) (k + m) z) P = 0 →
          ∃ t, C t (fun i => z (Fin.castAdd m i))) →
        r ≤ khovanskiiBound' (k + m) (k + m) (2 * d + 2) := by
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  intro k m d hkm P hdeg B hB_pos hZ_int r C hC_def hC_cl hC_ne hC_disj hC_sub hC_cov
  let D : Fin r → (Fin (k + m) → M) → Prop := fun t z =>
    C t (fun i => z (Fin.castAdd m i)) ∧
      (∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (k + m) z) P = 0
  have hD_def : ∀ t, DefPred M (k + m) (D t) := fun t =>
    ((hC_def t).comp_fin (Fin.castAdd m)).and
      ((defPred_box hMW B).and (defPred_expPoly_eq_zero hMW P))
  have hD_cl : ∀ t, IsDefClosed hMW (D t) := fun t => by
    refine isDefClosed_and hMW ?_ (isDefClosed_and hMW (isDefClosed_box hMW B) (isDefClosed_expPoly_zero hMW P))
    intro z hz
    apply hC_cl t
    intro ε hε
    obtain ⟨w, hwC, hwz⟩ := hz ε hε
    exact ⟨fun i => w (Fin.castAdd m i), hwC, fun i => hwz (Fin.castAdd m i)⟩
  have hD_ne : ∀ t, ∃ z, D t z := fun t => by
    obtain ⟨x, hx⟩ := hC_ne t
    obtain ⟨y, hyB, hyP⟩ := hC_sub t x hx
    refine ⟨Fin.append x y, ?_, hyB, hyP⟩
    have hL : (fun i => Fin.append x y (Fin.castAdd m i)) = x := funext fun i => Fin.append_left x y i
    rw [hL]; exact hx
  have hD_disj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ z, ¬ (D t₁ z ∧ D t₂ z) := fun t₁ t₂ hne z ⟨h1, h2⟩ =>
    hC_disj t₁ t₂ hne _ ⟨h1.1, h2.1⟩
  have hD_sub : ∀ t z, D t z → (∀ l, |z l| < B) ∧ aeval (expLiftRing (mExp (M := M)) (k + m) z) P = 0 :=
    fun t z ⟨_, hzB, hzP⟩ => ⟨hZ_int z hzB hzP, hzP⟩
  have hD_cov : ∀ z, (∀ l, |z l| ≤ B) → aeval (expLiftRing (mExp (M := M)) (k + m) z) P = 0 → ∃ t, D t z :=
    fun z hzB hzP => by
      obtain ⟨t, ht⟩ := hC_cov z hzB hzP
      exact ⟨t, ht, hzB, hzP⟩
  exact expPoly_unperturbed_clopen_bound hM hkm P hdeg B hB_pos D hD_def hD_cl hD_ne hD_disj hD_sub hD_cov

/-- Helper: `DefPred M 1` for `a ≤ v 0 ∧ v 0 ≤ b`. -/
private lemma defPred_Icc (hM : ModelsMW M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M 1 (fun v : Fin 1 → M => a ≤ v 0 ∧ v 0 ≤ b) := by
  letI := mwField hM; letI := mwLinearOrder hM
  have h1 := DefPred.le_terms hM (n := 1) (m := 1) (.bvar 1) (.bvar 0)
    (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => a)
  have h2 := DefPred.le_terms hM (n := 1) (m := 1) (.bvar 0) (.bvar 1)
    (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt]) rfl rfl (fun _ => b)
  have h1' : DefPred M 1 (fun v => a ≤ v 0) := h1.iff fun v => by
    have hv0 : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => a)) = v 0 := by
      simp [RETerm.eval, List.getD_eq_getElem?_getD]
    have ha : (RETerm.bvar 1).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => a)) = a := by
      simp [RETerm.eval, List.getD_eq_getElem?_getD]
    rw [hv0, ha]
  have h2' : DefPred M 1 (fun v => v 0 ≤ b) := h2.iff fun v => by
    have hv0 : (RETerm.bvar 0).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => b)) = v 0 := by
      simp [RETerm.eval, List.getD_eq_getElem?_getD]
    have hb : (RETerm.bvar 1).eval (M := M) (fun _ => mZero) (List.ofFn v ++ List.ofFn (fun _ : Fin 1 => b)) = b := by
      simp [RETerm.eval, List.getD_eq_getElem?_getD]
    rw [hv0, hb]
  exact h1'.and h2'

/-- Helper: `IsDefClosed` for `a ≤ v 0 ∧ v 0 ≤ b`. -/
private lemma isDefClosed_Icc (hM : ModelsMW M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    IsDefClosed hM (fun v : Fin 1 → M => a ≤ v 0 ∧ v 0 ≤ b) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro v hv
  constructor
  · by_contra hlt; push Not at hlt
    obtain ⟨w, ⟨hwa, _⟩, hwv⟩ := hv ((a - v 0) / 2) (by linarith)
    have h1 := (abs_le.mp (hwv 0)).2
    linarith
  · by_contra hgt; push Not at hgt
    obtain ⟨w, ⟨_, hwb⟩, hwv⟩ := hv ((v 0 - b) / 2) (by linarith)
    have h1 := (abs_le.mp (hwv 0)).1
    linarith

/-- **1D Gap Bound for Bounded Existential Sets**:
In any model `M ⊨ mwSardAxioms`, if `Z = { z ∈ [-B, B]^{1+m} | P(z, e^z) = 0 } ⊆ (-B, B)^{1+m}`
(`deg P ≤ d`) and `S(x) := ∃ y : Fin m → M, (x, y) ∈ Z`, then there do NOT exist
`K = khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)` strictly alternating points
`x_0 < g_0 < x_1 < g_1 < ... < g_{K-1} < x_K` with `x_i ∈ S` and `g_i ∉ S`. -/
theorem expPoly_proj_1d_gap_bound
    (hM : ∀ idx φ, mwSardAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv []) :
    let hMW : ModelsMW M := fun idx φ h =>
      hM (2 * (2 * idx)) φ (mwFullAxioms_subset_mwSardAxioms _ _ (mwAxioms_subset_mwFullAxioms idx φ h))
    letI := mwField hMW; letI := mwLinearOrder hMW
    ∀ {m d : ℕ}
      (P : MvPolynomial (Fin ((1 + m) + (1 + m))) M)
      (_hdeg : P.totalDegree ≤ d)
      (B : M), 0 < B →
      (∀ z : Fin (1 + m) → M, (∀ l, |z l| ≤ B) →
        aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0 → ∀ l, |z l| < B) →
      let S : M → Prop := fun x => ∃ y : Fin m → M,
        (∀ l, |Fin.append (fun _ : Fin 1 => x) y l| ≤ B) ∧
        aeval (expLiftRing (mExp (M := M)) (1 + m) (Fin.append (fun _ : Fin 1 => x) y)) P = 0
      let K := khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)
      ∀ (x : Fin (K + 1) → M) (g : Fin K → M),
        (∀ i : Fin (K + 1), S (x i)) →
        (∀ j : Fin K, ¬ S (g j)) →
        (∀ j : Fin K, x j.castSucc < g j ∧ g j < x j.succ) →
        False := by
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  haveI := mwIsStrictOrderedRing hMW
  intro m d P hdeg B hB_pos hZ_int S K x g hx hg hord
  -- Note `g` is strictly increasing!
  have hg_mono : ∀ {j₁ j₂ : Fin K}, j₁.1 < j₂.1 → g j₁ < g j₂ := by
    intro j₁ j₂ hlt
    have hstep : ∀ (a b : ℕ) (ha : a < K) (hb : b < K), a < b → g ⟨a, ha⟩ < g ⟨b, hb⟩ := by
      intro a b ha hb hab
      induction b with
      | zero => omega
      | succ b ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h1 | h2
          · have hb_lt : b < K := Nat.lt_of_succ_lt hb
            have hgb := (hord ⟨b, hb_lt⟩).2
            have hgb1 := (hord ⟨b + 1, hb⟩).1
            exact lt_trans (ih hb_lt h1) (lt_trans hgb hgb1)
          · subst h2
            have h1 := (hord ⟨a, ha⟩).2
            have h2 := (hord ⟨a + 1, hb⟩).1
            exact lt_trans h1 h2
    exact hstep j₁.1 j₂.1 j₁.2 j₂.2 hlt
  have hS_def : DefPred M 1 (fun v => S (v 0)) := by
    let Z : (Fin (m + 1) → M) → Prop := fun w =>
      let z : Fin (1 + m) → M := fun l =>
        if h : l.1 = 0 then w (Fin.natAdd m 0)
        else w (Fin.castAdd 1 ⟨l.1 - 1, by omega⟩)
      (∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0
    -- Use `DefPred.comp_fin` to swap `(x, y)` to `(y, x)` for `exists_vec m 1`!
    let swap : Fin (1 + m) → Fin (m + 1) := fun l =>
      if h : l.1 = 0 then Fin.natAdd m 0
      else Fin.castAdd 1 ⟨l.1 - 1, by omega⟩
    have hZ_def : DefPred M (m + 1) (fun w =>
        (∀ l, |w (swap l)| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) (fun l => w (swap l))) P = 0) :=
      ((defPred_box hMW B).and (defPred_expPoly_eq_zero hMW P)).comp_fin swap
    refine (DefPred.exists_vec m 1 hZ_def).iff fun v => ?_
    have heq_swap : ∀ (y : Fin m → M), (fun l : Fin (1 + m) => Fin.append y v (swap l)) =
        Fin.append (fun _ : Fin 1 => v 0) y := fun y => by
      ext l
      dsimp only [swap]
      split_ifs with hl0
      · have hl : l = Fin.castAdd m 0 := Fin.ext hl0
        rw [hl, Fin.append_left, Fin.append_right]
      · rw [Fin.append_left]
        have hl : l = Fin.natAdd 1 ⟨l.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hl]
        rw [Fin.append_right]
    constructor
    · rintro ⟨y, hyB, hyP⟩
      refine ⟨y, fun l => ?_, ?_⟩
      · rw [← congr_fun (heq_swap y) l]; exact hyB l
      · rwa [← heq_swap y]
    · rintro ⟨y, hyB, hyP⟩
      refine ⟨y, fun l => ?_, ?_⟩
      · rw [congr_fun (heq_swap y) l]; exact hyB l
      · rwa [heq_swap y]
  have hS_cl : IsDefClosed hMW (fun v : Fin 1 → M => S (v 0)) := by
    have hZ_def : DefPred M (1 + m) (fun z => (∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0) :=
      (defPred_box hMW B).and (defPred_expPoly_eq_zero hMW P)
    have hZ_cl : IsDefClosed hMW (fun z => (∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0) :=
      isDefClosed_and hMW (isDefClosed_box hMW B) (isDefClosed_expPoly_zero hMW P)
    have hZ_bdd : ∃ R : M, ∀ z, ((∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0) → ∀ l, |z l| ≤ R :=
      ⟨B, fun _ hz => hz.1⟩
    have hcl := DefPred.isClosed_proj hMW hZ_def hZ_cl hZ_bdd
    intro v hv
    have hmem := hcl v fun ε hε => by
      obtain ⟨w, ⟨y, hyB, hyP⟩, hwv⟩ := hv ε hε
      have hw : (fun _ : Fin 1 => w 0) = w := funext fun i => by fin_cases i; rfl
      rw [hw] at hyB hyP
      exact ⟨w, ⟨y, hyB, hyP⟩, hwv⟩
    obtain ⟨y, hyB, hyP⟩ := hmem
    have hv_eq : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
    exact ⟨y, hv_eq.symm ▸ hyB, hv_eq.symm ▸ hyP⟩
  -- Define the `K + 1` closed pieces `C t` separated by `g 0 < g 1 < ... < g (K - 1)`!
  let lo : Fin (K + 1) → M := fun t => if h : t.1 = 0 then -B else g ⟨t.1 - 1, by omega⟩
  let hi : Fin (K + 1) → M := fun t => if h : t.1 < K then g ⟨t.1, h⟩ else B
  let C : Fin (K + 1) → (Fin 1 → M) → Prop := fun t v => S (v 0) ∧ lo t ≤ v 0 ∧ v 0 ≤ hi t
  have hC_def : ∀ t, DefPred M 1 (C t) := fun t => hS_def.and (defPred_Icc hMW (lo t) (hi t))
  have hC_cl : ∀ t, IsDefClosed hMW (C t) := fun t => isDefClosed_and hMW hS_cl (isDefClosed_Icc hMW (lo t) (hi t))
  have hC_ne : ∀ t, ∃ v, C t v := fun t => by
    refine ⟨fun _ => x t, hx t, ?_, ?_⟩
    · dsimp only [lo]
      split_ifs with h0
      · obtain ⟨y, hyB, _⟩ := hx t
        have h1 := (abs_le.mp (hyB (Fin.castAdd m 0))).1
        simpa [Fin.append_left] using h1
      · have ht_eq : t = (⟨t.1 - 1, by omega⟩ : Fin K).succ := Fin.ext (by simp; omega)
        conv_rhs => rw [ht_eq]
        exact le_of_lt (hord ⟨t.1 - 1, by omega⟩).2
    · dsimp only [hi]
      split_ifs with hlt
      · have ht_eq : t = (⟨t.1, hlt⟩ : Fin K).castSucc := Fin.ext rfl
        conv_lhs => rw [ht_eq]
        exact le_of_lt (hord ⟨t.1, hlt⟩).1
      · obtain ⟨y, hyB, _⟩ := hx t
        have h1 := (abs_le.mp (hyB (Fin.castAdd m 0))).2
        simpa [Fin.append_left] using h1
  have hC_disj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ v, ¬ (C t₁ v ∧ C t₂ v) := by
    intro t₁ t₂ hne v h12
    wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
    · exact this t₂ t₁ hne.symm ⟨h12.2, h12.1⟩ (by omega)
    rcases h12 with ⟨⟨hSv, hlo1, hhi1⟩, ⟨_, hlo2, hhi2⟩⟩
    have ht1_lt : t₁.1 < K := by omega
    have ht2_ne : t₂.1 ≠ 0 := by omega
    have hhi1' : v 0 ≤ g ⟨t₁.1, ht1_lt⟩ := by dsimp only [hi] at hhi1; rwa [dif_pos ht1_lt] at hhi1
    have hlo2' : g ⟨t₂.1 - 1, by omega⟩ ≤ v 0 := by dsimp only [lo] at hlo2; rwa [dif_neg ht2_ne] at hlo2
    by_cases heq : t₁.1 = t₂.1 - 1
    · have hge : g ⟨t₁.1, ht1_lt⟩ ≤ v 0 := by
        have hidx : (⟨t₂.1 - 1, by omega⟩ : Fin K) = ⟨t₁.1, ht1_lt⟩ := Fin.ext heq.symm
        rwa [hidx] at hlo2'
      have hv_eq : v 0 = g ⟨t₁.1, ht1_lt⟩ := le_antisymm hhi1' hge
      exact hg ⟨t₁.1, ht1_lt⟩ (hv_eq ▸ hSv)
    · have hgt : g ⟨t₁.1, ht1_lt⟩ < g ⟨t₂.1 - 1, by omega⟩ :=
        hg_mono (show (⟨t₁.1, ht1_lt⟩ : Fin K).1 < (⟨t₂.1 - 1, by omega⟩ : Fin K).1 by dsimp; omega)
      linarith
  have hC_sub : ∀ t v, C t v → ∃ y : Fin m → M, (∀ l, |Fin.append v y l| ≤ B) ∧
      aeval (expLiftRing (mExp (M := M)) (1 + m) (Fin.append v y)) P = 0 := fun t v ⟨⟨y, hyB, hyP⟩, _⟩ => by
    have hv_eq : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
    exact ⟨y, hv_eq ▸ hyB, hv_eq ▸ hyP⟩
  have hC_cov : ∀ z : Fin (1 + m) → M, (∀ l, |z l| ≤ B) →
      aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0 →
      ∃ t, C t (fun i => z (Fin.castAdd m i)) := by
    intro z hzB hzP
    have hSz : S (z (Fin.castAdd m 0)) := by
      refine ⟨fun j => z (Fin.natAdd 1 j), ?_, ?_⟩
      · have hzeq : Fin.append (fun _ : Fin 1 => z (Fin.castAdd m 0)) (fun j => z (Fin.natAdd 1 j)) = z := by
          ext l; refine Fin.addCases (fun a => ?_) (fun b => ?_) l
          · fin_cases a; rw [Fin.append_left]; rfl
          · rw [Fin.append_right]
        rwa [hzeq]
      · have hzeq : Fin.append (fun _ : Fin 1 => z (Fin.castAdd m 0)) (fun j => z (Fin.natAdd 1 j)) = z := by
          ext l; refine Fin.addCases (fun a => ?_) (fun b => ?_) l
          · fin_cases a; rw [Fin.append_left]; rfl
          · rw [Fin.append_right]
        rwa [hzeq]
    -- Find the first `j < K` with `z 0 ≤ g j` (or `t = K` if `∀ j, g j < z 0`)!
    by_cases hex : ∃ j : Fin K, z (Fin.castAdd m 0) ≤ g j
    · let j0 : ℕ := Nat.find (show ∃ n : ℕ, ∃ hn : n < K, z (Fin.castAdd m 0) ≤ g ⟨n, hn⟩ from by
        obtain ⟨j, hj⟩ := hex; exact ⟨j.1, j.2, hj⟩)
      obtain ⟨hj0_lt, hj0_le⟩ := Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < K, z (Fin.castAdd m 0) ≤ g ⟨n, hn⟩ from by
        obtain ⟨j, hj⟩ := hex; exact ⟨j.1, j.2, hj⟩)
      refine ⟨⟨j0, by omega⟩, hSz, ?_, ?_⟩
      · dsimp only [lo]
        split_ifs with h0
        · exact (abs_le.mp (hzB (Fin.castAdd m 0))).1
        · have hnot := Nat.find_min (show ∃ n : ℕ, ∃ hn : n < K, z (Fin.castAdd m 0) ≤ g ⟨n, hn⟩ from by
            obtain ⟨j, hj⟩ := hex; exact ⟨j.1, j.2, hj⟩) (show j0 - 1 < j0 by omega)
          push Not at hnot
          exact le_of_lt (hnot (by omega))
      · dsimp only [hi]
        rw [dif_pos hj0_lt]; exact hj0_le
    · push Not at hex
      refine ⟨⟨K, Nat.lt_succ_self K⟩, hSz, ?_, ?_⟩
      · dsimp only [lo]
        split_ifs with h0
        · exact (abs_le.mp (hzB (Fin.castAdd m 0))).1
        · exact le_of_lt (hex ⟨K - 1, by omega⟩)
      · dsimp only [hi]
        rw [dif_neg (Nat.lt_irrefl K)]
        exact (abs_le.mp (hzB (Fin.castAdd m 0))).2
  have hle := expPoly_proj_clopen_bound hM (k := 1) (m := m) (d := d) (by omega) P hdeg B hB_pos
    hZ_int C hC_def hC_cl hC_ne hC_disj hC_sub hC_cov
  omega

end ProjOmin

end FODecide.RealExp
