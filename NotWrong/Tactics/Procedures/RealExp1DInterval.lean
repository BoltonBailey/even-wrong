/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.RealExpProjOmin

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# 1D O-Minimality: Finite Union of Closed Intervals for Bounded `ExpPoly` Projections

Building on `expPoly_proj_1d_gap_bound` (`RealExpProjOmin.lean`), this module proves:
1. **`defClosed_bounded_eq_union_intervals`**: In any `M ⊨ mwAxioms`, any definable closed bounded
   set `S ⊆ (-B, B)` with at most `K` gaps (i.e. no `K + 1` points separated by `K` gaps) equals
   a finite union of `r ≤ K` pairwise disjoint nonempty closed intervals `[a i, b i]` with
   `-B < a 0 ≤ b 0 < a 1 ≤ b 1 < ... < a (r-1) ≤ b (r-1) < B`.
2. **`expPoly_proj_1d_eq_union_intervals`**: In any `M ⊨ mwSardAxioms`, every 1D projection
   `S = π_1(Z) ⊆ (-B, B)` of a bounded `ExpPoly` zero set `Z ⊆ (-B, B)^{1 + m}` of degree `≤ d`
   equals a union of `r ≤ khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)` pairwise disjoint nonempty
   closed intervals.
3. **`expPoly_proj_1d_compl_eq_union_open_intervals`**: The complement `(-B, B) \ S` is a finite
   union of at most `K + 1` open intervals.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial FODecide.Theories

section Interval1D

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Helper: `DefPred` for `fun v : Fin 1 → M => a ≤ v 0`. -/
private lemma defPred_ge_const (hM : ModelsMW M) (a : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M 1 (fun v : Fin 1 → M => a ≤ v 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  refine (DefPred.le_terms hM (n := 1) (m := 1) (.bvar 1) (.bvar 0)
    (by rfl) (by rfl) (by rfl) (by rfl) ![a]).iff fun v => ?_
  simp [RETerm.eval]

/-- Helper: `DefPred` for `fun v : Fin 1 → M => v 0 ≤ b`. -/
private lemma defPred_le_const (hM : ModelsMW M) (b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M 1 (fun v : Fin 1 → M => v 0 ≤ b) := by
  letI := mwField hM; letI := mwLinearOrder hM
  refine (DefPred.le_terms hM (n := 1) (m := 1) (.bvar 0) (.bvar 1)
    (by rfl) (by rfl) (by rfl) (by rfl) ![b]).iff fun v => ?_
  simp [RETerm.eval]

/-- Helper: `DefPred` for `fun v : Fin 1 → M => a < v 0`. -/
private lemma defPred_gt_const (hM : ModelsMW M) (a : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M 1 (fun v : Fin 1 → M => a < v 0) := by
  letI := mwField hM; letI := mwLinearOrder hM
  exact (defPred_le_const hM a).not.iff fun v => not_le

/-- Helper: `DefPred` for `fun v : Fin 2 → M => v 0 ≤ v 1`. -/
private lemma defPred_le_pair (hM : ModelsMW M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M 2 (fun v : Fin 2 → M => v 0 ≤ v 1) := by
  letI := mwField hM; letI := mwLinearOrder hM
  refine (DefPred.le_terms hM (n := 2) (m := 0) (.bvar 0) (.bvar 1)
    (by rfl) (by rfl) (by rfl) (by rfl) Fin.elim0).iff fun v => ?_
  simp [RETerm.eval]

/-- Helper: `DefPred` for `fun v : Fin 1 → M => S (-v 0)` when `DefPred M 1 (fun v => S (v 0))`. -/
private lemma defPred_neg_1d (hM : ModelsMW M) {S : M → Prop}
    (hS : DefPred M 1 (fun v : Fin 1 → M => S (v 0))) :
    letI := mwField hM
    DefPred M 1 (fun v : Fin 1 → M => S (-v 0)) := by
  letI := mwField hM; letI := mwLinearOrder hM
  have hle1 : DefPred M 2 (fun w : Fin 2 → M => w 0 + w 1 ≤ 0) := by
    refine (DefPred.le_terms hM (n := 2) (m := 0) (.add (.bvar 0) (.bvar 1)) .zero
      (by rfl) (by rfl) (by rfl) (by rfl) Fin.elim0).iff fun w => ?_
    simp [RETerm.eval]; rfl
  have hle2 : DefPred M 2 (fun w : Fin 2 → M => 0 ≤ w 0 + w 1) := by
    refine (DefPred.le_terms hM (n := 2) (m := 0) .zero (.add (.bvar 0) (.bvar 1))
      (by rfl) (by rfl) (by rfl) (by rfl) Fin.elim0).iff fun w => ?_
    simp [RETerm.eval]; rfl
  have hsum0 : DefPred M 2 (fun w : Fin 2 → M => w 0 + w 1 = 0) :=
    (hle1.and hle2).iff fun w => ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hS0 : DefPred M 2 (fun w : Fin 2 → M => S (w 0)) :=
    hS.comp_fin (fun _ => (0 : Fin 2))
  refine (DefPred.exists_head (hsum0.and hS0)).iff fun v => ?_
  constructor
  · rintro ⟨u, hu0, hSu⟩
    have hu : u = -v 0 := eq_neg_of_add_eq_zero_left hu0
    rwa [← hu]
  · intro hSneg
    exact ⟨-v 0, neg_add_cancel (v 0), hSneg⟩

/-- Helper: every nonempty definable subset `S ⊆ M` bounded below has a greatest lower bound. -/
private lemma exists_glb_1d (hM : ModelsMW M) {S : M → Prop}
    (hS : DefPred M 1 (fun v : Fin 1 → M => S (v 0)))
    (hne : ∃ x, S x)
    (hbdd : letI := mwField hM; letI := mwLinearOrder hM; ∃ L : M, ∀ x, S x → L ≤ x) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ a : M, (∀ x, S x → a ≤ x) ∧ (∀ b : M, (∀ x, S x → b ≤ x) → b ≤ a) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨L, hL⟩ := hbdd
  have hneg_def : DefPred M 1 (fun v : Fin 1 → M => S (-v 0)) := defPred_neg_1d hM hS
  have hneg_ne : ({ y : M | S (-y) }).Nonempty := ⟨-x0, by simpa using hx0⟩
  have hneg_bdd : BddAbove { y : M | S (-y) } := ⟨-L, fun y hy => by
    have := hL (-y) hy; linarith⟩
  obtain ⟨s, hs_lub⟩ := DefPred.exists_lub hM hneg_def hneg_ne hneg_bdd
  refine ⟨-s, fun x hx => ?_, fun b hb => ?_⟩
  · have := hs_lub.1 (show (-x) ∈ { y : M | S (-y) } by simpa using hx); linarith
  · have := hs_lub.2 (show (-b) ∈ upperBounds { y : M | S (-y) } from fun y hy => by
      have := hb (-y) hy; linarith)
    linarith

/-- Helper: if `S : M → Prop` is definable closed and `a` is its glb, then `S a`. -/
private lemma mem_of_glb_isDefClosed (hM : ModelsMW M) {S : M → Prop}
    (hS_cl : IsDefClosed hM (fun v : Fin 1 → M => S (v 0)))
    (a : M)
    (hlb : letI := mwField hM; letI := mwLinearOrder hM; ∀ x, S x → a ≤ x)
    (hglb : letI := mwField hM; letI := mwLinearOrder hM; ∀ b : M, (∀ x, S x → b ≤ x) → b ≤ a) :
    S a := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hmem : (fun v : Fin 1 → M => S (v 0)) (fun _ => a) := by
    apply hS_cl (fun _ => a)
    intro ε hε
    by_contra hno
    push Not at hno
    have hle : a + ε ≤ a := hglb (a + ε) fun x hx => by
      by_contra hlt
      push Not at hlt
      have hge := hlb x hx
      have habs : |x - a| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
      obtain ⟨j, hj⟩ := hno (fun _ => x) hx
      fin_cases j
      linarith
    linarith
  exact hmem

/-- Helper: `DefPred` for `fun v : Fin 1 → M => a0 ≤ v 0 ∧ v 0 ≤ B ∧ ∀ u, a0 ≤ u → u ≤ v 0 → S u`. -/
private lemma defPred_interval_cover (hM : ModelsMW M) {S : M → Prop}
    (hS : DefPred M 1 (fun v : Fin 1 → M => S (v 0))) (a0 B : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    DefPred M 1 (fun v : Fin 1 → M => a0 ≤ v 0 ∧ v 0 ≤ B ∧ ∀ u, a0 ≤ u → u ≤ v 0 → S u) := by
  letI := mwField hM; letI := mwLinearOrder hM
  have hbad : DefPred M 2 (fun w : Fin 2 → M => a0 ≤ w 0 ∧ w 0 ≤ w 1 ∧ ¬ S (w 0)) :=
    ((defPred_ge_const hM a0).comp_fin (fun _ => (0 : Fin 2))).and
      ((defPred_le_pair hM).and ((hS.not).comp_fin (fun _ => (0 : Fin 2))))
  have hcov : DefPred M 1 (fun v : Fin 1 → M => ∀ u, a0 ≤ u → u ≤ v 0 → S u) :=
    (DefPred.exists_head hbad).not.iff fun v => by
      constructor
      · intro h u hau huv
        by_contra hnu
        exact h ⟨u, hau, huv, hnu⟩
      · intro h ⟨u, hau, huv, hnu⟩
        exact hnu (h u hau huv)
  exact (defPred_ge_const hM a0).and ((defPred_le_const hM B).and hcov)

/-- Helper: if `S` has `[a0, b0] ⊆ S`, gaps arbitrarily close to `b0` on the right, and points of
`S` arbitrarily close to `b0` on the right, then for any `k : ℕ`, there exist `k + 1` points in `S`
separated by `k` gaps not in `S`! -/
private lemma exists_gaps_of_inf_eq_lub (hM : ModelsMW M) {S : M → Prop} (a0 b0 : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a0 ≤ b0 →
    (∀ u, a0 ≤ u → u ≤ b0 → S u) →
    (∀ t, b0 < t → ∃ g, b0 < g ∧ g < t ∧ ¬ S g) →
    (∀ t, b0 < t → ∃ y, b0 < y ∧ y < t ∧ S y) →
    ∀ k : ℕ, ∃ (x : Fin (k + 1) → M) (g : Fin k → M),
      (∀ i, S (x i)) ∧ (∀ j, ¬ S (g j)) ∧
      (∀ j : Fin k, x j.castSucc < g j ∧ g j < x j.succ) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab hcov hgap hpt k
  have hchain : ∀ m : ℕ, ∃ (y : Fin m → M) (h : Fin m → M),
      (∀ j, b0 < h j ∧ h j < y j ∧ ¬ S (h j) ∧ S (y j)) ∧
      (∀ j : Fin m, ∀ hj : j.1 + 1 < m, y j < h ⟨j.1 + 1, hj⟩) := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m ih =>
        obtain ⟨y, h, hyh, hmono⟩ := ih
        let bound : M := if hm : m = 0 then b0 + 1 else h ⟨0, Nat.pos_of_ne_zero hm⟩
        have hbound_gt : b0 < bound := by
          dsimp only [bound]
          split_ifs with hm
          · linarith
          · exact (hyh ⟨0, Nat.pos_of_ne_zero hm⟩).1
        obtain ⟨y0, hb_y0, hy0_lt, hSy0⟩ := hpt bound hbound_gt
        obtain ⟨h0, hb_h0, hh0_y0, hnh0⟩ := hgap y0 hb_y0
        refine ⟨Fin.cons y0 y, Fin.cons h0 h, fun j => ?_, fun j hj => ?_⟩
        · refine Fin.cases ?_ (fun j' => hyh j') j
          exact ⟨hb_h0, hh0_y0, hnh0, hSy0⟩
        · by_cases hj0 : j.1 = 0
          · have hj_eq : j = 0 := Fin.ext hj0
            subst hj_eq
            simp only [Fin.cons_zero]
            have hm0 : m ≠ 0 := by omega
            have h1_eq : (⟨(0 : Fin (m + 1)).1 + 1, hj⟩ : Fin (m + 1)) = (⟨0, Nat.pos_of_ne_zero hm0⟩ : Fin m).succ :=
              Fin.ext rfl
            rw [h1_eq, Fin.cons_succ]
            dsimp only [bound] at hy0_lt
            rwa [dif_neg hm0] at hy0_lt
          · have hj_eq : j = (⟨j.1 - 1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
            conv_lhs => rw [hj_eq]
            rw [Fin.cons_succ]
            have hs_eq : (⟨j.1 + 1, hj⟩ : Fin (m + 1)) = (⟨(j.1 - 1) + 1, by omega⟩ : Fin m).succ :=
              Fin.ext (by simp; omega)
            rw [hs_eq, Fin.cons_succ]
            exact hmono ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
  obtain ⟨y, h, hyh, hmono⟩ := hchain k
  refine ⟨Fin.cons b0 y, h, ?_, fun j => (hyh j).2.2.1, fun j => ?_⟩
  · intro i
    refine Fin.cases (hcov b0 hab le_rfl) (fun j => (hyh j).2.2.2) i
  · constructor
    · by_cases hj0 : j.1 = 0
      · have hj_eq : j.castSucc = 0 := Fin.ext hj0
        rw [hj_eq, Fin.cons_zero]
        exact (hyh j).1
      · have hjlt := j.2
        have hj_eq : j.castSucc = (⟨j.1 - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
        rw [hj_eq, Fin.cons_succ]
        have hj_r : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hj_r]
        exact hmono ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
    · exact (hyh j).2.1

/-- **1D O-Minimality for Definable Closed Bounded Sets with Uniform Gap Bound**:
In any `M ⊨ mwAxioms`, any definable closed set `S ⊆ (-B, B)` with no `K + 1` points separated
by `K` gaps equals a finite union of `r ≤ K` pairwise disjoint nonempty closed intervals `[a i, b i]`. -/
theorem defClosed_bounded_eq_union_intervals (hM : ModelsMW M) (B : M)
    (hB_pos : letI := mwField hM; letI := mwLinearOrder hM; 0 < B) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∀ (K : ℕ) (S : M → Prop),
      DefPred M 1 (fun v : Fin 1 → M => S (v 0)) →
      IsDefClosed hM (fun v : Fin 1 → M => S (v 0)) →
      (∀ x, S x → |x| < B) →
      (¬ ∃ (x : Fin (K + 1) → M) (g : Fin K → M),
        (∀ i, S (x i)) ∧ (∀ j, ¬ S (g j)) ∧
        (∀ j : Fin K, x j.castSucc < g j ∧ g j < x j.succ)) →
      ∃ (r : ℕ) (a b : Fin r → M), r ≤ K ∧
        (∀ i : Fin r, -B < a i ∧ a i ≤ b i ∧ b i < B) ∧
        (∀ i : Fin r, ∀ h : i.1 + 1 < r, b i < a ⟨i.1 + 1, h⟩) ∧
        (∀ x : M, S x ↔ ∃ i : Fin r, a i ≤ x ∧ x ≤ b i) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro K
  induction K with
  | zero =>
      intro S _ _ _ hnogap
      refine ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x => ?_⟩
      constructor
      · intro hx
        exfalso; exact hnogap ⟨fun _ => x, Fin.elim0, fun _ => hx, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ K ih =>
      intro S hS_def hS_cl hS_bdd hnogap
      by_cases hne : ∃ x, S x
      · -- Step 1: `a0 = min S`
        obtain ⟨a0, ha0_lb, ha0_glb⟩ := exists_glb_1d hM hS_def hne
          ⟨-B, fun x hx => le_of_lt (abs_lt.mp (hS_bdd x hx)).1⟩
        have hSa0 : S a0 := mem_of_glb_isDefClosed hM hS_cl a0 ha0_lb ha0_glb
        have ha0_gt : -B < a0 := (abs_lt.mp (hS_bdd a0 hSa0)).1
        -- Step 2: `b0 = sup { t ∈ [a0, B] | [a0, t] ⊆ S }`
        let T : M → Prop := fun t => a0 ≤ t ∧ t ≤ B ∧ ∀ u, a0 ≤ u → u ≤ t → S u
        have hT_def : DefPred M 1 (fun v : Fin 1 → M => T (v 0)) := defPred_interval_cover hM hS_def a0 B
        have hT_a0 : T a0 := ⟨le_rfl, le_of_lt (abs_lt.mp (hS_bdd a0 hSa0)).2, fun u h1 h2 => by
          rw [le_antisymm h2 h1]; exact hSa0⟩
        have hT_ne : ({ t : M | T t }).Nonempty := ⟨a0, hT_a0⟩
        have hT_bdd : BddAbove { t : M | T t } := ⟨B, fun _ ht => ht.2.1⟩
        obtain ⟨b0, hb0_lub⟩ := DefPred.exists_lub hM hT_def hT_ne hT_bdd
        have hb0_ub : ∀ t, T t → t ≤ b0 := fun t ht => hb0_lub.1 ht
        have hb0_least : ∀ u, (∀ t, T t → t ≤ u) → b0 ≤ u := fun u hu => hb0_lub.2 hu
        have hab : a0 ≤ b0 := hb0_ub a0 hT_a0
        have hcov_lt : ∀ u, a0 ≤ u → u < b0 → S u := fun u hau hub => by
          by_contra hnu
          have hle : b0 ≤ u := hb0_least u fun t ht => by
            by_contra hgt; push Not at hgt
            exact hnu (ht.2.2 u hau (le_of_lt hgt))
          linarith
        have hSb0 : S b0 := by
          by_cases heq : a0 = b0
          · rwa [← heq]
          · have hlt : a0 < b0 := lt_of_le_of_ne hab heq
            have hmem : (fun v : Fin 1 → M => S (v 0)) (fun _ => b0) := by
              apply hS_cl (fun _ => b0)
              intro ε hε
              let u : M := max a0 (b0 - ε / 2)
              have hau : a0 ≤ u := le_max_left _ _
              have hub : u < b0 := max_lt hlt (by linarith)
              refine ⟨fun _ => u, hcov_lt u hau hub, fun j => ?_⟩
              fin_cases j
              change |u - b0| ≤ ε
              have hu_ge : b0 - ε / 2 ≤ u := le_max_right _ _
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            exact hmem
        have hcov : ∀ u, a0 ≤ u → u ≤ b0 → S u := fun u hau hub => by
          rcases lt_or_eq_of_le hub with hlt | rfl
          · exact hcov_lt u hau hlt
          · exact hSb0
        have hb0_lt : b0 < B := (abs_lt.mp (hS_bdd b0 hSb0)).2
        -- Maximality of `b0`: every `t > b0` has a gap `g ∈ (b0, t) \ S`!
        have hgap_right : ∀ t, b0 < t → ∃ g, b0 < g ∧ g < t ∧ ¬ S g := by
          intro t hbt
          let m_pt : M := min ((b0 + t) / 2) B
          have hmid_gt : b0 < (b0 + t) / 2 := by linarith
          have hmid_lt : (b0 + t) / 2 < t := by linarith
          have hm_le_B : m_pt ≤ B := min_le_right _ _
          have hm_gt_b0 : b0 < m_pt := lt_min hmid_gt hb0_lt
          have hnotT : ¬ T m_pt := fun h => absurd (hb0_ub m_pt h) (not_le.mpr hm_gt_b0)
          have hnc : ¬ ∀ u, a0 ≤ u → u ≤ m_pt → S u :=
            fun hc => hnotT ⟨le_trans hab (le_of_lt hm_gt_b0), hm_le_B, hc⟩
          push Not at hnc
          obtain ⟨g, hag, hgm, hng⟩ := hnc
          have hbg : b0 < g := by by_contra hle; push Not at hle; exact hng (hcov g hag hle)
          exact ⟨g, hbg, lt_of_le_of_lt (le_trans hgm (min_le_left _ _)) hmid_lt, hng⟩
        -- Step 3: Split on whether `S' = { x | S x ∧ b0 < x }` is empty!
        let S' : M → Prop := fun x => S x ∧ b0 < x
        by_cases hne' : ∃ x, S' x
        · have hS'_def : DefPred M 1 (fun v : Fin 1 → M => S' (v 0)) :=
            hS_def.and (defPred_gt_const hM b0)
          obtain ⟨a1, ha1_lb, ha1_glb⟩ := exists_glb_1d hM hS'_def hne' ⟨b0, fun _ hx => le_of_lt hx.2⟩
          have hb0_le_a1 : b0 ≤ a1 := ha1_glb b0 fun _ hx => le_of_lt hx.2
          have hb0_lt_a1 : b0 < a1 := by
            rcases lt_or_eq_of_le hb0_le_a1 with hlt | heq
            · exact hlt
            · exfalso
              have hpt : ∀ t, b0 < t → ∃ y, b0 < y ∧ y < t ∧ S y := fun t hbt => by
                by_contra hno; push Not at hno
                have hle : t ≤ a1 := ha1_glb t fun x ⟨hSx, hbx⟩ => by
                  by_contra hlt; push Not at hlt; exact hno x hbx hlt hSx
                linarith
              exact hnogap (exists_gaps_of_inf_eq_lub hM a0 b0 hab hcov hgap_right hpt (K + 1))
          have hS'_eq : ∀ x, S' x ↔ S x ∧ a1 ≤ x := fun x =>
            ⟨fun hx => ⟨hx.1, ha1_lb x hx⟩, fun ⟨hSx, hax⟩ => ⟨hSx, lt_of_lt_of_le hb0_lt_a1 hax⟩⟩
          have hS'_cl : IsDefClosed hM (fun v : Fin 1 → M => S' (v 0)) := by
            intro v hv
            have hSv : S (v 0) := hS_cl v fun ε hε => by
              obtain ⟨w, hw, hdist⟩ := hv ε hε; exact ⟨w, hw.1, hdist⟩
            have ha1v : a1 ≤ v 0 := by
              by_contra hlt; push Not at hlt
              obtain ⟨w, hw, hdist⟩ := hv ((a1 - v 0) / 2) (by linarith)
              have hw1 : a1 ≤ w 0 := ha1_lb (w 0) hw
              have hd := hdist 0
              linarith [(abs_le.mp hd).2]
            exact (hS'_eq (v 0)).mpr ⟨hSv, ha1v⟩
          let g0 : M := (b0 + a1) / 2
          have hg0_gt : b0 < g0 := by dsimp only [g0]; linarith
          have hg0_lt : g0 < a1 := by dsimp only [g0]; linarith
          have hng0 : ¬ S g0 := fun hSg0 => absurd (ha1_lb g0 ⟨hSg0, hg0_gt⟩) (not_le.mpr hg0_lt)
          have hnogap' : ¬ ∃ (x : Fin (K + 1) → M) (g : Fin K → M),
              (∀ i, S' (x i)) ∧ (∀ j, ¬ S' (g j)) ∧
              (∀ j : Fin K, x j.castSucc < g j ∧ g j < x j.succ) := by
            rintro ⟨x, g, hx, hg, hord⟩
            apply hnogap
            refine ⟨Fin.cons b0 x, Fin.cons g0 g, ?_, ?_, ?_⟩
            · intro i; exact Fin.cases hSb0 (fun j => (hx j).1) i
            · intro j; refine Fin.cases hng0 (fun j' => ?_) j
              intro hSgj'
              have hgj'_gt : b0 < g j' := lt_trans (hx j'.castSucc).2 (hord j').1
              exact hg j' ⟨hSgj', hgj'_gt⟩
            · intro j; refine Fin.cases ?_ (fun j' => hord j') j
              exact ⟨hg0_gt, lt_of_lt_of_le hg0_lt (ha1_lb (x 0) (hx 0))⟩
          obtain ⟨r', a', b', hr'_le, hab', hsep', hiff'⟩ :=
            ih S' hS'_def hS'_cl (fun x hx => hS_bdd x hx.1) hnogap'
          refine ⟨r' + 1, Fin.cons a0 a', Fin.cons b0 b', Nat.succ_le_succ hr'_le, ?_, ?_, ?_⟩
          · intro i; refine Fin.cases ⟨ha0_gt, hab, hb0_lt⟩ hab' i
          · intro i hi
            by_cases hi0 : i.1 = 0
            · have hi_eq : i = 0 := Fin.ext hi0
              subst hi_eq
              simp only [Fin.cons_zero]
              have h0_eq : (⟨(0 : Fin (r' + 1)).1 + 1, hi⟩ : Fin (r' + 1)) = (⟨0, by omega⟩ : Fin r').succ := rfl
              rw [h0_eq, Fin.cons_succ]
              have hSa'0 : S' (a' ⟨0, by omega⟩) :=
                (hiff' (a' ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, le_rfl, (hab' ⟨0, by omega⟩).2.1⟩
              exact hSa'0.2
            · have hi_eq : i = (⟨i.1 - 1, by omega⟩ : Fin r').succ := Fin.ext (by simp; omega)
              conv_lhs => rw [hi_eq]
              rw [Fin.cons_succ]
              have hs_eq : (⟨i.1 + 1, hi⟩ : Fin (r' + 1)) = (⟨(i.1 - 1) + 1, by omega⟩ : Fin r').succ :=
                Fin.ext (by simp; omega)
              rw [hs_eq, Fin.cons_succ]
              exact hsep' ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
          · intro x; constructor
            · intro hSx
              by_cases hxb : x ≤ b0
              · exact ⟨0, ha0_lb x hSx, hxb⟩
              · push Not at hxb
                obtain ⟨i, hi⟩ := (hiff' x).mp ⟨hSx, hxb⟩
                exact ⟨i.succ, hi⟩
            · rintro ⟨i, hlo, hhi⟩
              refine Fin.cases (fun hlo hhi => hcov x hlo hhi)
                (fun j hlo hhi => ((hiff' x).mpr ⟨j, hlo, hhi⟩).1) i hlo hhi
        · push Not at hne'
          refine ⟨1, fun _ => a0, fun _ => b0, Nat.succ_le_succ (Nat.zero_le K),
            fun _ => ⟨ha0_gt, hab, hb0_lt⟩, fun i hi => by omega, fun x => ?_⟩
          constructor
          · intro hSx
            refine ⟨0, ha0_lb x hSx, ?_⟩
            by_contra hgt; push Not at hgt; exact hne' x ⟨hSx, hgt⟩
          · rintro ⟨_, hlo, hhi⟩; exact hcov x hlo hhi
      · push Not at hne
        refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x => ?_⟩
        exact ⟨fun hx => absurd hx (hne x), fun ⟨i, _⟩ => Fin.elim0 i⟩

/-- **1D O-Minimality for Bounded `ExpPoly` Projections in `mwSardAxioms`**:
For any `M ⊨ mwSardAxioms`, any `P : MvPolynomial (Fin ((1 + m) + (1 + m))) M` of degree `≤ d`,
and `B > 0` such that `Z = { z ∈ [-B, B]^{1+m} | P(z, e^z) = 0 } ⊆ (-B, B)^{1+m}`,
the 1D projection `S = π_1(Z)` equals a finite union of `r ≤ khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)`
pairwise disjoint nonempty closed intervals `[a i, b i] ⊆ (-B, B)`. -/
theorem expPoly_proj_1d_eq_union_intervals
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
      let S : M → Prop := fun x =>
        ∃ y : Fin m → M, (∀ l, |Fin.append (fun _ : Fin 1 => x) y l| ≤ B) ∧
          aeval (expLiftRing (mExp (M := M)) (1 + m) (Fin.append (fun _ : Fin 1 => x) y)) P = 0
      ∃ (r : ℕ) (a b : Fin r → M), r ≤ khovanskiiBound' (1 + m) (1 + m) (2 * d + 2) ∧
        (∀ i : Fin r, -B < a i ∧ a i ≤ b i ∧ b i < B) ∧
        (∀ i : Fin r, ∀ h : i.1 + 1 < r, b i < a ⟨i.1 + 1, h⟩) ∧
        (∀ x : M, S x ↔ ∃ i : Fin r, a i ≤ x ∧ x ≤ b i) := by
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  haveI := mwIsStrictOrderedRing hMW
  intro m d P hdeg B hB_pos hZ_int S
  have hS_def : DefPred M 1 (fun v => S (v 0)) := by
    let swap : Fin (1 + m) → Fin (m + 1) := fun l =>
      if h : l.1 = 0 then Fin.natAdd m 0 else Fin.castAdd 1 ⟨l.1 - 1, by omega⟩
    have hZ_def : DefPred M (m + 1) (fun w =>
        (∀ l, |w (swap l)| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) (fun l => w (swap l))) P = 0) :=
      ((defPred_box hMW B).and (defPred_expPoly_eq_zero hMW P)).comp_fin swap
    refine (DefPred.exists_vec m 1 hZ_def).iff fun v => ?_
    have heq_swap : ∀ (y : Fin m → M), (fun l : Fin (1 + m) => Fin.append y v (swap l)) =
        Fin.append (fun _ : Fin 1 => v 0) y := fun y => by
      ext l; dsimp only [swap]; split_ifs with hl0
      · have hl : l = Fin.castAdd m 0 := Fin.ext hl0
        rw [hl, Fin.append_left, Fin.append_right]
      · rw [Fin.append_left]
        have hl : l = Fin.natAdd 1 ⟨l.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hl]
        rw [Fin.append_right]
    exact ⟨fun ⟨y, hyB, hyP⟩ => ⟨y, fun l => by rw [← congr_fun (heq_swap y) l]; exact hyB l, by rwa [← heq_swap y]⟩,
      fun ⟨y, hyB, hyP⟩ => ⟨y, fun l => by rw [congr_fun (heq_swap y) l]; exact hyB l, by rwa [heq_swap y]⟩⟩
  have hS_cl : IsDefClosed hMW (fun v : Fin 1 → M => S (v 0)) := by
    have hZ_def : DefPred M (1 + m) (fun z => (∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0) :=
      (defPred_box hMW B).and (defPred_expPoly_eq_zero hMW P)
    have hZ_cl : IsDefClosed hMW (fun z => (∀ l, |z l| ≤ B) ∧ aeval (expLiftRing (mExp (M := M)) (1 + m) z) P = 0) :=
      isDefClosed_and hMW (isDefClosed_box hMW B) (isDefClosed_expPoly_zero hMW P)
    have hcl := DefPred.isClosed_proj hMW hZ_def hZ_cl ⟨B, fun _ hz => hz.1⟩
    intro v hv
    have hmem := hcl v fun ε hε => by
      obtain ⟨w, ⟨y, hyB, hyP⟩, hwv⟩ := hv ε hε
      have hw : (fun _ : Fin 1 => w 0) = w := funext fun i => by fin_cases i; rfl
      rw [hw] at hyB hyP; exact ⟨w, ⟨y, hyB, hyP⟩, hwv⟩
    obtain ⟨y, hyB, hyP⟩ := hmem
    have hv_eq : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
    exact ⟨y, hv_eq.symm ▸ hyB, hv_eq.symm ▸ hyP⟩
  have hS_bdd : ∀ x, S x → |x| < B := fun x ⟨y, hyB, hyP⟩ => by
    have h := hZ_int (Fin.append (fun _ : Fin 1 => x) y) hyB hyP (Fin.castAdd m 0)
    simpa [Fin.append_left] using h
  have hnogap : ¬ ∃ (x : Fin (khovanskiiBound' (1 + m) (1 + m) (2 * d + 2) + 1) → M)
      (g : Fin (khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)) → M),
      (∀ i, S (x i)) ∧ (∀ j, ¬ S (g j)) ∧ (∀ j, x j.castSucc < g j ∧ g j < x j.succ) :=
    fun ⟨x, g, hx, hg, hord⟩ => expPoly_proj_1d_gap_bound hM P hdeg B hB_pos hZ_int x g hx hg hord
  exact defClosed_bounded_eq_union_intervals hMW B hB_pos
    (khovanskiiBound' (1 + m) (1 + m) (2 * d + 2)) S hS_def hS_cl hS_bdd hnogap

/-- **Complement of a 1D Bounded `ExpPoly` Projection is a Finite Union of Open Intervals**:
In `(-B, B)`, the complement of `S = π_1(Z)` is a union of at most `r + 1 ≤ K + 1` open intervals
`(lo j, hi j)`! -/
theorem expPoly_proj_1d_compl_eq_union_open_intervals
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
      let S : M → Prop := fun x =>
        ∃ y : Fin m → M, (∀ l, |Fin.append (fun _ : Fin 1 => x) y l| ≤ B) ∧
          aeval (expLiftRing (mExp (M := M)) (1 + m) (Fin.append (fun _ : Fin 1 => x) y)) P = 0
      ∃ (r : ℕ) (lo hi : Fin (r + 1) → M), r ≤ khovanskiiBound' (1 + m) (1 + m) (2 * d + 2) ∧
        (∀ x : M, (-B < x ∧ x < B ∧ ¬ S x) ↔ ∃ j : Fin (r + 1), lo j < x ∧ x < hi j) := by
  intro hMW
  letI := mwField hMW; letI := mwLinearOrder hMW
  haveI := mwIsStrictOrderedRing hMW
  intro m d P hdeg B hB_pos hZ_int S
  obtain ⟨r, a, b, hr_le, hab, hsep, hiff⟩ := expPoly_proj_1d_eq_union_intervals hM P hdeg B hB_pos hZ_int
  let lo : Fin (r + 1) → M := fun j => if h : j.1 = 0 then -B else b ⟨j.1 - 1, by omega⟩
  let hi : Fin (r + 1) → M := fun j => if h : j.1 < r then a ⟨j.1, h⟩ else B
  have ha_mono : ∀ i₁ i₂ : Fin r, i₁.1 < i₂.1 → b i₁ < a i₂ := by
    intro i₁ i₂ hlt
    have hstep : ∀ k : ℕ, ∀ hk : i₁.1 + k + 1 < r, b i₁ < a ⟨i₁.1 + k + 1, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; exact hsep i₁ hk
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := (hab ⟨i₁.1 + k + 1, by omega⟩).2.1
          have h3 := hsep ⟨i₁.1 + k + 1, by omega⟩ hk
          exact lt_trans (lt_of_lt_of_le h1 h2) h3
    have hi2_eq : i₂ = ⟨i₁.1 + (i₂.1 - i₁.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi2_eq]
    exact hstep (i₂.1 - i₁.1 - 1) (by omega)
  refine ⟨r, lo, hi, hr_le, fun x => ?_⟩
  constructor
  · rintro ⟨hxlo, hxhi, hnS⟩
    by_cases hex : ∃ i : Fin r, x < a i
    · let i0 : ℕ := Nat.find (show ∃ n : ℕ, ∃ hn : n < r, x < a ⟨n, hn⟩ from by
        obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩)
      obtain ⟨hi0_lt, hi0_gt⟩ := Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < r, x < a ⟨n, hn⟩ from by
        obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩)
      refine ⟨⟨i0, by omega⟩, ?_, ?_⟩
      · dsimp only [lo]
        split_ifs with h0
        · exact hxlo
        · have hnot := Nat.find_min (show ∃ n : ℕ, ∃ hn : n < r, x < a ⟨n, hn⟩ from by
            obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩) (show i0 - 1 < i0 by omega)
          push Not at hnot
          have hge : a ⟨i0 - 1, by omega⟩ ≤ x := hnot (by omega)
          by_contra hle; push Not at hle
          exact hnS ((hiff x).mpr ⟨⟨i0 - 1, by omega⟩, hge, hle⟩)
      · dsimp only [hi]; rw [dif_pos hi0_lt]; exact hi0_gt
    · push Not at hex
      refine ⟨⟨r, Nat.lt_succ_self r⟩, ?_, ?_⟩
      · dsimp only [lo]
        split_ifs with h0
        · exact hxlo
        · have hge : a ⟨r - 1, by omega⟩ ≤ x := hex ⟨r - 1, by omega⟩
          by_contra hle; push Not at hle
          exact hnS ((hiff x).mpr ⟨⟨r - 1, by omega⟩, hge, hle⟩)
      · dsimp only [hi]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxhi
  · rintro ⟨j, hlo, hhi⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [lo] at hlo
      split_ifs at hlo with h0
      · exact hlo
      · exact lt_trans (lt_of_lt_of_le (hab ⟨j.1 - 1, by omega⟩).1 (hab ⟨j.1 - 1, by omega⟩).2.1) hlo
    · dsimp only [hi] at hhi
      split_ifs at hhi with hlt
      · exact lt_trans hhi (lt_of_le_of_lt (hab ⟨j.1, hlt⟩).2.1 (hab ⟨j.1, hlt⟩).2.2)
      · exact hhi
    · intro hSx
      obtain ⟨i, hai, hbi⟩ := (hiff x).mp hSx
      by_cases hij : i.1 < j.1
      · have hj0 : j.1 ≠ 0 := by omega
        dsimp only [lo] at hlo; rw [dif_neg hj0] at hlo
        by_cases heq : i.1 = j.1 - 1
        · have hi_eq : i = ⟨j.1 - 1, by omega⟩ := Fin.ext heq
          rw [hi_eq] at hbi; linarith
        · have hlt := ha_mono i ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
          linarith [(hab ⟨j.1 - 1, by omega⟩).2.1]
      · have hjlt : j.1 < r := by omega
        dsimp only [hi] at hhi; rw [dif_pos hjlt] at hhi
        by_cases heq : i.1 = j.1
        · have hi_eq : i = ⟨j.1, hjlt⟩ := Fin.ext heq
          rw [hi_eq] at hai; linarith
        · have hlt := ha_mono ⟨j.1, hjlt⟩ i (by dsimp; omega)
          linarith [(hab ⟨j.1, hjlt⟩).2.1]

end Interval1D

end FODecide.RealExp
