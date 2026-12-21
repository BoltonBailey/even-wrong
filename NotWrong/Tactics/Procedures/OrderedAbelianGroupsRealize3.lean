/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsRealize2

/-!
# Ordered Abelian Groups — Realization Part 3: Convex Subgroups, Cuts, and Master Valuation Lemma

Characterizes all convex subgroups `CSub (OAGModel F hP hE hD)` in terms of downward-closed cuts of
`JumpPt col`, classifies jumps (`IsJump`) and discrete jumps (`IsDiscreteAt`), proves the Master
Valuation Lemma for `ReducedRep`, and shows that non-spine Dedekind cuts have no `p`-jump dimension.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open FODecide.ColoredOrders

section RealizeCuts

variable {P : List ℕ} {E D : ℕ} {S : Type} [LinearOrder S]
  {col : S → Fin (numColors P.length E D)}
  {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime} {hE : 1 ≤ E} {hD : 1 ≤ D}

/-- Every `ReducedRep` evaluates into `RealizeGroup F hD`. -/
theorem ReducedRep.eval_mem {F : ForestData P E D S col} {hD : 1 ≤ D}
    (rep : ReducedRep F hD) : rep.eval ∈ RealizeGroup F hD := by
  unfold ReducedRep.eval
  apply (RealizeGroup F hD).add_mem
  · exact (RealizeGroup F hD).sum_mem fun j _ => singleGerm_mem_realizeGroup j (rep.val0_mem j)
  · exact (RealizeGroup F hD).sum_mem fun κ hκ =>
      (RealizeGroup F hD).zsmul_mem (genW_mem_realizeGroup κ (rep.rs_valid κ hκ)) _

/-! ### Leading Index and Leading Value of Nonzero Elements of `OAGModel` -/

/-- Canonical leading jump of a nonzero element `g : OAGModel F hP hE hD`. -/
noncomputable def leadIdx (g : OAGModel F hP hE hD) (hg : g ≠ 0) :
    JumpPt (P := P) (E := E) (D := D) col :=
  (exists_leading_term hP hE g.mem (fun h => hg (OAGModel.ext h))).choose

/-- Canonical leading value of a nonzero element `g : OAGModel F hP hE hD`. -/
noncomputable def leadVal (g : OAGModel F hP hE hD) (hg : g ≠ 0) :
    ArchVec (1 + P.length * D) :=
  (exists_leading_term hP hE g.mem (fun h => hg (OAGModel.ext h))).choose_spec.choose

theorem leadVal_mem (g : OAGModel F hP hE hD) (hg : g ≠ 0) :
    leadVal g hg ∈ jumpSubgroup P E D (ptSpec col (leadIdx g hg).1) :=
  (exists_leading_term hP hE g.mem (fun h => hg (OAGModel.ext h))).choose_spec.choose_spec.1

theorem leadVal_ne_zero (g : OAGModel F hP hE hD) (hg : g ≠ 0) :
    leadVal g hg ≠ 0 :=
  (exists_leading_term hP hE g.mem (fun h => hg (OAGModel.ext h))).choose_spec.choose_spec.2.1

theorem leadData_spec (g : OAGModel F hP hE hD) (hg : g ≠ 0) :
    ∃ (f : ℕ → JumpPt (P := P) (E := E) (D := D) col → ArchVec (1 + P.length * D)),
      g.val = GermSeq.mk f ∧
      ∃ N0 : ℕ, ∀ N ≥ N0, f N (leadIdx g hg) = leadVal g hg ∧
        ∀ j, leadIdx g hg < j → f N j = 0 :=
  (exists_leading_term hP hE g.mem (fun h => hg (OAGModel.ext h))).choose_spec.choose_spec.2.2

theorem lead_eq_of_spec {g : OAGModel F hP hE hD} (hg : g ≠ 0)
    {j : JumpPt (P := P) (E := E) (D := D) col} {v : ArchVec (1 + P.length * D)} (hv : v ≠ 0)
    {f : ℕ → JumpPt (P := P) (E := E) (D := D) col → ArchVec (1 + P.length * D)}
    (hf : g.val = GermSeq.mk f) {N0 : ℕ}
    (hN0 : ∀ N ≥ N0, f N j = v ∧ ∀ j', j < j' → f N j' = 0) :
    leadIdx g hg = j ∧ leadVal g hg = v := by
  obtain ⟨f1, hf1, N1, hN1⟩ := leadData_spec g hg
  exact leading_term_unique (F := F) (hD := hD) (leadVal_ne_zero g hg) hv hf1 hf hN1 hN0

theorem isPos_iff_leadVal_pos {g : OAGModel F hP hE hD} (hg : g ≠ 0) :
    OAGModel.isPos g ↔ 0 < leadVal g hg := by
  constructor
  · rintro ⟨j, v, f, hv, hf, N0, hN0⟩
    have ⟨_, hv_eq⟩ := lead_eq_of_spec hg (ne_of_gt hv) hf hN0
    rwa [hv_eq]
  · intro hv
    obtain ⟨f, hf, N0, hN0⟩ := leadData_spec g hg
    exact ⟨leadIdx g hg, leadVal g hg, f, hv, hf, N0, hN0⟩

theorem zero_lt_iff_isPos (g : OAGModel F hP hE hD) :
    0 < g ↔ OAGModel.isPos g := by
  change OAGModel.isPos (g - 0) ↔ OAGModel.isPos g
  rw [sub_zero]

theorem zero_lt_iff_leadVal_pos {g : OAGModel F hP hE hD} (hg : g ≠ 0) :
    0 < g ↔ 0 < leadVal g hg := by
  rw [zero_lt_iff_isPos, isPos_iff_leadVal_pos hg]

/-- Helper: `OAGModel.val` preserves `0, +, -, nsmul, zsmul`. -/
@[simp] theorem OAGModel.val_zero : (0 : OAGModel F hP hE hD).val = 0 := rfl
@[simp] theorem OAGModel.val_add (a b : OAGModel F hP hE hD) : (a + b).val = a.val + b.val := rfl
@[simp] theorem OAGModel.val_neg (a : OAGModel F hP hE hD) : (-a).val = -a.val := rfl
@[simp] theorem OAGModel.val_sub (a b : OAGModel F hP hE hD) : (a - b).val = a.val - b.val := rfl

@[simp] theorem OAGModel.val_nsmul (n : ℕ) (a : OAGModel F hP hE hD) :
    (n • a).val = n • a.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, OAGModel.val_add, ih]

@[simp] theorem OAGModel.val_zsmul (c : ℤ) (a : OAGModel F hP hE hD) :
    (c • a).val = c • a.val := by
  cases c with
  | ofNat n => simpa using OAGModel.val_nsmul n a
  | negSucc n => simp [negSucc_zsmul]

/-- Single-jump element of `OAGModel F hP hE hD`. -/
noncomputable def singleElem (F : ForestData P E D S col) (hP : ∀ p ∈ P, p.Prime)
    (hE : 1 ≤ E) (hD : 1 ≤ D)
    (j : JumpPt (P := P) (E := E) (D := D) col) (v : ArchVec (1 + P.length * D))
    (hv : v ∈ jumpSubgroup P E D (ptSpec col j.1)) : OAGModel F hP hE hD :=
  ⟨singleGerm j v, singleGerm_mem_realizeGroup j hv⟩

/-- Standard positive unit element at jump `j`. -/
noncomputable def jumpUnit (F : ForestData P E D S col) (hP : ∀ p ∈ P, p.Prime)
    (hE : 1 ≤ E) (hD : 1 ≤ D)
    (j : JumpPt (P := P) (E := E) (D := D) col) : OAGModel F hP hE hD :=
  singleElem F hP hE hD j (ArchVec.unit (zeroCoord (kP := P.length) (D := D)))
    (unit_zero_mem_jumpSubgroup P E D _)

theorem singleElem_ne_zero {j : JumpPt (P := P) (E := E) (D := D) col}
    {v : ArchVec (1 + P.length * D)} {hv : v ∈ jumpSubgroup P E D (ptSpec col j.1)}
    (hv0 : v ≠ 0) : singleElem F hP hE hD j v hv ≠ 0 := by
  intro h
  have hval : singleGerm j v = 0 := congrArg OAGModel.val h
  obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 hval
  have h0 := congrFun (hN0 N0 (le_refl N0)) j
  simp only [↓reduceIte] at h0
  exact hv0 h0

theorem lead_singleElem {j : JumpPt (P := P) (E := E) (D := D) col}
    {v : ArchVec (1 + P.length * D)} {hv : v ∈ jumpSubgroup P E D (ptSpec col j.1)}
    (hv0 : v ≠ 0) :
    leadIdx (singleElem F hP hE hD j v hv) (singleElem_ne_zero hv0) = j ∧
    leadVal (singleElem F hP hE hD j v hv) (singleElem_ne_zero hv0) = v := by
  classical
  exact lead_eq_of_spec (singleElem_ne_zero hv0) hv0 rfl (N0 := 0) (fun _ _ =>
    ⟨by simp, fun j' hj' => by simp [ne_of_gt hj']⟩)

theorem jumpUnit_ne_zero (j : JumpPt (P := P) (E := E) (D := D) col) :
    jumpUnit F hP hE hD j ≠ 0 :=
  singleElem_ne_zero (ne_of_gt (ArchVec.unit_pos _))

theorem jumpUnit_pos (j : JumpPt (P := P) (E := E) (D := D) col) :
    0 < jumpUnit F hP hE hD j := by
  rw [zero_lt_iff_leadVal_pos (jumpUnit_ne_zero j)]
  unfold jumpUnit
  rw [(lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).2]
  exact ArchVec.unit_pos _

theorem lead_congr {a b : OAGModel F hP hE hD} (hab : a = b) (ha : a ≠ 0) :
    leadIdx a ha = leadIdx b (hab ▸ ha) ∧ leadVal a ha = leadVal b (hab ▸ ha) := by
  subst hab; exact ⟨rfl, rfl⟩

theorem leadIdx_neg {g : OAGModel F hP hE hD} (hg : g ≠ 0) :
    leadIdx (-g) (neg_ne_zero.2 hg) = leadIdx g hg ∧
    leadVal (-g) (neg_ne_zero.2 hg) = -leadVal g hg := by
  obtain ⟨f, hf, N0, hN0⟩ := leadData_spec g hg
  refine lead_eq_of_spec (neg_ne_zero.2 hg) (neg_ne_zero.2 (leadVal_ne_zero g hg))
    (f := fun N => -f N) ?_ (N0 := N0) (fun N hN => ?_)
  · rw [OAGModel.val_neg, hf, GermSeq.mk_neg]
  · exact ⟨by simp [(hN0 N hN).1], fun j' hj' => by simp [(hN0 N hN).2 j' hj']⟩

theorem leadIdx_abs {g : OAGModel F hP hE hD} (hg : g ≠ 0) :
    leadIdx |g| (abs_ne_zero.2 hg) = leadIdx g hg ∧
    leadVal |g| (abs_ne_zero.2 hg) = |leadVal g hg| := by
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · have hneg : |g| = -g := abs_of_neg hlt
    have hv_neg : leadVal g hg < 0 := by
      by_contra hge; push Not at hge
      have hpos : 0 < leadVal g hg := lt_of_le_of_ne hge (Ne.symm (leadVal_ne_zero g hg))
      exact not_lt_of_gt hlt ((zero_lt_iff_leadVal_pos hg).2 hpos)
    have h1 := leadIdx_neg hg
    have h2 := lead_congr hneg (abs_ne_zero.2 hg)
    exact ⟨h2.1.trans h1.1, by rw [abs_of_neg hv_neg]; exact h2.2.trans h1.2⟩
  · have hpos : |g| = g := abs_of_pos hgt
    have hv_pos : 0 < leadVal g hg := (zero_lt_iff_leadVal_pos hg).1 hgt
    have h2 := lead_congr hpos (abs_ne_zero.2 hg)
    exact ⟨h2.1, by rw [abs_of_pos hv_pos]; exact h2.2⟩

theorem leadIdx_nsmul {g : OAGModel F hP hE hD} (hg : g ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ hng : n • g ≠ 0, leadIdx (n • g) hng = leadIdx g hg ∧
      leadVal (n • g) hng = n • leadVal g hg := by
  have hv_ne : n • leadVal g hg ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne (leadVal_ne_zero g hg) with hlt | hgt
    · have := nsmul_pos (neg_pos.2 hlt) hn
      rw [smul_neg, h0, neg_zero] at this; exact lt_irrefl _ this
    · have := nsmul_pos hgt hn; rw [h0] at this; exact lt_irrefl _ this
  obtain ⟨f, hf, N0, hN0⟩ := leadData_spec g hg
  have hng : n • g ≠ 0 := by
    intro h0
    have hval : GermSeq.mk (fun N => n • f N) = 0 := by
      rw [← GermSeq.nsmul_mk, ← hf, ← OAGModel.val_nsmul, h0]; rfl
    obtain ⟨N1, hN1⟩ := GermSeq.eq_iff.1 hval
    have := congrFun (hN1 (max N0 N1) (le_max_right _ _)) (leadIdx g hg)
    simp only [Pi.smul_apply, (hN0 _ (le_max_left _ _)).1] at this
    exact hv_ne this
  refine ⟨hng, lead_eq_of_spec hng hv_ne (f := fun N => n • f N) ?_ (N0 := N0) (fun N hN => ?_)⟩
  · rw [OAGModel.val_nsmul, hf, GermSeq.nsmul_mk]
  · exact ⟨by simp [(hN0 N hN).1], fun j' hj' => by simp [(hN0 N hN).2 j' hj']⟩

theorem leadIdx_add_le {a b : OAGModel F hP hE hD} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    leadIdx (a + b) hab ≤ max (leadIdx a ha) (leadIdx b hb) := by
  obtain ⟨fa, hfa, Na, hNa⟩ := leadData_spec a ha
  obtain ⟨fb, hfb, Nb, hNb⟩ := leadData_spec b hb
  obtain ⟨fab, hfab, Nab, hNab⟩ := leadData_spec (a + b) hab
  have hsum : GermSeq.mk fab = GermSeq.mk (fun N => fa N + fb N) := by
    rw [← hfab, OAGModel.val_add, hfa, hfb, GermSeq.mk_add]
  obtain ⟨N3, hN3⟩ := GermSeq.eq_iff.1 hsum
  by_contra hgt; push Not at hgt
  let N := max (max Na Nb) (max Nab N3)
  have h1 := (hNab N (le_trans (le_max_left _ _) (le_max_right _ _))).1
  have h2 := congrFun (hN3 N (le_trans (le_max_right _ _) (le_max_right _ _))) (leadIdx (a + b) hab)
  have ha0 := (hNa N (le_trans (le_max_left _ _) (le_max_left _ _))).2 _ (lt_of_le_of_lt (le_max_left _ _) hgt)
  have hb0 := (hNb N (le_trans (le_max_right _ _) (le_max_left _ _))).2 _ (lt_of_le_of_lt (le_max_right _ _) hgt)
  rw [h1] at h2; simp [ha0, hb0] at h2
  exact leadVal_ne_zero (a + b) hab h2

theorem lt_of_leadIdx_lt_pos {a b : OAGModel F hP hE hD} (ha : a ≠ 0) (hb : b ≠ 0)
    (hbp : 0 < b) (hlt : leadIdx a ha < leadIdx b hb) : a < b := by
  change OAGModel.isPos (b - a)
  obtain ⟨fa, hfa, Na, hNa⟩ := leadData_spec a ha
  obtain ⟨fb, hfb, Nb, hNb⟩ := leadData_spec b hb
  refine ⟨leadIdx b hb, leadVal b hb, fun N => fb N - fa N, (zero_lt_iff_leadVal_pos hb).1 hbp,
    ?_, max Na Nb, fun N hN => ?_⟩
  · rw [OAGModel.val_sub, hfb, hfa, GermSeq.mk_sub]
  · have hNa' := hNa N (le_trans (le_max_left _ _) hN)
    have hNb' := hNb N (le_trans (le_max_right _ _) hN)
    exact ⟨by simp [hNb'.1, hNa'.2 (leadIdx b hb) hlt],
      fun j' hj' => by simp [hNb'.2 j' hj', hNa'.2 j' (lt_trans hlt hj')]⟩

theorem nsmul_abs_lt_of_leadIdx_lt {a b : OAGModel F hP hE hD} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : leadIdx a ha < leadIdx b hb) (n : ℕ) : n • |a| < |b| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [abs_pos.2 hb]
  · obtain ⟨hna, hidx, _⟩ := leadIdx_nsmul (abs_ne_zero.2 ha) (Nat.ne_of_gt hn)
    apply lt_of_leadIdx_lt_pos hna (abs_ne_zero.2 hb) (abs_pos.2 hb)
    rw [hidx, (leadIdx_abs ha).1, (leadIdx_abs hb).1]
    exact hlt

theorem exists_nsmul_gt_of_leadIdx_eq {a b : OAGModel F hP hE hD} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : leadIdx a ha = leadIdx b hb) : ∃ n : ℕ, |b| < n • |a| := by
  have hva_pos : 0 < |leadVal a ha| := abs_pos.2 (leadVal_ne_zero a ha)
  obtain ⟨n, hn⟩ := ArchVec.archimedean (b := |leadVal b hb|) hva_pos
  have hn_ne : n ≠ 0 := by
    rintro rfl; simp at hn; exact not_lt_of_ge (abs_nonneg _) hn
  refine ⟨n, ?_⟩
  change OAGModel.isPos (n • |a| - |b|)
  obtain ⟨hna, hidx_na, hval_na⟩ := leadIdx_nsmul (abs_ne_zero.2 ha) hn_ne
  obtain ⟨fa, hfa, Na, hNa⟩ := leadData_spec (n • |a|) hna
  obtain ⟨fb, hfb, Nb, hNb⟩ := leadData_spec |b| (abs_ne_zero.2 hb)
  have hidx_eq : leadIdx (n • |a|) hna = leadIdx |b| (abs_ne_zero.2 hb) := by
    rw [hidx_na, (leadIdx_abs ha).1, (leadIdx_abs hb).1, heq]
  have hdiff_pos : 0 < leadVal (n • |a|) hna - leadVal |b| (abs_ne_zero.2 hb) := by
    rw [hval_na, (leadIdx_abs ha).2, (leadIdx_abs hb).2]
    exact sub_pos.2 hn
  refine ⟨leadIdx |b| (abs_ne_zero.2 hb), leadVal (n • |a|) hna - leadVal |b| (abs_ne_zero.2 hb),
    fun N => fa N - fb N, hdiff_pos, ?_, max Na Nb, fun N hN => ?_⟩
  · rw [OAGModel.val_sub, hfa, hfb, GermSeq.mk_sub]
  · have hNa' := hNa N (le_trans (le_max_left _ _) hN)
    have hNb' := hNb N (le_trans (le_max_right _ _) hN)
    rw [hidx_eq] at hNa'
    exact ⟨by simp [hNa'.1, hNb'.1], fun j' hj' => by simp [hNa'.2 j' hj', hNb'.2 j' hj']⟩

/-! ### Convex Subgroups and Dedekind Cuts of `JumpPt col` -/

/-- Every convex subgroup `H : CSub (OAGModel F hP hE hD)` is determined by which `jumpUnit j` lie in `H`! -/
theorem mem_csub_iff_jumpUnit_mem (H : CSub (OAGModel F hP hE hD)) (g : OAGModel F hP hE hD) :
    g ∈ H ↔ g = 0 ∨ ∃ hg : g ≠ 0, jumpUnit F hP hE hD (leadIdx g hg) ∈ H := by
  constructor
  · intro hgH
    by_cases hg0 : g = 0
    · exact Or.inl hg0
    · right; refine ⟨hg0, ?_⟩
      have heq : leadIdx g hg0 = leadIdx (jumpUnit F hP hE hD (leadIdx g hg0)) (jumpUnit_ne_zero _) :=
        ((lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1).symm
      obtain ⟨n, hn⟩ := exists_nsmul_gt_of_leadIdx_eq hg0 (jumpUnit_ne_zero (leadIdx g hg0)) heq
      have habs : |g| ∈ H := by
        rcases le_or_gt 0 g with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact H.neg_mem hgH
      have hna : n • |g| ∈ H := H.nsmul_mem habs n
      have hpos := jumpUnit_pos (F := F) (hP := hP) (hE := hE) (hD := hD) (leadIdx g hg0)
      rw [abs_of_pos hpos] at hn
      exact H.convex' (le_of_lt hpos) (le_of_lt hn) hna
  · rintro (rfl | ⟨hg0, hjH⟩)
    · exact H.zero_mem
    · have heq : leadIdx (jumpUnit F hP hE hD (leadIdx g hg0)) (jumpUnit_ne_zero _) = leadIdx g hg0 :=
        (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
      obtain ⟨n, hn⟩ := exists_nsmul_gt_of_leadIdx_eq (jumpUnit_ne_zero (leadIdx g hg0)) hg0 heq
      have hpos := jumpUnit_pos (F := F) (hP := hP) (hE := hE) (hD := hD) (leadIdx g hg0)
      rw [abs_of_pos hpos] at hn
      have hnj : n • jumpUnit F hP hE hD (leadIdx g hg0) ∈ H := H.nsmul_mem hjH n
      have habs : |g| ∈ H := H.convex' (abs_nonneg g) (le_of_lt hn) hnj
      rcases le_or_gt 0 g with h | h
      · rwa [abs_of_nonneg h] at habs
      · rw [abs_of_neg h] at habs; simpa using H.neg_mem habs

theorem csub_le_iff_jumpUnit (H1 H2 : CSub (OAGModel F hP hE hD)) :
    H1 ≤ H2 ↔ ∀ j : JumpPt (P := P) (E := E) (D := D) col,
      jumpUnit F hP hE hD j ∈ H1 → jumpUnit F hP hE hD j ∈ H2 := by
  constructor
  · intro h j hj; exact h _ hj
  · intro h g hg
    rw [mem_csub_iff_jumpUnit_mem] at hg ⊢
    rcases hg with rfl | ⟨hg0, hj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hg0, h _ hj⟩

theorem jumpUnit_mem_of_lt (H : CSub (OAGModel F hP hE hD))
    {j1 j2 : JumpPt (P := P) (E := E) (D := D) col} (hlt : j1 < j2)
    (hj2 : jumpUnit F hP hE hD j2 ∈ H) : jumpUnit F hP hE hD j1 ∈ H := by
  have h1 := jumpUnit_pos (F := F) (hP := hP) (hE := hE) (hD := hD) j1
  have h2 := jumpUnit_pos (F := F) (hP := hP) (hE := hE) (hD := hD) j2
  have hlt_u : jumpUnit F hP hE hD j1 < jumpUnit F hP hE hD j2 := by
    apply lt_of_leadIdx_lt_pos (jumpUnit_ne_zero j1) (jumpUnit_ne_zero j2) h2
    have hidx1 : leadIdx (jumpUnit F hP hE hD j1) (jumpUnit_ne_zero j1) = j1 :=
      (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
    have hidx2 : leadIdx (jumpUnit F hP hE hD j2) (jumpUnit_ne_zero j2) = j2 :=
      (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
    rw [hidx1, hidx2]; exact hlt
  exact H.convex' (le_of_lt h1) (le_of_lt hlt_u) hj2

/-- The convex subgroup `cutOf x := {g | g = 0 ∨ (leadIdx g).1 < x}` for `x : S`. -/
noncomputable def cutOf (F : ForestData P E D S col) (hP : ∀ p ∈ P, p.Prime)
    (hE : 1 ≤ E) (hD : 1 ≤ D) (x : S) : CSub (OAGModel F hP hE hD) where
  toAddSubgroup :=
    { carrier := { g | g = 0 ∨ ∃ hg : g ≠ 0, (leadIdx g hg).1 < x }
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        by_cases hab : a + b = 0
        · exact Or.inl hab
        · right; refine ⟨hab, ?_⟩
          rcases ha with rfl | ⟨ha0, hax⟩
          · simp only [zero_add] at hab ⊢
            rcases hb with rfl | ⟨hb0, hbx⟩
            · exact absurd rfl hab
            · exact hbx
          · rcases hb with rfl | ⟨hb0, hbx⟩
            · simp only [add_zero] at hab ⊢; exact hax
            · have hle := leadIdx_add_le ha0 hb0 hab
              exact lt_of_le_of_lt hle (max_lt hax hbx)
      neg_mem' := by
        intro a ha
        rcases ha with rfl | ⟨ha0, hax⟩
        · exact Or.inl neg_zero
        · right; refine ⟨neg_ne_zero.2 ha0, ?_⟩
          rw [(leadIdx_neg ha0).1]; exact hax }
  convex' := by
    intro b a ha hab hb
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right; refine ⟨ha0, ?_⟩
      rcases hb with rfl | ⟨hb0, hbx⟩
      · exact absurd (le_antisymm hab ha) ha0
      · have hle : leadIdx a ha0 ≤ leadIdx b hb0 := by
          by_contra hgt; push Not at hgt
          have hba := lt_of_leadIdx_lt_pos hb0 ha0 (lt_of_le_of_ne ha (Ne.symm ha0)) hgt
          exact not_lt_of_ge hab hba
        exact lt_of_le_of_lt hle hbx

theorem mem_cutOf_iff (x : S) (g : OAGModel F hP hE hD) :
    g ∈ cutOf F hP hE hD x ↔ g = 0 ∨ ∃ hg : g ≠ 0, (leadIdx g hg).1 < x := Iff.rfl

theorem jumpUnit_mem_cutOf_iff (x : S) (j : JumpPt (P := P) (E := E) (D := D) col) :
    jumpUnit F hP hE hD j ∈ cutOf F hP hE hD x ↔ j.1 < x := by
  rw [mem_cutOf_iff]
  have hidx : leadIdx (jumpUnit F hP hE hD j) (jumpUnit_ne_zero j) = j :=
    (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
  constructor
  · rintro (h0 | ⟨hg, hlt⟩)
    · exact absurd h0 (jumpUnit_ne_zero j)
    · rwa [hidx] at hlt
  · intro hlt
    right; refine ⟨jumpUnit_ne_zero j, ?_⟩
    rwa [hidx]

/-- `cutOf` is an order embedding `S ↪o CSub (OAGModel F hP hE hD)` (using Axiom 2)! -/
theorem cutOf_le_iff (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) {x y : S} :
    cutOf F hP hE hD x ≤ cutOf F hP hE hD y ↔ x ≤ y := by
  rw [csub_le_iff_jumpUnit]
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    obtain ⟨z, hzJ, hlo, hhi⟩ := hf.jump_between y x hlt
    have hzx : jumpUnit F hP hE hD ⟨z, hzJ⟩ ∈ cutOf F hP hE hD x :=
      (jumpUnit_mem_cutOf_iff x ⟨z, hzJ⟩).2 hhi
    have hzy := (jumpUnit_mem_cutOf_iff y ⟨z, hzJ⟩).1 (h ⟨z, hzJ⟩ hzx)
    exact not_lt_of_ge hlo hzy
  · intro hle j hj
    rw [jumpUnit_mem_cutOf_iff] at hj ⊢
    exact lt_of_lt_of_le hj hle

theorem cutOf_lt_iff (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) {x y : S} :
    cutOf F hP hE hD x < cutOf F hP hE hD y ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, cutOf_le_iff hf, cutOf_le_iff hf]

theorem cutOf_injective (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) :
    Function.Injective (cutOf F hP hE hD) := fun _ _ h =>
  le_antisymm ((cutOf_le_iff hf).1 (le_of_eq h)) ((cutOf_le_iff hf).1 (le_of_eq h.symm))

theorem archLower_eq_cutOf {g : OAGModel F hP hE hD} (hg : g ≠ 0) :
    archLower g = cutOf F hP hE hD (leadIdx g hg).1 := by
  apply le_antisymm
  · rw [csub_le_iff_jumpUnit]; intro j hj
    rw [jumpUnit_mem_cutOf_iff]
    by_contra hge; push Not at hge
    rcases hj with h0 | ⟨H, hgH, hjH⟩
    · exact jumpUnit_ne_zero j h0
    · apply hgH; rw [mem_csub_iff_jumpUnit_mem]; right; refine ⟨hg, ?_⟩
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hj_eq : leadIdx g hg = j := Subtype.ext heq; rwa [hj_eq]
      · exact jumpUnit_mem_of_lt H hlt hjH
  · apply le_archLower_of_not_mem
    rw [mem_cutOf_iff]; rintro (h0 | ⟨_, hlt⟩)
    · exact hg h0
    · exact lt_irrefl _ hlt

theorem isJump_iff_exists_jumpPt (H : CSub (OAGModel F hP hE hD)) :
    IsJump H ↔ ∃ j : JumpPt (P := P) (E := E) (D := D) col, H = cutOf F hP hE hD j.1 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨leadIdx d hd, archLower_eq_cutOf hd⟩
  · rintro ⟨j, rfl⟩
    refine ⟨jumpUnit F hP hE hD j, jumpUnit_ne_zero j, ?_⟩
    have hidx : leadIdx (jumpUnit F hP hE hD j) (jumpUnit_ne_zero j) = j :=
      (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
    rw [archLower_eq_cutOf (jumpUnit_ne_zero j), hidx]

theorem isJump_cutOf_iff (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) (x : S) :
    IsJump (cutOf F hP hE hD x) ↔ (ptSpec (P := P) (E := E) (D := D) col x).isJump = true := by
  rw [isJump_iff_exists_jumpPt]
  constructor
  · rintro ⟨j, hj⟩
    have hEq : x = j.1 := cutOf_injective hf hj
    rw [hEq]; exact j.2
  · intro hJ; exact ⟨⟨x, hJ⟩, rfl⟩

/-- Discrete jump characterization: `IsDiscreteAt (cutOf j.1) ↔ (ptSpec col j.1).isDisc = true`! -/
theorem isDiscreteAt_cutOf_iff (j : JumpPt (P := P) (E := E) (D := D) col) :
    IsDiscreteAt (cutOf F hP hE hD j.1) ↔
      (ptSpec (P := P) (E := E) (D := D) col j.1).isDisc = true := by
  classical
  constructor
  · rintro ⟨e, he_pos, he_not, he_min⟩
    by_contra hnd
    have hnd' : (ptSpec (P := P) (E := E) (D := D) col j.1).isDisc = false := by
      cases hc : (ptSpec (P := P) (E := E) (D := D) col j.1).isDisc
      · rfl
      · exact absurd hc hnd
    -- Construct `x = singleElem j ((1 / (2 * n)) • e_0)` with `0 < x < e` and `x ∉ cutOf j.1`!
    have he_ne : e ≠ 0 := ne_of_gt he_pos
    have hje_le : j ≤ leadIdx e he_ne := by
      by_contra hlt; push Not at hlt
      exact he_not ((mem_cutOf_iff j.1 e).2 (Or.inr ⟨he_ne, hlt⟩))
    -- Pick `n ≥ 1` so `e_0 < n • leadVal e` (if `j = leadIdx e`) or `n = 1` (if `j < leadIdx e`)
    have hv_e_pos : 0 < leadVal e he_ne := (zero_lt_iff_leadVal_pos he_ne).1 he_pos
    obtain ⟨n, hn⟩ := ArchVec.archimedean (b := ArchVec.unit (zeroCoord (kP := P.length) (D := D))) hv_e_pos
    let q : ℚ := 1 / (2 * (n + 1 : ℚ))
    have hq_pos : (0 : ℚ) < q := by positivity
    let v : ArchVec (1 + P.length * D) := fun c => q * ArchVec.unit (zeroCoord (kP := P.length) (D := D)) c
    have hv_mem : v ∈ jumpSubgroup P E D (ptSpec col j.1) := by
      change (if (ptSpec col j.1).isDisc then _ else _)
      rw [if_neg (by simp [hnd'])]
      intro pIdx i
      have h0 : v (coordIdx pIdx i) = 0 := by
        dsimp only [v]; rw [ArchVec.unit_apply_ne (coordIdx_ne_zero pIdx i), mul_zero]
      rw [h0]; split_ifs
      · exact Nat.coprime_one_left _
      · rfl
    have hv_eq_smul : (2 * (n + 1)) • v = ArchVec.unit (zeroCoord (kP := P.length) (D := D)) := by
      funext c
      change ((2 * (n + 1) : ℕ) : ℚ) * (q * ArchVec.unit zeroCoord c) = ArchVec.unit zeroCoord c
      dsimp only [q]; push_cast; field_simp
    have hv_pos : 0 < v := by
      by_contra hle; push Not at hle
      have h0 : (2 * (n + 1)) • v ≤ 0 := nsmul_nonpos hle _
      rw [hv_eq_smul] at h0
      exact not_lt_of_ge h0 (ArchVec.unit_pos _)
    let x := singleElem F hP hE hD j v hv_mem
    have hx_ne : x ≠ 0 := singleElem_ne_zero (ne_of_gt hv_pos)
    have hx_pos : 0 < x := by
      rw [zero_lt_iff_leadVal_pos hx_ne, (lead_singleElem (ne_of_gt hv_pos)).2]; exact hv_pos
    have hx_not : x ∉ cutOf F hP hE hD j.1 := by
      rw [mem_cutOf_iff]; rintro (h0 | ⟨_, hlt⟩)
      · exact hx_ne h0
      · rw [(lead_singleElem (ne_of_gt hv_pos)).1] at hlt; exact lt_irrefl _ hlt
    -- Show `2 • x < e`, so `0 < e - x` and `leadIdx (e - x) ≥ j`, hence `e - x ∉ cutOf j.1`!
    have h2x_lt_e : x + x < e := by
      rcases eq_or_lt_of_le hje_le with heq_j | hlt_j
      · -- `leadIdx e = j`: `v + v = (2 • v) < leadVal e` since `(n + 1) • (2 • v) = e_0 < n • leadVal e < (n + 1) • leadVal e`!
        have h2v_lt : v + v < leadVal e he_ne := by
          by_contra hge; push Not at hge
          have h1 : (n + 1) • leadVal e he_ne ≤ (n + 1) • (v + v) := nsmul_le_nsmul_right hge (n + 1)
          have h2 : (n + 1) • (v + v) = ArchVec.unit (zeroCoord (kP := P.length) (D := D)) := by
            rw [← two_nsmul, ← mul_nsmul', show (n + 1) * 2 = 2 * (n + 1) by ring, hv_eq_smul]
          rw [h2] at h1
          have h3 : n • leadVal e he_ne < (n + 1) • leadVal e he_ne := by
            rw [succ_nsmul]; exact lt_add_of_pos_right _ hv_e_pos
          exact not_lt_of_ge h1 (lt_trans hn h3)
        change OAGModel.isPos (e - (x + x))
        obtain ⟨fe, hfe, Ne, hNe⟩ := leadData_spec e he_ne
        have hxx_val : (x + x).val = singleGerm j (v + v) := by
          rw [OAGModel.val_add]; exact (singleGerm_add j v v).symm
        refine ⟨j, leadVal e he_ne - (v + v), fun N j' => fe N j' - (if j' = j then v + v else 0),
          sub_pos.2 h2v_lt, ?_, Ne, fun N hN => ?_⟩
        · rw [OAGModel.val_sub, hfe, hxx_val]; unfold singleGerm; rw [GermSeq.mk_sub]; rfl
        · have hNe' := hNe N hN; rw [← heq_j] at hNe'
          exact ⟨by simp [hNe'.1], fun j' hj' => by simp [hNe'.2 j' hj', ne_of_gt hj']⟩
      · have h2x_ne : x + x ≠ 0 := ne_of_gt (add_pos hx_pos hx_pos)
        have h2x_eq : x + x = singleElem F hP hE hD j (v + v) ((jumpSubgroup P E D _).add_mem hv_mem hv_mem) :=
          OAGModel.ext (singleGerm_add j v v).symm
        apply lt_of_leadIdx_lt_pos h2x_ne he_ne he_pos
        have hidx : leadIdx (x + x) h2x_ne = j := by
          have h1 := lead_congr h2x_eq h2x_ne
          exact h1.1.trans (lead_singleElem (ne_of_gt (add_pos hv_pos hv_pos))).1
        rw [hidx]; exact hlt_j
    rcases he_min x hx_pos hx_not with hle0 | hmem
    · exact not_lt_of_ge hle0 (sub_pos.2 (lt_trans (lt_add_of_pos_right x hx_pos) h2x_lt_e))
    · have hx_lt : x < e - x := lt_sub_iff_add_lt.2 h2x_lt_e
      exact hx_not ((cutOf F hP hE hD j.1).convex' (le_of_lt hx_pos) (le_of_lt hx_lt) hmem)
  · intro hdisc
    refine ⟨jumpUnit F hP hE hD j, jumpUnit_pos j, ?_, fun x hx_pos hx_not => ?_⟩
    · rw [jumpUnit_mem_cutOf_iff]; exact lt_irrefl _
    · have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hj_le : j ≤ leadIdx x hx_ne := by
        by_contra hlt; push Not at hlt
        exact hx_not ((mem_cutOf_iff j.1 x).2 (Or.inr ⟨hx_ne, hlt⟩))
      rcases eq_or_lt_of_le hj_le with heq | hlt
      · -- `leadIdx x = j`: since `isDisc = true`, `leadVal x = m • e_0` with `m ≥ 1`!
        have hv_mem := leadVal_mem x hx_ne
        rw [← heq] at hv_mem
        change (if (ptSpec (P := P) (E := E) (D := D) col j.1).isDisc then _ else _) at hv_mem
        rw [if_pos hdisc] at hv_mem
        have hv_pos : 0 < leadVal x hx_ne := (zero_lt_iff_leadVal_pos hx_ne).1 hx_pos
        let sgn : ℤ := if 0 < ArchVec.unitRaw (zeroCoord (kP := P.length) (D := D)) then 1 else -1
        have hsgn_sq : (sgn : ℚ) * (sgn : ℚ) = 1 := by
          dsimp only [sgn]; split_ifs <;> norm_num
        have hunit_zero : ArchVec.unit (zeroCoord (kP := P.length) (D := D)) zeroCoord = (sgn : ℚ) := by
          dsimp only [ArchVec.unit, sgn]; split_ifs
          · simp [ArchVec.unitRaw]
          · change -(ArchVec.unitRaw zeroCoord zeroCoord) = -1; simp [ArchVec.unitRaw]
        let mInt : ℤ := (leadVal x hx_ne zeroCoord).num * sgn
        have hv_eq_int : leadVal x hx_ne = mInt •
            ArchVec.unit (zeroCoord (kP := P.length) (D := D)) := by
          funext c
          change leadVal x hx_ne c = (mInt : ℚ) * ArchVec.unit zeroCoord c
          by_cases hc : c = zeroCoord
          · subst hc
            have hq : leadVal x hx_ne zeroCoord = ((leadVal x hx_ne zeroCoord).num : ℚ) := by
              conv_lhs => rw [← Rat.num_div_den (leadVal x hx_ne zeroCoord)]
              rw [hv_mem.1, Nat.cast_one, div_one]
            calc leadVal x hx_ne zeroCoord
                = ((leadVal x hx_ne zeroCoord).num : ℚ) := hq
              _ = ((leadVal x hx_ne zeroCoord).num : ℚ) * ((sgn : ℚ) * (sgn : ℚ)) := by rw [hsgn_sq, mul_one]
              _ = (mInt : ℚ) * ArchVec.unit zeroCoord zeroCoord := by rw [hunit_zero]; dsimp only [mInt]; push_cast; ring
          · rw [ArchVec.unit_apply_ne hc, mul_zero]; exact hv_mem.2 c (fun h0 => hc (Fin.ext h0))
        have hm_pos : 0 < mInt := by
          by_contra hle; push Not at hle
          have h0 : 0 ≤ -(leadVal x hx_ne) := by
            rw [hv_eq_int, ← neg_zsmul]
            exact zsmul_nonneg (le_of_lt (ArchVec.unit_pos _)) (by omega)
          exact not_lt_of_ge (neg_nonneg.1 h0) hv_pos
        rcases eq_or_lt_of_le (show (1 : ℤ) ≤ mInt by omega) with hm1 | hm2
        · -- `m = 1`: `leadVal x = e_0`, so `jumpUnit j - x ∈ cutOf j.1`!
          right; rw [mem_cutOf_iff]
          by_cases h0 : jumpUnit F hP hE hD j - x = 0
          · exact Or.inl h0
          · right; refine ⟨h0, ?_⟩
            obtain ⟨fx, hfx, Nx, hNx⟩ := leadData_spec x hx_ne
            obtain ⟨fd, hfd, Nd, hNd⟩ := leadData_spec (jumpUnit F hP hE hD j - x) h0
            have hsub : GermSeq.mk fd = GermSeq.mk (fun N j' =>
                (if j' = j then ArchVec.unit (zeroCoord (kP := P.length) (D := D)) else 0) - fx N j') := by
              rw [← hfd, OAGModel.val_sub, hfx]
              have hu : (jumpUnit F hP hE hD j).val = GermSeq.mk (fun _ j' =>
                  if j' = j then ArchVec.unit (zeroCoord (kP := P.length) (D := D)) else 0) := rfl
              rw [hu, GermSeq.mk_sub]; rfl
            obtain ⟨N3, hN3⟩ := GermSeq.eq_iff.1 hsub
            by_contra hge; push Not at hge
            let N := max (max Nx Nd) N3
            have h1 := (hNd N (le_trans (le_max_right _ _) (le_max_left _ _))).1
            have h2 := congrFun (hN3 N (le_max_right _ _)) (leadIdx _ h0)
            rw [h1] at h2
            rcases eq_or_lt_of_le hge with heq_d | hlt_d
            · have hNx' := (hNx N (le_trans (le_max_left _ _) (le_max_left _ _))).1
              rw [← heq] at hNx'
              have hEq_j : leadIdx (jumpUnit F hP hE hD j - x) h0 = j := Subtype.ext heq_d.symm
              rw [hEq_j, if_pos rfl, hNx', hv_eq_int, ← hm1, one_zsmul, sub_self] at h2
              exact leadVal_ne_zero _ h0 h2
            · have hNx' := (hNx N (le_trans (le_max_left _ _) (le_max_left _ _))).2 (leadIdx _ h0)
                (by rw [← heq]; exact hlt_d)
              have hne_j : leadIdx (jumpUnit F hP hE hD j - x) h0 ≠ j := fun h => ne_of_gt hlt_d (congrArg Subtype.val h)
              rw [if_neg hne_j, hNx', sub_zero] at h2
              exact leadVal_ne_zero _ h0 h2
        · -- `m ≥ 2`: `jumpUnit j < x`, so `jumpUnit j - x ≤ 0`!
          left; apply le_of_lt; rw [sub_neg]
          change OAGModel.isPos (x - jumpUnit F hP hE hD j)
          obtain ⟨fx, hfx, Nx, hNx⟩ := leadData_spec x hx_ne
          have hdiff_pos : 0 < leadVal x hx_ne - ArchVec.unit (zeroCoord (kP := P.length) (D := D)) := by
            rw [hv_eq_int]
            have : mInt • ArchVec.unit (zeroCoord (kP := P.length) (D := D)) -
                ArchVec.unit (zeroCoord (kP := P.length) (D := D)) =
                (mInt - 1) • ArchVec.unit (zeroCoord (kP := P.length) (D := D)) := by
              rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
            rw [this]; exact zsmul_pos (ArchVec.unit_pos _) (by omega)
          refine ⟨j, leadVal x hx_ne - ArchVec.unit (zeroCoord (kP := P.length) (D := D)),
            fun N j' => fx N j' - (if j' = j then ArchVec.unit (zeroCoord (kP := P.length) (D := D)) else 0),
            hdiff_pos, ?_, Nx, fun N hN => ?_⟩
          · rw [OAGModel.val_sub, hfx]
            have hu : (jumpUnit F hP hE hD j).val = GermSeq.mk (fun _ j' =>
                if j' = j then ArchVec.unit (zeroCoord (kP := P.length) (D := D)) else 0) := rfl
            rw [hu, GermSeq.mk_sub]; rfl
          · have hNx' := hNx N hN; rw [← heq] at hNx'
            exact ⟨by simp [hNx'.1], fun j' hj' => by simp [hNx'.2 j' hj', ne_of_gt hj']⟩
      · left; apply le_of_lt; rw [sub_neg]
        apply lt_of_leadIdx_lt_pos (jumpUnit_ne_zero j) hx_ne hx_pos
        have hidx : leadIdx (jumpUnit F hP hE hD j) (jumpUnit_ne_zero j) = j :=
          (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
        rw [hidx]; exact hlt

/-! ### Master Valuation Lemma for `ReducedRep` -/

/-- For any `κ' ≠ κ0` with `F.depth κ' ≥ F.depth κ0`, `wFin d κ' r' s' (F.jAnc κ0 m) = 0`! -/
theorem wFin_at_jAnc_eq_zero_of_depth_ge {F : ForestData P E D S col} {hD : 1 ≤ D} :
    ∀ (d : ℕ) (κ' κ0 : GenKey (P := P) (E := E) (D := D) col) (r' s' m : ℕ),
      F.depth κ0 ≤ F.depth κ' → κ' ≠ κ0 →
      wFin F hD d κ' r' s' (F.jAnc κ0 m) = 0
  | 0, _, _, _, _, _, _, _ => rfl
  | d + 1, κ', κ0, r', s', m, hdep, hne => by
    unfold wFin; dsimp only
    split_ifs with hex hJ heq
    · exfalso
      have hzeq := F.z_eq_jAnc_of_jump κ' hex.choose hJ
      have hj_eq : F.jAnc κ0 m = F.jAnc κ' hex.choose :=
        Subtype.ext (le_antisymm hex.choose_spec.2.2 (hzeq ▸ hex.choose_spec.2.1))
      exact hne (F.jAnc_inj hj_eq).1.symm
    · exfalso; exact hne (F.jAnc_inj heq).1.symm
    · have hnj : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex.choose)).isJump = false := by
        cases hc : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex.choose)).isJump
        · rfl
        · exact absurd hc hJ
      have hch_dep : F.depth κ0 < F.depth (F.childKey hD κ' hex.choose hnj) := by
        rw [F.childKey_depth hD κ' hex.choose hnj]; omega
      have hch_ne : F.childKey hD κ' hex.choose hnj ≠ κ0 := fun h => by rw [h] at hch_dep; omega
      rw [wFin_at_jAnc_eq_zero_of_depth_ge d (F.childKey hD κ' hex.choose hnj) κ0 1 0 m (le_of_lt hch_dep) hch_ne,
          smul_zero]
    · rfl

/-- If `pathCoeff d κ r s κ_tgt ≠ 0` (with `d ≥ 1`), then `(F.jAnc κ_tgt m).1 < (F.jAnc κ m').1`
    for the chosen step `m'` and every `m`! -/
theorem pathCoeff_ne_zero_jAnc_lt {F : ForestData P E D S col} {hD : 1 ≤ D} :
    ∀ (d : ℕ) (κ κ_tgt : GenKey (P := P) (E := E) (D := D) col) (r s : ℕ),
      1 ≤ d → pathCoeff F hD d κ r s κ_tgt ≠ 0 →
      ∃ m' ≥ r, F.z κ m' ≤ κ_tgt.1.1 ∧ ∀ m, (F.jAnc κ_tgt m).1 < (F.jAnc κ m').1
  | 0, _, _, _, _, hd, _ => by omega
  | 1, κ, κ_tgt, r, s, _, hne => by
    unfold pathCoeff at hne; dsimp only at hne
    split_ifs at hne with hex hJ
    · exact absurd rfl hne
    · have hnj : (ptSpec (P := P) (E := E) (D := D) col (F.z κ hex.choose)).isJump = false := by
        cases hc : (ptSpec (P := P) (E := E) (D := D) col (F.z κ hex.choose)).isJump
        · rfl
        · exact absurd hc hJ
      have hEq : F.childKey hD κ hex.choose hnj = κ_tgt := by
        by_contra hne_k; simp [pathCoeff, hne_k] at hne
      refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, fun m => ?_⟩
      have hlt := F.childKey_jAnc_lt hD κ hex.choose hnj m
      rwa [hEq] at hlt
    · exact absurd rfl hne
  | d + 2, κ, κ_tgt, r, s, _, hne => by
    unfold pathCoeff at hne; dsimp only at hne
    split_ifs at hne with hex hJ
    · exact absurd rfl hne
    · have hnj : (ptSpec (P := P) (E := E) (D := D) col (F.z κ hex.choose)).isJump = false := by
        cases hc : (ptSpec (P := P) (E := E) (D := D) col (F.z κ hex.choose)).isJump
        · rfl
        · exact absurd hc hJ
      have hne' : pathCoeff F hD (d + 1) (F.childKey hD κ hex.choose hnj) 1 0 κ_tgt ≠ 0 :=
        fun h0 => hne (by simp [h0])
      obtain ⟨m1, _, _, hlt1⟩ := pathCoeff_ne_zero_jAnc_lt (d + 1) (F.childKey hD κ hex.choose hnj) κ_tgt 1 0 (by omega) hne'
      refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, fun m => ?_⟩
      exact lt_trans (hlt1 m) (F.childKey_jAnc_lt hD κ hex.choose hnj m1)
    · exact absurd rfl hne

/-- If `F.depth κ' < F.depth κ0` and `d' = F.depth κ0 - F.depth κ' ≥ 1`, then
    `wFin (d' + d0) κ' r' s' (F.jAnc κ0 m) = (pathCoeff d' κ' r' s' κ0) • wFin d0 κ0 1 0 (F.jAnc κ0 m)`! -/
theorem wFin_at_jAnc_of_depth_lt {F : ForestData P E D S col} {hD : 1 ≤ D} :
    ∀ (d' d0 : ℕ) (κ' κ0 : GenKey (P := P) (E := E) (D := D) col) (r' s' m : ℕ),
      1 ≤ d' → F.depth κ0 = F.depth κ' + d' → 1 ≤ m →
      wFin F hD (d' + d0) κ' r' s' (F.jAnc κ0 m) =
        (pathCoeff F hD d' κ' r' s' κ0) • wFin F hD d0 κ0 1 0 (F.jAnc κ0 m)
  | 0, _, _, _, _, _, _, hd', _, _ => by omega
  | d' + 1, d0, κ', κ0, r', s', m, _, hdep, hm => by
    have hκ_ne : κ' ≠ κ0 := fun h => by rw [h] at hdep; omega
    by_cases hex' : ∃ m' ≥ r', F.z κ' m' ≤ (F.jAnc κ0 m).1 ∧ (F.jAnc κ0 m).1 ≤ (F.jAnc κ' m').1
    · -- `F.jAnc κ0 m ∈ [F.z κ' m', F.jAnc κ' m']`: show `F.z κ' m' ≤ κ0.1.1 < F.jAnc κ' m'` too!
      have hne_anc : F.jAnc κ0 m ≠ F.jAnc κ' hex'.choose := fun h => hκ_ne (F.jAnc_inj h).1.symm
      have hlt_anc : (F.jAnc κ0 m).1 < (F.jAnc κ' hex'.choose).1 :=
        lt_of_le_of_ne hex'.choose_spec.2.2 (fun h => hne_anc (Subtype.ext h))
      have h1 := (F.nested_iff (Or.inl hκ_ne)).2 ⟨hex'.choose_spec.2.1, hlt_anc⟩
      have hlo_κ0 : F.z κ' hex'.choose ≤ κ0.1.1 := by
        by_contra hlt_k; push Not at hlt_k
        have hst_ne : F.stepIdx κ' hex'.choose ≠ F.stepIdx κ0 m := fun hs => hκ_ne (F.stepIdx_inj _ _ _ _ hs).1
        rcases lt_or_gt_of_ne hst_ne with hst | hst
        · have := F.disjoint_intervals κ' hex'.choose κ0 m (Or.inl hκ_ne) hst hlt_k
          exact not_lt_of_ge hex'.choose_spec.2.1 this
        · have := F.disjoint_intervals κ0 m κ' hex'.choose (Or.inl hκ_ne.symm) hst (lt_of_lt_of_le (F.z_gt κ' hex'.choose) h1.1)
          exact not_lt_of_ge (le_of_lt hlt_anc) (lt_of_lt_of_le this (F.z_le_jAnc κ0 m))
      have hhi_κ0 : κ0.1.1 < (F.jAnc κ' hex'.choose).1 :=
        lt_trans (lt_of_lt_of_le (F.z_gt κ0 m) (F.z_le_jAnc κ0 m)) hlt_anc
      have hex : ∃ m' ≥ r', F.z κ' m' ≤ κ0.1.1 ∧ κ0.1.1 < (F.jAnc κ' m').1 :=
        ⟨hex'.choose, hex'.choose_spec.1, hlo_κ0, hhi_κ0⟩
      have hch : hex.choose = hex'.choose := by
        by_contra hne_m
        exact F.interval_disjoint_same κ' hne_m ⟨hex.choose_spec.2.1, le_of_lt hex.choose_spec.2.2⟩
          ⟨hlo_κ0, le_of_lt hhi_κ0⟩
      have hnj_m : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex'.choose)).isJump = false := by
        cases hJ : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex'.choose)).isJump
        · rfl
        · exfalso
          have hzeq := F.z_eq_jAnc_of_jump κ' hex'.choose hJ
          exact not_lt_of_ge (hzeq ▸ hlo_κ0) hhi_κ0
      rw [show (d' + 1) + d0 = (d' + d0) + 1 by omega]
      conv_lhs => unfold wFin
      conv_rhs => unfold pathCoeff
      simp only [hex, hex', ↓reduceDIte, hch, hnj_m, Bool.false_eq_true, ↓reduceDIte, hne_anc, ↓reduceIte]
      have hdep' : F.depth κ0 = F.depth (F.childKey hD κ' hex'.choose hnj_m) + d' := by
        rw [F.childKey_depth hD κ' hex'.choose hnj_m]; omega
      cases d' with
      | zero =>
        simp only [Nat.zero_add] at hdep' ⊢
        by_cases hch_eq : F.childKey hD κ' hex'.choose hnj_m = κ0
        · rw [hch_eq]; simp [pathCoeff]
        · rw [wFin_at_jAnc_eq_zero_of_depth_ge d0 (F.childKey hD κ' hex'.choose hnj_m) κ0 1 0 m (by omega) hch_eq,
              smul_zero]
          simp [pathCoeff, hch_eq]
      | succ d'' =>
        rw [wFin_at_jAnc_of_depth_lt (d'' + 1) d0 (F.childKey hD κ' hex'.choose hnj_m) κ0 1 0 m (by omega) hdep' hm,
            ← mul_smul]
    · -- `¬ hex'`: LHS is 0, and `pathCoeff` MUST be 0 by `pathCoeff_ne_zero_jAnc_lt`!
      have hpc0 : pathCoeff F hD (d' + 1) κ' r' s' κ0 = 0 := by
        by_contra hne_pc
        obtain ⟨m', hm', hlo', hlt'⟩ := pathCoeff_ne_zero_jAnc_lt (d' + 1) κ' κ0 r' s' (by omega) hne_pc
        exact hex' ⟨m', hm', le_trans hlo' (le_of_lt (lt_of_lt_of_le (F.z_gt κ0 m) (F.z_le_jAnc κ0 m))),
          le_of_lt (hlt' m)⟩
      rw [show (d' + 1) + d0 = (d' + d0) + 1 by omega]
      conv_lhs => unfold wFin
      simp only [hex', ↓reduceDIte, hpc0, zero_smul]

/-- For `d ≥ 1` and `s + 1 ≤ r`, EVERY prime `q ∈ P` divides `pathCoeff d κ r s κ_tgt`! -/
theorem dvd_pathCoeff_of_pos {F : ForestData P E D S col} {hD : 1 ≤ D}
    (d : ℕ) (hd : 1 ≤ d) (κ κ_tgt : GenKey (P := P) (E := E) (D := D) col)
    {r s : ℕ} (hrs : s + 1 ≤ r) (qIdx : Fin P.length) :
    (P[qIdx.val]'qIdx.isLt) ∣ pathCoeff F hD d κ r s κ_tgt := by
  cases d with
  | zero => omega
  | succ d =>
    unfold pathCoeff; dsimp only
    split_ifs with hex hJ
    · exact dvd_zero _
    · have hm : s + 1 ≤ hex.choose := le_trans hrs hex.choose_spec.1
      apply dvd_mul_of_dvd_left
      by_cases hq : κ.1.2.1 = qIdx
      · have hp_eq : P[κ.1.2.1.val]'κ.1.2.1.isLt = P[qIdx.val]'qIdx.isLt := by
          congr 1; exact congrArg Fin.val hq
        rw [hp_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
      · exact dvd_mul_of_dvd_right (dvd_trans (dvd_Qother_of_ne κ.1.2.1 qIdx (Ne.symm hq))
          (dvd_pow_self _ (by omega))) _
    · exact dvd_zero _

/-- Even stronger: if `κ_ch = F.childKey hD κ_p m_p hnj_p`, then for EVERY `κ'` with
    `F.depth κ' < F.depth κ_ch` and `d' = F.depth κ_ch - F.depth κ'`,
    `p_p ^ (κ_p.k + 1) ∣ pathCoeff d' κ' r' s' κ_ch`! -/
theorem pow_dvd_pathCoeff_child {F : ForestData P E D S col} {hD : 1 ≤ D}
    (κ_p : GenKey (P := P) (E := E) (D := D) col) (m_p : ℕ)
    (hnj_p : (ptSpec (P := P) (E := E) (D := D) col (F.z κ_p m_p)).isJump = false) :
    ∀ (d' : ℕ) (κ' : GenKey (P := P) (E := E) (D := D) col) (r' s' : ℕ),
      1 ≤ d' → F.depth (F.childKey hD κ_p m_p hnj_p) = F.depth κ' + d' →
      (P[κ_p.1.2.1.val]'κ_p.1.2.1.isLt) ^ (κ_p.1.2.2.1.val + 1) ∣
        pathCoeff F hD d' κ' r' s' (F.childKey hD κ_p m_p hnj_p)
  | 0, _, _, _, hd, _ => by omega
  | 1, κ', r', s', _, _ => by
    unfold pathCoeff; dsimp only
    split_ifs with hex hJ
    · exact dvd_zero _
    · have hnj_m : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex.choose)).isJump = false := by
        cases hc : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex.choose)).isJump
        · rfl
        · exact absurd hc hJ
      by_cases hEq : F.childKey hD κ' hex.choose hnj_m = F.childKey hD κ_p m_p hnj_p
      · have ⟨h1, _⟩ := F.z_inj (congrArg (fun a => a.1.1) hEq)
        subst h1
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
      · simp [pathCoeff, hEq]
    · exact dvd_zero _
  | d' + 2, κ', r', s', _, hdep => by
    unfold pathCoeff; dsimp only
    split_ifs with hex hJ
    · exact dvd_zero _
    · have hnj_m : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex.choose)).isJump = false := by
        cases hc : (ptSpec (P := P) (E := E) (D := D) col (F.z κ' hex.choose)).isJump
        · rfl
        · exact absurd hc hJ
      have hdep' : F.depth (F.childKey hD κ_p m_p hnj_p) = F.depth (F.childKey hD κ' hex.choose hnj_m) + (d' + 1) := by
        rw [F.childKey_depth hD κ' hex.choose hnj_m]; omega
      exact dvd_mul_of_dvd_right (pow_dvd_pathCoeff_child κ_p m_p hnj_p (d' + 1) _ 1 0 (by omega) hdep') _
    · exact dvd_zero _

/-- **Master `ReducedRep.seq` Evaluation Formula at `F.jAnc κ0 m`**:
    Expresses `Q^S0 • rep.seq N (F.jAnc κ0 m)` as `(c_self * Q^(S0 - s_self) + A) • wFin (N - depth κ0) κ0 1 0 (F.jAnc κ0 m)`,
    where `A` is the sum over proper ancestors `κ' ∈ rep.keys` (with `F.depth κ' < F.depth κ0`). -/
theorem rep_seq_at_jAnc_formula {F : ForestData P E D S col} {hD : 1 ≤ D}
    (rep : ReducedRep F hD) (κ0 : GenKey (P := P) (E := E) (D := D) col)
    (m N S0 : ℕ) (hm1 : 1 ≤ m) (hN_κ0 : F.depth κ0 + 1 ≤ N)
    (hnot : F.jAnc κ0 m ∉ rep.supp0) (hsup : rep.keys.sup F.depth + 1 ≤ N)
    (hrm : κ0 ∈ rep.keys → rep.rArg κ0 ≤ m) (hS0 : κ0 ∈ rep.keys → rep.sArg κ0 ≤ S0) :
    let v_m := wFin F hD (N - F.depth κ0) κ0 1 0 (F.jAnc κ0 m)
    let A : ℤ := ∑ κ' ∈ rep.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
      rep.coeff κ' * ((Qother P κ0.1.2.1 ^ S0 *
        pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep.rArg κ') (rep.sArg κ') κ0 : ℕ) : ℤ)
    open Classical in
    (Qother P κ0.1.2.1 ^ S0) • rep.seq N (F.jAnc κ0 m) =
      ((if κ0 ∈ rep.keys then rep.coeff κ0 * (Qother P κ0.1.2.1 ^ (S0 - rep.sArg κ0) : ℕ) else 0) + A) • v_m := by
  classical
  intro v_m A
  have hQ_scale : ∀ (r0 s0 : ℕ), s0 + 1 ≤ r0 → r0 ≤ m →
      (Qother P κ0.1.2.1 ^ s0) • wFin F hD (N - F.depth κ0) κ0 r0 s0 (F.jAnc κ0 m) = v_m := by
    intro r0 s0 hrs0 hr0m
    have hd : N - F.depth κ0 = (N - F.depth κ0 - 1) + 1 := by omega
    dsimp only [v_m]; rw [hd, wFin_at_jAnc (F := F) (hD := hD) _ κ0 hr0m,
      wFin_at_jAnc (F := F) (hD := hD) _ κ0 hm1]
    have hpow : Qother P κ0.1.2.1 ^ s0 * Qother P κ0.1.2.1 ^ (m - s0) = Qother P κ0.1.2.1 ^ m := by
      rw [← pow_add, show s0 + (m - s0) = m by omega]
    split_ifs
    · rw [← mul_smul]; congr 1
      calc Qother P κ0.1.2.1 ^ s0 * (P[κ0.1.2.1.val] ^ (κ0.1.2.2.1.val + 1) * Qother P κ0.1.2.1 ^ (m - s0))
          = P[κ0.1.2.1.val] ^ (κ0.1.2.2.1.val + 1) * (Qother P κ0.1.2.1 ^ s0 * Qother P κ0.1.2.1 ^ (m - s0)) := by ring
        _ = P[κ0.1.2.1.val] ^ (κ0.1.2.2.1.val + 1) * Qother P κ0.1.2.1 ^ (m - 0) := by rw [hpow, Nat.sub_zero]
    · rw [← mul_smul]; congr 1
      calc Qother P κ0.1.2.1 ^ s0 * (P[κ0.1.2.1.val] ^ (κ0.1.2.2.1.val + 1) * Qother P κ0.1.2.1 ^ (m - s0) * P[κ0.1.2.1.val] ^ E)
          = P[κ0.1.2.1.val] ^ (κ0.1.2.2.1.val + 1) * (Qother P κ0.1.2.1 ^ s0 * Qother P κ0.1.2.1 ^ (m - s0)) * P[κ0.1.2.1.val] ^ E := by ring
        _ = P[κ0.1.2.1.val] ^ (κ0.1.2.2.1.val + 1) * Qother P κ0.1.2.1 ^ (m - 0) * P[κ0.1.2.1.val] ^ E := by rw [hpow, Nat.sub_zero]
  unfold ReducedRep.seq
  rw [rep.val0_zero _ hnot, zero_add, Finset.smul_sum, add_smul]
  have hsplit : rep.keys = (rep.keys.filter (fun κ' => κ' = κ0)) ∪
      (rep.keys.filter (fun κ' => F.depth κ' < F.depth κ0)) ∪
      (rep.keys.filter (fun κ' => F.depth κ0 ≤ F.depth κ' ∧ κ' ≠ κ0)) := by
    ext κ'; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : κ' = κ0
    · subst h1; tauto
    · by_cases h2 : F.depth κ' < F.depth κ0
      · tauto
      · have h3 : F.depth κ0 ≤ F.depth κ' := by omega
        tauto
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union, Finset.sum_union]
  · have h3 : (∑ κ' ∈ rep.keys.filter (fun κ' => F.depth κ0 ≤ F.depth κ' ∧ κ' ≠ κ0),
        Qother P κ0.1.2.1 ^ S0 • rep.coeff κ' • wFin F hD (N - F.depth κ') κ' (rep.rArg κ') (rep.sArg κ') (F.jAnc κ0 m)) = 0 := by
      apply Finset.sum_eq_zero; intro κ' hκ'
      obtain ⟨_, hdep_ge, hne⟩ := Finset.mem_filter.1 hκ'
      rw [wFin_at_jAnc_eq_zero_of_depth_ge _ κ' κ0 _ _ m hdep_ge hne, smul_zero, smul_zero]
    rw [h3, add_zero]
    congr 1
    · split_ifs with hmem
      · have hf_eq : rep.keys.filter (fun κ' => κ' = κ0) = {κ0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        rw [hf_eq, Finset.sum_singleton]
        have hS := hS0 hmem
        rw [show S0 = (S0 - rep.sArg κ0) + rep.sArg κ0 by omega, pow_add, mul_smul,
            smul_comm (Qother P κ0.1.2.1 ^ rep.sArg κ0),
            hQ_scale (rep.rArg κ0) (rep.sArg κ0) (rep.rs_valid κ0 hmem) (hrm hmem),
            smul_comm, ← natCast_zsmul, ← mul_zsmul]
        congr 1; rw [Nat.add_sub_cancel]
      · have hf_eq : rep.keys.filter (fun κ' => κ' = κ0) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hx, rfl⟩; exact hmem hx
        rw [hf_eq, Finset.sum_empty, zero_smul]
    · simp only [A, Finset.sum_smul]
      apply Finset.sum_congr rfl; intro κ' hκ'
      obtain ⟨hκ'_mem, hdep_lt⟩ := Finset.mem_filter.1 hκ'
      have hd_split : N - F.depth κ' = (F.depth κ0 - F.depth κ') + (N - F.depth κ0) := by
        have := Finset.le_sup (f := F.depth) hκ'_mem; omega
      rw [hd_split, wFin_at_jAnc_of_depth_lt (F.depth κ0 - F.depth κ') (N - F.depth κ0) κ' κ0
        (rep.rArg κ') (rep.sArg κ') m (by omega) (by omega) hm1]
      rw [smul_comm (Qother P κ0.1.2.1 ^ S0) (rep.coeff κ'), ← mul_smul, ← natCast_zsmul, ← mul_zsmul]
  · rw [Finset.disjoint_left]; intro κ' h1 h2
    rw [(Finset.mem_filter.1 h1).2] at h2; exact lt_irrefl _ (Finset.mem_filter.1 h2).2
  · rw [Finset.disjoint_left]; intro κ' h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, rfl⟩ | ⟨_, hlt⟩
    · exact h2.2.2 rfl
    · exact not_lt_of_ge h2.2.1 hlt

/-- **Key Divisibility Lemma for `cutOf`**:
    If `rep_u` has ALL `j ∈ rep_u.supp0` with `j_1 < j` and ALL `κ ∈ rep_u.keys` with `j_1.1 < κ.1.1`,
    and `rep_u.eval ∈ cutOf j_1.1 + P[pIdx] • G`, then `rep_u.eval ∈ P[pIdx] • G`! -/
theorem mem_nsmul_of_above_cut {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime}
    (hPnodup : P.Nodup) {hE : 1 ≤ E} {hD : 1 ≤ D} (pIdx : Fin P.length)
    (j_1 : JumpPt (P := P) (E := E) (D := D) col)
    (rep_u : ReducedRep F hD)
    (hsupp : ∀ j ∈ rep_u.supp0, j_1 < j)
    (hkeys : ∀ κ ∈ rep_u.keys, j_1.1 < κ.1.1)
    (hmem : ∃ h ∈ cutOf F hP hE hD j_1.1, ∃ g : OAGModel F hP hE hD,
      (⟨rep_u.eval, rep_u.eval_mem⟩ : OAGModel F hP hE hD) = h + (P[pIdx.val]'pIdx.isLt) • g) :
    ∃ g : OAGModel F hP hE hD,
      (⟨rep_u.eval, rep_u.eval_mem⟩ : OAGModel F hP hE hD) = (P[pIdx.val]'pIdx.isLt) • g := by
  classical
  set p := P[pIdx.val]'pIdx.isLt
  have hp : p.Prime := hP p (List.getElem_mem pIdx.isLt)
  obtain ⟨h, hh_cut, g, hEq_hg⟩ := hmem
  obtain ⟨rep_g, hrep_g⟩ := exists_reduced_form hE g.mem
  -- Step 1: Show for EVERY `κ0 ∈ rep_u.keys` with `κ0.pIdx = pIdx`, `p ∣ rep_u.coeff κ0`!
  have hkey_dvd : ∀ κ0 ∈ rep_u.keys, κ0.1.2.1 = pIdx → (p : ℤ) ∣ rep_u.coeff κ0 := by
    intro κ0 hκ0 hp_eq
    let allSupp : Finset (JumpPt (P := P) (E := E) (D := D) col) := rep_u.supp0 ∪ rep_g.supp0
    let badPts : Finset S := (allSupp.filter (fun j => κ0.1.1 < j.1)).image Subtype.val
    have hex_m : ∃ m ≥ max 1 (max (rep_u.rArg κ0) (rep_g.rArg κ0)),
        F.jAnc κ0 m ∉ rep_u.supp0 ∧ F.jAnc κ0 m ∉ rep_g.supp0 := by
      by_cases hB : badPts.Nonempty
      · have hmin_gt : κ0.1.1 < badPts.min' hB := by
          have hmem := Finset.min'_mem badPts hB
          obtain ⟨j, hj, heq_j⟩ := Finset.mem_image.1 hmem
          have hgt := (Finset.mem_filter.1 hj).2
          rw [← heq_j]; exact hgt
        obtain ⟨M, hM⟩ := F.cofinal κ0 (badPts.min' hB) hmin_gt
        let m := max M (max 1 (max (rep_u.rArg κ0) (rep_g.rArg κ0)))
        refine ⟨m, le_max_right _ _, ?_, ?_⟩ <;> intro hmem
        · have hgt : κ0.1.1 < (F.jAnc κ0 m).1 := lt_of_lt_of_le (F.z_gt κ0 m) (F.z_le_jAnc κ0 m)
          have hin : (F.jAnc κ0 m).1 ∈ badPts := Finset.mem_image.2
            ⟨F.jAnc κ0 m, Finset.mem_filter.2 ⟨Finset.mem_union_left rep_g.supp0 hmem, hgt⟩, rfl⟩
          exact lt_irrefl _ (lt_of_lt_of_le (hM m (le_max_left _ _)) (Finset.min'_le badPts _ hin))
        · have hgt : κ0.1.1 < (F.jAnc κ0 m).1 := lt_of_lt_of_le (F.z_gt κ0 m) (F.z_le_jAnc κ0 m)
          have hin : (F.jAnc κ0 m).1 ∈ badPts := Finset.mem_image.2
            ⟨F.jAnc κ0 m, Finset.mem_filter.2 ⟨Finset.mem_union_right rep_u.supp0 hmem, hgt⟩, rfl⟩
          exact lt_irrefl _ (lt_of_lt_of_le (hM m (le_max_left _ _)) (Finset.min'_le badPts _ hin))
      · let m0 := max 1 (max (rep_u.rArg κ0) (rep_g.rArg κ0))
        refine ⟨m0, le_refl m0, ?_, ?_⟩ <;> intro hmem
        · have hgt : κ0.1.1 < (F.jAnc κ0 m0).1 := lt_of_lt_of_le (F.z_gt κ0 m0) (F.z_le_jAnc κ0 m0)
          exact hB ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_left rep_g.supp0 hmem, hgt⟩, rfl⟩⟩
        · have hgt : κ0.1.1 < (F.jAnc κ0 m0).1 := lt_of_lt_of_le (F.z_gt κ0 m0) (F.z_le_jAnc κ0 m0)
          exact hB ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_right rep_u.supp0 hmem, hgt⟩, rfl⟩⟩
    obtain ⟨m, hm_ge, hm_not_u, hm_not_g⟩ := hex_m
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
    have hm_ru : rep_u.rArg κ0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
    have hm_rg : rep_g.rArg κ0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge
    have hj_gt : j_1 < F.jAnc κ0 m := by
      show j_1.1 < (F.jAnc κ0 m).1
      exact lt_trans (hkeys κ0 hκ0) (lt_of_lt_of_le (F.z_gt κ0 m) (F.z_le_jAnc κ0 m))
    have hev_eq : ∃ N0 : ℕ, ∀ N ≥ N0, rep_u.seq N (F.jAnc κ0 m) = p • rep_g.seq N (F.jAnc κ0 m) := by
      have hval_eq : rep_u.eval - p • rep_g.eval = h.val := by
        have := congrArg OAGModel.val hEq_hg
        simp only [OAGModel.val_add, OAGModel.val_nsmul, ← hrep_g] at this
        rw [this]; abel
      rcases (mem_cutOf_iff j_1.1 h).1 hh_cut with rfl | ⟨hh0, hh_lt⟩
      · rw [OAGModel.val_zero, sub_eq_zero, rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq,
            GermSeq.nsmul_mk] at hval_eq
        obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 hval_eq
        exact ⟨N0, fun N hN => congrFun (hN0 N hN) (F.jAnc κ0 m)⟩
      · obtain ⟨fh, hfh, Nh, hNh⟩ := leadData_spec h hh0
        rw [rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, GermSeq.nsmul_mk, GermSeq.mk_sub, hfh] at hval_eq
        obtain ⟨N1, hN1⟩ := GermSeq.eq_iff.1 hval_eq
        refine ⟨max Nh N1, fun N hN => ?_⟩
        have h1 := congrFun (hN1 N (le_trans (le_max_right _ _) hN)) (F.jAnc κ0 m)
        have h2 := (hNh N (le_trans (le_max_left _ _) hN)).2 (F.jAnc κ0 m) (lt_trans hh_lt hj_gt)
        rw [h2] at h1
        exact sub_eq_zero.1 h1
    obtain ⟨N0, hN0⟩ := hev_eq
    let N := max N0 (max (rep_u.keys.sup F.depth) (max (rep_g.keys.sup F.depth) (F.depth κ0)) + 1)
    have hseq_eq := hN0 N (le_max_left _ _)
    let v_m := wFin F hD (N - F.depth κ0) κ0 1 0 (F.jAnc κ0 m)
    have hv_m_pos : 0 < v_m := by
      have hd : N - F.depth κ0 = (N - F.depth κ0 - 1) + 1 := by omega
      dsimp only [v_m]; rw [hd]
      exact wFin_at_jAnc_pos (F := F) hP (hD := hD) (N - F.depth κ0 - 1) κ0 (s := 0) hm1
    let s_u := rep_u.sArg κ0
    let s_g := if κ0 ∈ rep_g.keys then rep_g.sArg κ0 else 0
    have hmul_eq : (Qother P κ0.1.2.1 ^ (s_u + s_g)) • rep_u.seq N (F.jAnc κ0 m) =
        (Qother P κ0.1.2.1 ^ (s_u + s_g)) • (p • rep_g.seq N (F.jAnc κ0 m)) := by rw [hseq_eq]
    have hLHS := rep_seq_at_jAnc_formula rep_u κ0 m N (s_u + s_g) hm1 (by omega) hm_not_u
      (by omega) (fun _ => hm_ru) (fun _ => by omega)
    have hRHS := rep_seq_at_jAnc_formula rep_g κ0 m N (s_u + s_g) hm1 (by omega) hm_not_g
      (by omega) (fun _ => hm_rg) (fun h => by dsimp only [s_g]; rw [if_pos h]; omega)
    have hAu_dvd : (p : ℤ) ∣ ∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
        rep_u.coeff κ' * ((Qother P κ0.1.2.1 ^ (s_u + s_g) *
          pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ0 : ℕ) : ℤ) := by
      apply Finset.dvd_sum; intro κ' hκ'
      obtain ⟨hκ'_mem, hdep_lt⟩ := Finset.mem_filter.1 hκ'
      apply dvd_mul_of_dvd_right
      exact Int.ofNat_dvd.2 (dvd_mul_of_dvd_right
        (dvd_pathCoeff_of_pos (F := F) (hD := hD) (F.depth κ0 - F.depth κ') (by omega) κ' κ0
          (rep_u.rs_valid κ' hκ'_mem) pIdx) _)
    rw [smul_comm (Qother P κ0.1.2.1 ^ (s_u + s_g)) p, hLHS, hRHS,
        ← natCast_zsmul, ← mul_zsmul] at hmul_eq
    simp only [hκ0, ↓reduceIte] at hmul_eq
    have hcoeff_eq : rep_u.coeff κ0 * (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_u.sArg κ0) : ℕ) +
        (∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
          rep_u.coeff κ' * ((Qother P κ0.1.2.1 ^ (s_u + s_g) *
            pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ0 : ℕ) : ℤ)) =
        (p : ℤ) * ((open Classical in if κ0 ∈ rep_g.keys then rep_g.coeff κ0 * (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_g.sArg κ0) : ℕ) else 0) +
          (∑ κ' ∈ rep_g.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_g.coeff κ' * ((Qother P κ0.1.2.1 ^ (s_u + s_g) *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ') κ0 : ℕ) : ℤ))) := by
      generalize hL : rep_u.coeff κ0 * (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_u.sArg κ0) : ℕ) +
          (∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_u.coeff κ' * ((Qother P κ0.1.2.1 ^ (s_u + s_g) *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ0 : ℕ) : ℤ)) = lhsC at hmul_eq ⊢
      generalize hR : (p : ℤ) * ((open Classical in if κ0 ∈ rep_g.keys then rep_g.coeff κ0 * (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_g.sArg κ0) : ℕ) else 0) +
          (∑ κ' ∈ rep_g.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_g.coeff κ' * ((Qother P κ0.1.2.1 ^ (s_u + s_g) *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ') κ0 : ℕ) : ℤ))) = rhsC at hmul_eq ⊢
      by_contra hne
      have hsub : (lhsC - rhsC) • v_m = 0 := by rw [sub_zsmul, hmul_eq, add_neg_cancel]
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hgt
      · have := zsmul_pos hv_m_pos (neg_pos.2 hlt)
        rw [neg_zsmul, hsub, neg_zero] at this; exact lt_irrefl _ this
      · have := zsmul_pos hv_m_pos hgt; rw [hsub] at this; exact lt_irrefl _ this
    have hdvd_prod : (p : ℤ) ∣ rep_u.coeff κ0 * (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_u.sArg κ0) : ℕ) :=
      (dvd_add_left hAu_dvd).1 ⟨_, hcoeff_eq⟩
    have hcop : Nat.Coprime (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_u.sArg κ0)) p := by
      rw [show p = P[κ0.1.2.1.val]'κ0.1.2.1.isLt by dsimp only [p]; congr 1; exact congrArg Fin.val hp_eq.symm]
      exact (coprime_Qother hP hPnodup κ0.1.2.1).symm.pow_left _
    have hnat : p ∣ (rep_u.coeff κ0).natAbs * (Qother P κ0.1.2.1 ^ (s_u + s_g - rep_u.sArg κ0)) := by
      have := Int.natAbs_dvd_natAbs.2 hdvd_prod
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact Int.ofNat_dvd_left.2 (hcop.symm.dvd_of_dvd_mul_right hnat)
  -- Step 2: Every key term `rep_u.coeff κ • genW κ r s` is in `p • G`!
  have hkeys_mem : ∃ gk : OAGModel F hP hE hD,
      (∑ κ ∈ rep_u.keys, rep_u.coeff κ • genW F hD κ (rep_u.rArg κ) (rep_u.sArg κ)) = p • gk.val := by
    have hsingle : ∀ κ ∈ rep_u.keys, ∃ gκ : OAGModel F hP hE hD,
        rep_u.coeff κ • genW F hD κ (rep_u.rArg κ) (rep_u.sArg κ) = p • gκ.val := by
      intro κ hκ
      by_cases hp_eq : κ.1.2.1 = pIdx
      · obtain ⟨q, hq⟩ := hkey_dvd κ hκ hp_eq
        refine ⟨⟨q • genW F hD κ (rep_u.rArg κ) (rep_u.sArg κ),
          (RealizeGroup F hD).zsmul_mem (genW_mem_realizeGroup κ (rep_u.rs_valid κ hκ)) q⟩, ?_⟩
        rw [hq, mul_zsmul, natCast_zsmul]
      · obtain ⟨w, hw_mem, hw_eq⟩ := genW_mem_nsmul_other hE κ (rep_u.rs_valid κ hκ) (Ne.symm hp_eq)
        refine ⟨⟨rep_u.coeff κ • w, (RealizeGroup F hD).zsmul_mem hw_mem _⟩, ?_⟩
        rw [hw_eq, smul_comm]
    choose gκ hgκ using hsingle
    refine ⟨∑ κ ∈ rep_u.keys.attach, gκ κ.1 κ.2, ?_⟩
    have hval_sum : (∑ κ ∈ rep_u.keys.attach, gκ κ.1 κ.2).val =
        ∑ κ ∈ rep_u.keys.attach, (gκ κ.1 κ.2).val := by
      clear hgκ; induction rep_u.keys.attach using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]
    rw [hval_sum, Finset.smul_sum]
    rw [← Finset.sum_attach rep_u.keys (fun κ => rep_u.coeff κ • genW F hD κ (rep_u.rArg κ) (rep_u.sArg κ))]
    exact Finset.sum_congr rfl fun κ _ => hgκ κ.1 κ.2
  obtain ⟨gk, hgk⟩ := hkeys_mem
  -- Step 3: Subtract `p • gk` so only `∑ j ∈ rep_u.supp0, singleGerm j (rep_u.val0 j)` remains,
  -- and induct on `rep_u.supp0.card` using the maximum jump!
  have hsupp_mem : ∀ (U : Finset (JumpPt (P := P) (E := E) (D := D) col))
      (val : JumpPt (P := P) (E := E) (D := D) col → ArchVec (1 + P.length * D)),
      (∀ j ∈ U, val j ∈ jumpSubgroup P E D (ptSpec col j.1)) →
      (∀ j ∈ U, j_1 < j) →
      (∃ h' ∈ cutOf F hP hE hD j_1.1, ∃ g' : OAGModel F hP hE hD,
        (∑ j ∈ U, singleGerm j (val j)) = h'.val + p • g'.val) →
      ∃ g' : OAGModel F hP hE hD, (∑ j ∈ U, singleGerm j (val j)) = p • g'.val := by
    intro U
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | ind n ih =>
      intro val hval hU_gt ⟨h', hh', g', hEq'⟩
      by_cases hne : U.Nonempty
      · let jmax := U.max' hne
        have hjmax_mem : jmax ∈ U := Finset.max'_mem U hne
        -- Show `val jmax ∈ p • jumpSubgroup P E D (ptSpec col jmax.1)`!
        have hv_dvd : ∃ w ∈ jumpSubgroup P E D (ptSpec col jmax.1), val jmax = p • w := by
          by_cases hv0 : val jmax = 0
          · exact ⟨0, (jumpSubgroup P E D _).zero_mem, by simp [hv0]⟩
          · -- Show `p • g'` has leading jump `jmax` and leading value `val jmax`!
            let sElem : OAGModel F hP hE hD :=
              ⟨∑ j ∈ U, singleGerm j (val j), (RealizeGroup F hD).sum_mem fun j hj =>
                singleGerm_mem_realizeGroup j (hval j hj)⟩
            have hsElem_eq : sElem = h' + p • g' := OAGModel.ext (by simpa [sElem] using hEq')
            have hs_val : sElem.val = GermSeq.mk (fun _ j' => if j' ∈ U then val j' else 0) := by
              have hsum_s : ∀ (U' : Finset (JumpPt (P := P) (E := E) (D := D) col)),
                  (∑ j ∈ U', singleGerm j (val j)) = GermSeq.mk (fun _ j' => if j' ∈ U' then val j' else 0) := by
                intro U'; induction U' using Finset.induction_on with
                | empty => exact GermSeq.eq_iff.2 ⟨0, fun _ _ => by funext j'; simp⟩
                | insert a s ha ihs =>
                  rw [Finset.sum_insert ha, ihs]
                  unfold singleGerm; rw [GermSeq.mk_add, GermSeq.eq_iff]
                  refine ⟨0, fun _ _ => ?_⟩; funext j'
                  by_cases h1 : j' = a
                  · subst h1; simp [ha]
                  · simp [h1]
              exact hsum_s U
            have hs_ne : sElem ≠ 0 := by
              intro h0; have h0' : sElem.val = 0 := congrArg OAGModel.val h0
              rw [hs_val] at h0'; obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 h0'
              have := congrFun (hN0 N0 (le_refl _)) jmax
              simp only [hjmax_mem, ↓reduceIte] at this; exact hv0 this
            have hs_lead : leadIdx sElem hs_ne = jmax ∧ leadVal sElem hs_ne = val jmax :=
              lead_eq_of_spec hs_ne hv0 hs_val (N0 := 0) (fun _ _ =>
                ⟨by simp [hjmax_mem], fun j' hj' => by
                  have hnot : j' ∉ U := fun hm => not_lt_of_ge (Finset.le_max' U j' hm) hj'
                  simp [hnot]⟩)
            -- Since `h' ∈ cutOf j_1.1` and `j_1 < jmax`, `p • g' = sElem - h'` ALSO has leading `(jmax, val jmax)`!
            have hpg_ne : p • g' ≠ 0 := by
              intro h0; rw [h0, add_zero] at hsElem_eq
              rcases (mem_cutOf_iff j_1.1 sElem).1 (hsElem_eq ▸ hh') with h0' | ⟨_, hlt⟩
              · exact hs_ne h0'
              · rw [hs_lead.1] at hlt; exact not_lt_of_gt (hU_gt jmax hjmax_mem) hlt
            have hg'_ne : g' ≠ 0 := fun h0 => hpg_ne (by simp [h0])
            obtain ⟨_, hg_idx, hg_val⟩ := leadIdx_nsmul hg'_ne hp.ne_zero
            -- Compare `sElem = h' + p • g'` at `jmax`!
            obtain ⟨fg, hfg, Ng, hNg⟩ := leadData_spec (p • g') hpg_ne
            have hpg_lead : leadIdx (p • g') hpg_ne = jmax ∧ leadVal (p • g') hpg_ne = val jmax := by
              rcases (mem_cutOf_iff j_1.1 h').1 hh' with rfl | ⟨hh'0, hh'_lt⟩
              · rw [zero_add] at hsElem_eq
                have hc := lead_congr hsElem_eq.symm hpg_ne
                exact ⟨hc.1.trans hs_lead.1, hc.2.trans hs_lead.2⟩
              · obtain ⟨fh, hfh, Nh, hNh⟩ := leadData_spec h' hh'0
                have hdiff_val : (p • g').val = GermSeq.mk (fun N j' =>
                    (if j' ∈ U then val j' else 0) - fh N j') := by
                  have : (p • g').val = sElem.val - h'.val := by
                    rw [hsElem_eq, OAGModel.val_add]; abel
                  rw [this, hs_val, hfh, GermSeq.mk_sub]; rfl
                refine lead_eq_of_spec hpg_ne hv0 hdiff_val (N0 := Nh) (fun N hN => ?_)
                have hjmax_gt_h : leadIdx h' hh'0 < jmax := lt_trans hh'_lt (hU_gt jmax hjmax_mem)
                refine ⟨by simp [hjmax_mem, (hNh N hN).2 jmax hjmax_gt_h], fun j' hj' => ?_⟩
                have hnot : j' ∉ U := fun hm => not_lt_of_ge (Finset.le_max' U j' hm) hj'
                simp [hnot, (hNh N hN).2 j' (lt_trans hjmax_gt_h hj')]
            have hj_eq : leadIdx g' hg'_ne = jmax := by rw [← hg_idx, hpg_lead.1]
            refine ⟨leadVal g' hg'_ne, hj_eq ▸ leadVal_mem g' hg'_ne, ?_⟩
            rw [← hpg_lead.2, hg_val]
        obtain ⟨w, hw_mem, hw_eq⟩ := hv_dvd
        have hcard_lt : (U.erase jmax).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hjmax_mem
        obtain ⟨g_rest, hg_rest⟩ := ih (U.erase jmax).card hcard_lt (U.erase jmax) rfl val
          (fun j hj => hval j (Finset.mem_of_mem_erase hj))
          (fun j hj => hU_gt j (Finset.mem_of_mem_erase hj))
          ⟨h', hh', g' - singleElem F hP hE hD jmax w hw_mem, by
            rw [OAGModel.val_sub, smul_sub, ← add_sub_assoc, ← hEq',
                ← Finset.add_sum_erase U _ hjmax_mem, hw_eq, ← singleGerm_nsmul]
            change _ = _ - p • singleGerm jmax w; abel⟩
        refine ⟨singleElem F hP hE hD jmax w hw_mem + g_rest, ?_⟩
        rw [← Finset.add_sum_erase U _ hjmax_mem, hg_rest, OAGModel.val_add, smul_add,
            hw_eq, ← singleGerm_nsmul]; rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨0, by simp⟩
  obtain ⟨gs, hgs⟩ := hsupp_mem rep_u.supp0 rep_u.val0 (fun j _ => rep_u.val0_mem j) hsupp
    ⟨h, hh_cut, g - gk, by
      have := congrArg OAGModel.val hEq_hg
      simp only [OAGModel.val_add, OAGModel.val_nsmul] at this
      unfold ReducedRep.eval at this
      rw [hgk] at this
      rw [OAGModel.val_sub, smul_sub]; rw [← add_sub_assoc, ← this]; abel⟩
  refine ⟨gs + gk, OAGModel.ext ?_⟩
  rw [OAGModel.val_nsmul, OAGModel.val_add, smul_add]
  dsimp only; unfold ReducedRep.eval; rw [hgs, hgk]

/-! ### Non-Spine Dedekind Cuts Have No `p`-Jump Dimension -/

/-- If `κ.1.1` satisfies `cutOf κ.1.1 < H`, then `genW κ r s ∈ H + P[pIdx] • G` for EVERY `pIdx`! -/
theorem genW_mem_csub_add_nsmul_of_cutOf_lt {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime}
    {hE : 1 ≤ E} {hD : 1 ≤ D} (H : CSub (OAGModel F hP hE hD))
    (κ : GenKey (P := P) (E := E) (D := D) col) {r s : ℕ} (hrs : s + 1 ≤ r)
    (hlt : cutOf F hP hE hD κ.1.1 < H) (pIdx : Fin P.length) :
    ∃ h ∈ H, ∃ g : OAGModel F hP hE hD,
      (⟨genW F hD κ r s, genW_mem_realizeGroup κ hrs⟩ : OAGModel F hP hE hD) =
        h + (P[pIdx.val]'pIdx.isLt) • g := by
  by_cases hp_eq : κ.1.2.1 = pIdx
  · -- Pick `j0` with `jumpUnit j0 ∈ H` and `κ.1.1 < j0.1`!
    have hex_j : ∃ j0 : JumpPt (P := P) (E := E) (D := D) col,
        jumpUnit F hP hE hD j0 ∈ H ∧ κ.1.1 < j0.1 := by
      have hnot_le : ¬ H ≤ cutOf F hP hE hD κ.1.1 := not_le_of_gt hlt
      rw [csub_le_iff_jumpUnit] at hnot_le
      push Not at hnot_le
      obtain ⟨j0, hj0H, hj0_not⟩ := hnot_le
      rw [jumpUnit_mem_cutOf_iff] at hj0_not; push Not at hj0_not
      have hne : j0.1 ≠ κ.1.1 := fun h => by
        have hκj := κ.2.1; rw [← h, j0.2] at hκj; simp at hκj
      exact ⟨j0, hj0H, lt_of_le_of_ne hj0_not hne.symm⟩
    obtain ⟨j0, hj0H, hκ_lt⟩ := hex_j
    obtain ⟨M, hM⟩ := F.cofinal κ j0.1 hκ_lt
    let M' := max M r
    have hpeel : ∀ t : ℕ, ∃ g : OAGModel F hP hE hD,
        (⟨genW F hD κ r s, genW_mem_realizeGroup κ hrs⟩ : OAGModel F hP hE hD) =
        (⟨genW F hD κ (r + t) s, genW_mem_realizeGroup κ (by omega)⟩ : OAGModel F hP hE hD) +
        (P[κ.1.2.1.val]'κ.1.2.1.isLt) • g := by
      intro t; induction t with
      | zero => exact ⟨0, by simp⟩
      | succ t ih =>
        obtain ⟨gt, hgt⟩ := ih
        let b : OAGModel F hP hE hD := ⟨genB F hD κ (r + t), genB_mem_realizeGroup hE κ (r + t)⟩
        let c_b : ℕ := (P[κ.1.2.1.val]'κ.1.2.1.isLt) ^ κ.1.2.2.1.val * (Qother P κ.1.2.1) ^ (r + t - s)
        refine ⟨gt + c_b • b, ?_⟩
        rw [hgt, smul_add, add_comm ((P[κ.1.2.1.val]'κ.1.2.1.isLt) • gt), ← add_assoc]
        congr 1
        apply OAGModel.ext
        simp only [OAGModel.val_add, OAGModel.val_nsmul, b]
        rw [genW_step F hD κ (r + t) s, show r + (t + 1) = r + t + 1 by omega]
        conv_lhs => rw [add_comm]
        congr 1; rw [← mul_smul]; congr 1
        dsimp only [c_b]; rw [pow_succ']; ring
    obtain ⟨g, hg⟩ := hpeel (M' - r)
    have hM'_eq : r + (M' - r) = M' := Nat.add_sub_of_le (le_max_right M r)
    refine ⟨⟨genW F hD κ (r + (M' - r)) s, genW_mem_realizeGroup κ (by omega)⟩, ?_, g, by rw [← hp_eq]; exact hg⟩
    -- Show `genW κ (r + (M' - r)) s ∈ H` (its leading jump is `≤ F.jAnc κ M' < j0`, and `jumpUnit j0 ∈ H`)!
    rw [mem_csub_iff_jumpUnit_mem]
    by_cases h0 : (⟨genW F hD κ (r + (M' - r)) s, genW_mem_realizeGroup κ (by omega)⟩ : OAGModel F hP hE hD) = 0
    · exact Or.inl h0
    · right; refine ⟨h0, jumpUnit_mem_of_lt H ?_ hj0H⟩
      have hle : (leadIdx _ h0).1 ≤ (F.jAnc κ M').1 := by
        obtain ⟨f, hf, N0, hN0⟩ := leadData_spec _ h0
        obtain ⟨N1, hN1⟩ := GermSeq.eq_iff.1 hf
        let N := max N0 N1
        have hne : wFin F hD (N - F.depth κ) κ (r + (M' - r)) s (leadIdx _ h0) ≠ 0 := by
          rw [congrFun (hN1 N (le_max_right _ _)) (leadIdx _ h0), (hN0 N (le_max_left _ _)).1]
          exact leadVal_ne_zero _ h0
        have hne' : wFin F hD (N - F.depth κ) κ M' s (leadIdx _ h0) ≠ 0 := by
          have : wFin F hD (N - F.depth κ) κ (r + (M' - r)) s = wFin F hD (N - F.depth κ) κ M' s := by
            rw [hM'_eq]
          rwa [← this]
        exact (wFin_bounds hne').2
      exact lt_of_le_of_lt hle (hM M' (le_max_left M r))
  · obtain ⟨w, hw_mem, hw_eq⟩ := genW_mem_nsmul_other hE κ hrs (Ne.symm hp_eq)
    exact ⟨0, H.zero_mem, ⟨w, hw_mem⟩, OAGModel.ext (by simp [hw_eq])⟩

/-- Every non-spine Dedekind cut `H ∉ {cutOf x | x : S}` has `¬ HasJumpDimAtLeast p H 1` for all `p ∈ P`! -/
theorem not_hasJumpDimAtLeast_of_not_cutOf {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime}
    (hPnodup : P.Nodup) {hE : 1 ≤ E} {hD : 1 ≤ D} (H : CSub (OAGModel F hP hE hD))
    (hnot_cut : ∀ x : S, H ≠ cutOf F hP hE hD x)
    (pIdx : Fin P.length) :
    ¬ HasJumpDimAtLeast (P[pIdx.val]'pIdx.isLt) H 1 := by
  classical
  set p := P[pIdx.val]'pIdx.isLt
  have hp : p.Prime := hP p (List.getElem_mem pIdx.isLt)
  rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp H 1]
  rintro ⟨u, hu_plus, hu_ind⟩
  have h1 : ∃ h ∈ H, ∃ g : OAGModel F hP hE hD, u 0 = h + p • g := by
    obtain ⟨rep, hrep⟩ := exists_reduced_form hE (u 0).mem
    -- Split `rep.supp0` into `inH` and `outH`, and `rep.keys` into `cutOf κ.1.1 < H` and `H < cutOf κ.1.1`!
    let supp_in := rep.supp0.filter (fun j => jumpUnit F hP hE hD j ∈ H)
    let supp_out := rep.supp0.filter (fun j => jumpUnit F hP hE hD j ∉ H)
    let keys_lo := rep.keys.filter (fun κ => cutOf F hP hE hD κ.1.1 < H)
    let keys_hi := rep.keys.filter (fun κ => H < cutOf F hP hE hD κ.1.1)
    -- `supp_in` part is in `H`:
    have hsupp_in_H : ∃ h1 ∈ H, h1.val = ∑ j ∈ supp_in, singleGerm j (rep.val0 j) := by
      refine ⟨∑ j ∈ supp_in, singleElem F hP hE hD j (rep.val0 j) (rep.val0_mem j),
        H.sum_mem supp_in fun j hj => ?_, ?_⟩
      · rw [mem_csub_iff_jumpUnit_mem]
        by_cases h0 : singleElem F hP hE hD j (rep.val0 j) (rep.val0_mem j) = 0
        · exact Or.inl h0
        · right; refine ⟨h0, ?_⟩
          have hv0 : rep.val0 j ≠ 0 := fun hv => h0 (OAGModel.ext (by simp [singleElem, hv, singleGerm_zero]))
          rw [(lead_singleElem hv0).1]; exact (Finset.mem_filter.1 hj).2
      · clear hrep; induction supp_in using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]; rfl
    -- `keys_lo` part is in `H + p • G`:
    have hkeys_lo_H : ∃ h2 ∈ H, ∃ g2 : OAGModel F hP hE hD,
        (∑ κ ∈ keys_lo, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) = h2.val + p • g2.val := by
      have hsingle : ∀ κ ∈ keys_lo, ∃ hκ ∈ H, ∃ gκ : OAGModel F hP hE hD,
          rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ) = hκ.val + p • gκ.val := by
        intro κ hκ
        obtain ⟨hκ_mem, hlt⟩ := Finset.mem_filter.1 hκ
        obtain ⟨h0, hh0, g0, heq0⟩ :=
          genW_mem_csub_add_nsmul_of_cutOf_lt H κ (rep.rs_valid κ hκ_mem) hlt pIdx
        refine ⟨rep.coeff κ • h0, H.zsmul_mem hh0 _, rep.coeff κ • g0, ?_⟩
        have := congrArg OAGModel.val heq0
        simp only [OAGModel.val_add, OAGModel.val_nsmul] at this
        rw [this, smul_add, OAGModel.val_zsmul, OAGModel.val_zsmul, smul_comm]
      choose hκ hhκ gκ hgκ using hsingle
      refine ⟨∑ κ ∈ keys_lo.attach, hκ κ.1 κ.2, H.sum_mem keys_lo.attach fun κ _ => hhκ κ.1 κ.2,
              ∑ κ ∈ keys_lo.attach, gκ κ.1 κ.2, ?_⟩
      have hv_sum : ∀ (f : {x // x ∈ keys_lo} → OAGModel F hP hE hD),
          (∑ κ ∈ keys_lo.attach, f κ).val = ∑ κ ∈ keys_lo.attach, (f κ).val := fun f => by
        clear hgκ hhκ; induction keys_lo.attach using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]
      rw [hv_sum, hv_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_attach keys_lo (fun κ => rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ))]
      exact Finset.sum_congr rfl fun κ _ => hgκ κ.1 κ.2
    obtain ⟨h1, hh1, hh1_val⟩ := hsupp_in_H
    obtain ⟨h2, hh2, g2, hh2_val⟩ := hkeys_lo_H
    -- Construct `rep_hi` for the remaining `supp_out` and `keys_hi`:
    let rep_hi : ReducedRep F hD := {
      supp0 := supp_out
      val0 := fun j => if j ∈ supp_out then rep.val0 j else 0
      val0_mem := fun j => by split_ifs; exact rep.val0_mem j; exact (jumpSubgroup P E D _).zero_mem
      val0_zero := fun j hj => if_neg hj
      keys := keys_hi
      coeff := rep.coeff
      rArg := rep.rArg
      sArg := rep.sArg
      rs_valid := fun κ hκ => rep.rs_valid κ (Finset.mem_filter.1 hκ).1
      coeff_ne := fun κ hκ => rep.coeff_ne κ (Finset.mem_filter.1 hκ).1 }
    have hu_split : u 0 = (h1 + h2) + p • g2 + ⟨rep_hi.eval, rep_hi.eval_mem⟩ := by
      apply OAGModel.ext
      rw [OAGModel.val_add, OAGModel.val_add, OAGModel.val_add, OAGModel.val_nsmul, ← hrep]
      unfold ReducedRep.eval; dsimp only [rep_hi]
      have hsupp_part : (∑ j ∈ rep.supp0, singleGerm j (rep.val0 j)) =
          (∑ j ∈ supp_in, singleGerm j (rep.val0 j)) +
          (∑ j ∈ supp_out, singleGerm j (if j ∈ supp_out then rep.val0 j else 0)) := by
        rw [← Finset.sum_filter_add_sum_filter_not rep.supp0 (fun j => jumpUnit F hP hE hD j ∈ H)]
        congr 1; apply Finset.sum_congr rfl; intro j hj; rw [if_pos hj]
      have hkeys_part : (∑ κ ∈ rep.keys, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) =
          (∑ κ ∈ keys_lo, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) +
          (∑ κ ∈ keys_hi, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) := by
        have hpart : rep.keys = keys_lo ∪ keys_hi := by
          ext κ; simp only [keys_lo, keys_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hκ
            rcases lt_trichotomy (cutOf F hP hE hD κ.1.1) H with hlt | heq | hgt
            · exact Or.inl ⟨hκ, hlt⟩
            · exact absurd heq.symm (hnot_cut κ.1.1)
            · exact Or.inr ⟨hκ, hgt⟩
          · rintro (⟨hκ, _⟩ | ⟨hκ, _⟩) <;> exact hκ
        rw [hpart, Finset.sum_union]
        rw [Finset.disjoint_left]; intro κ h1 h2
        exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      rw [hsupp_part, hkeys_part, ← hh1_val, hh2_val]; abel
    -- If `supp_out = ∅ ∧ keys_hi = ∅`, we're immediately done!
    -- Otherwise, pick `j_1` with `jumpUnit j_1 ∉ H` strictly below all `supp_out` and all `keys_hi`!
    by_cases hempty : supp_out = ∅ ∧ keys_hi = ∅
    · refine ⟨h1 + h2, H.add_mem hh1 hh2, g2, ?_⟩
      have hhi0 : (⟨rep_hi.eval, rep_hi.eval_mem⟩ : OAGModel F hP hE hD) = 0 :=
        OAGModel.ext (by simp [ReducedRep.eval, rep_hi, hempty.1, hempty.2])
      rw [hu_split, hhi0, add_zero]
    · -- For each `κ ∈ keys_hi`, pick a jump `j_κ` with `jumpUnit j_κ ∉ H` and `j_κ.1 < κ.1.1`:
      have hex_jκ : ∀ κ ∈ keys_hi, ∃ j : JumpPt (P := P) (E := E) (D := D) col,
          jumpUnit F hP hE hD j ∉ H ∧ j.1 < κ.1.1 := by
        intro κ hκ
        have hnot_le : ¬ cutOf F hP hE hD κ.1.1 ≤ H := not_le_of_gt (Finset.mem_filter.1 hκ).2
        rw [csub_le_iff_jumpUnit] at hnot_le; push Not at hnot_le
        obtain ⟨j, hj_cut, hj_notH⟩ := hnot_le
        exact ⟨j, hj_notH, (jumpUnit_mem_cutOf_iff κ.1.1 j).1 hj_cut⟩
      choose jκ hjκ using hex_jκ
      let hiJumps : Finset (JumpPt (P := P) (E := E) (D := D) col) :=
        supp_out ∪ keys_hi.attach.image (fun κ => jκ κ.1 κ.2)
      have hhi_ne : hiJumps.Nonempty := by
        by_cases h1 : supp_out.Nonempty
        · exact h1.mono Finset.subset_union_left
        · rw [Finset.not_nonempty_iff_eq_empty] at h1
          have h2 : keys_hi.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hempty ⟨h1, h⟩
          obtain ⟨κ, hκ⟩ := h2
          exact ⟨jκ κ hκ, Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨κ, hκ⟩, Finset.mem_attach _ _, rfl⟩)⟩
      let jmin := hiJumps.min' hhi_ne
      have hjmin_notH : jumpUnit F hP hE hD jmin ∉ H := by
        have hmem := Finset.min'_mem hiJumps hhi_ne
        rcases Finset.mem_union.1 hmem with h1 | h2
        · exact (Finset.mem_filter.1 h1).2
        · obtain ⟨κ, _, hEq⟩ := Finset.mem_image.1 h2
          dsimp only [jmin]; rw [← hEq]; exact (hjκ κ.1 κ.2).1
      -- Since `H ≠ cutOf jmin.1`, there is `j_1 < jmin` with `jumpUnit j_1 ∉ H`!
      have hlt_jmin : H < cutOf F hP hE hD jmin.1 := by
        rcases lt_trichotomy H (cutOf F hP hE hD jmin.1) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq (hnot_cut jmin.1)
        · exfalso
          have : jumpUnit F hP hE hD jmin ∈ H := by
            have hnot_le : ¬ H ≤ cutOf F hP hE hD jmin.1 := not_le_of_gt hgt
            rw [csub_le_iff_jumpUnit] at hnot_le; push Not at hnot_le
            obtain ⟨j', hj'H, hj'_not⟩ := hnot_le
            rw [jumpUnit_mem_cutOf_iff] at hj'_not; push Not at hj'_not
            rcases eq_or_lt_of_le hj'_not with heq_j | hlt_j
            · have : j' = jmin := Subtype.ext heq_j.symm; rwa [← this]
            · exact jumpUnit_mem_of_lt H hlt_j hj'H
          exact hjmin_notH this
      have hex_j1 : ∃ j_1 : JumpPt (P := P) (E := E) (D := D) col,
          jumpUnit F hP hE hD j_1 ∉ H ∧ j_1 < jmin := by
        have hnot_le : ¬ cutOf F hP hE hD jmin.1 ≤ H := not_le_of_gt hlt_jmin
        rw [csub_le_iff_jumpUnit] at hnot_le; push Not at hnot_le
        obtain ⟨j_1, hj1_cut, hj1_notH⟩ := hnot_le
        exact ⟨j_1, hj1_notH, (jumpUnit_mem_cutOf_iff jmin.1 j_1).1 hj1_cut⟩
      obtain ⟨j_1, hj1_notH, hj1_lt_min⟩ := hex_j1
      have hH_lt_j1 : H < cutOf F hP hE hD j_1.1 := by
        rcases lt_trichotomy H (cutOf F hP hE hD j_1.1) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq (hnot_cut j_1.1)
        · exfalso
          have hnot_le : ¬ H ≤ cutOf F hP hE hD j_1.1 := not_le_of_gt hgt
          rw [csub_le_iff_jumpUnit] at hnot_le; push Not at hnot_le
          obtain ⟨j', hj'H, hj'_not⟩ := hnot_le
          rw [jumpUnit_mem_cutOf_iff] at hj'_not; push Not at hj'_not
          rcases eq_or_lt_of_le hj'_not with heq_j | hlt_j
          · exact hj1_notH (Subtype.ext heq_j.symm ▸ hj'H)
          · exact hj1_notH (jumpUnit_mem_of_lt H hlt_j hj'H)
      -- Apply `hu_plus 0 (cutOf j_1.1) hH_lt_j1` and `mem_nsmul_of_above_cut`!
      obtain ⟨h', hh', g', hu_eq'⟩ := hu_plus 0 (cutOf F hP hE hD j_1.1) hH_lt_j1
      simp only [pow_one] at hu_eq'
      have hhi_mem : ∃ g_hi : OAGModel F hP hE hD,
          (⟨rep_hi.eval, rep_hi.eval_mem⟩ : OAGModel F hP hE hD) = p • g_hi := by
        apply mem_nsmul_of_above_cut hPnodup pIdx j_1 rep_hi
        · intro j hj
          exact lt_of_lt_of_le hj1_lt_min (Finset.min'_le hiJumps j (Finset.mem_union_left _ hj))
        · intro κ hκ
          have hle := Finset.min'_le hiJumps (jκ κ hκ)
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨κ, hκ⟩, Finset.mem_attach _ _, rfl⟩))
          exact lt_trans (lt_of_lt_of_le hj1_lt_min hle) (hjκ κ hκ).2
        · refine ⟨h' - (h1 + h2), (cutOf F hP hE hD j_1.1).sub_mem hh' (le_of_lt hH_lt_j1 _ (H.add_mem hh1 hh2)),
            g' - g2, ?_⟩
          rw [smul_sub]
          have : (⟨rep_hi.eval, rep_hi.eval_mem⟩ : OAGModel F hP hE hD) = u 0 - (h1 + h2) - p • g2 := by
            rw [hu_split]; abel
          rw [this, hu_eq']; abel
      obtain ⟨g_hi, hg_hi⟩ := hhi_mem
      refine ⟨h1 + h2, H.add_mem hh1 hh2, g2 + g_hi, ?_⟩
      rw [hu_split, hg_hi, smul_add]; abel
  obtain ⟨h, hh, g, heq⟩ := h1
  exact hu_ind (fun _ => 1) (fun _ => hp.one_lt) ⟨0, one_ne_zero⟩ ⟨h, hh, g, by simpa using heq⟩

end RealizeCuts

end FODecide.OrderedAbelianGroups
