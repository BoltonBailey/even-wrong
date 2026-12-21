/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsRealize3

/-!
# Ordered Abelian Groups — Realization Part 4: Quotient Dimensions & `spineAxioms_realize`

Proves:
- `pigeonhole_zmod`: finite `𝔽_p`-linear dependence when `δ < r`.
- `hasQuotDimAtLeast_cutOf_jump_iff`: exact `𝔽_p`-dimension at dense jumps.
- `hasQuotDimAtLeast_cutOf_limit_iff`: exact `𝔽_p`-dimension at limit points.
- `oagModel_spine_iso`: `OAGSpine (OAGModel F hP hE hD) P ≃o S` preserving `oagSpineCol P E D`.
- `spineAxioms_realize`: every colored linear order satisfying `spineAxioms` has the same
  first-order truth value on any `COForm` sentence as the spine of some nontrivial OAG.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open FODecide.ColoredOrders

/-! ### Helper 1: Pigeonhole Linear Dependence over `ZMod p` -/

theorem pigeonhole_zmod {p r δ : ℕ} (hp : p.Prime) (hlt : δ < r)
    (M : Fin r → Fin δ → ZMod p) :
    ∃ c : Fin r → ℕ, (∀ t, c t < p) ∧ (∃ t, c t ≠ 0) ∧
      ∀ i : Fin δ, (∑ t : Fin r, (c t : ZMod p) * M t i) = 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let f : (Fin r → Fin p) → (Fin δ → ZMod p) :=
    fun a i => ∑ t : Fin r, ((a t).val : ZMod p) * M t i
  have hcard : Fintype.card (Fin δ → ZMod p) < Fintype.card (Fin r → Fin p) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right hp.one_lt hlt
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let c : Fin r → ℕ := fun t => ((a t).val + p - (b t).val) % p
  have hc_lt : ∀ t, c t < p := fun t => Nat.mod_lt _ hp.pos
  have hc_ne : ∃ t, c t ≠ 0 := by
    have hex : ∃ t, a t ≠ b t := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨t, ht⟩ := hex
    refine ⟨t, fun h0 => ht (Fin.ext ?_)⟩
    have hdvd : p ∣ (a t).val + p - (b t).val := Nat.dvd_of_mod_eq_zero h0
    have ha := (a t).isLt; have hb := (b t).isLt
    obtain ⟨q, hq⟩ := hdvd
    have hlt2 : (a t).val + p - (b t).val < 2 * p := by omega
    have hq_lt : q < 2 := by nlinarith
    interval_cases q <;> omega
  have hc_cast : ∀ t, (c t : ZMod p) = ((a t).val : ZMod p) - ((b t).val : ZMod p) := by
    intro t
    have h1 : (c t : ZMod p) = (((a t).val + p - (b t).val : ℕ) : ZMod p) := by
      dsimp only [c]; exact ZMod.natCast_mod _ p
    have hb_le : (b t).val ≤ (a t).val + p := by have := (b t).isLt; omega
    rw [h1, Nat.cast_sub hb_le, Nat.cast_add, ZMod.natCast_self, add_zero]
  refine ⟨c, hc_lt, hc_ne, fun i => ?_⟩
  have hi : f a i = f b i := congrFun heq i
  have hsub : f a i - f b i = 0 := sub_eq_zero.2 hi
  rw [← hsub]; dsimp only [f]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _
  rw [hc_cast t, sub_mul]

/-! ### Helper 2: `allValidColors` is `Nodup` (so `colorSpecAt` is injective) -/

theorem nodup_listPow {α : Type} {xs : List α} (hxs : xs.Nodup) :
    ∀ n : ℕ, (listPow xs n).Nodup
  | 0 => by simp [listPow]
  | n + 1 => by
    unfold listPow
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_listPow hxs n).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    exact hxs.pairwise_of_forall_ne fun a _ b _ hab => by
      intro l hl1 hl2
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl1
      obtain ⟨_, _, hEq⟩ := List.mem_map.1 hl2
      exact hab (List.cons.inj hEq).1.symm

theorem allValidColors_nodup (kP E D : ℕ) : (allValidColors kP E D).Nodup := by
  unfold allValidColors
  dsimp only
  have h1 : (listPow (List.range (D + 1)) kP).Nodup := nodup_listPow List.nodup_range kP
  have h2 : (listPow (listPow (List.range (D + 1)) E) kP).Nodup :=
    nodup_listPow (nodup_listPow List.nodup_range E) kP
  have hdense : ((listPow (List.range (D + 1)) kP).map fun ds =>
      ({ isJump := true, isDisc := false, delta := ds.map (fun d => List.replicate (E - 1) 0 ++ [d]) } : OAGColorSpec)).Nodup := by
    apply h1.map
    intro ds1 ds2 hEq
    have hd : ds1.map (fun d => List.replicate (E - 1) 0 ++ [d]) =
        ds2.map (fun d => List.replicate (E - 1) 0 ++ [d]) := congrArg OAGColorSpec.delta hEq
    have hinj : Function.Injective (fun d : ℕ => List.replicate (E - 1) 0 ++ [d]) := fun a b h => by
      have := List.append_cancel_left h; exact List.cons.inj this |>.1
    exact List.map_injective_iff.2 hinj hd
  have hlim : ((listPow (listPow (List.range (D + 1)) E) kP).filterMap fun mat =>
      if mat.any (fun row => row.any (fun v => decide (v ≥ 1))) then
        some ({ isJump := false, isDisc := false, delta := mat } : OAGColorSpec)
      else none).Nodup := by
    refine h2.filterMap fun m1 m2 cs h1 h2 => ?_
    split_ifs at h1 h2 <;> try simp at h1 <;> try simp at h2
    exact (congrArg OAGColorSpec.delta h1).trans (congrArg OAGColorSpec.delta h2).symm
  rw [List.nodup_cons]
  refine ⟨?_, hdense.append hlim ?_⟩
  · intro hmem
    simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hmem
    rcases hmem with ⟨ds, _, hEq⟩ | ⟨mat, _, hEq⟩
    · have := congrArg OAGColorSpec.isDisc hEq; simp at this
    · split_ifs at hEq; injection hEq with hEq'
      have := congrArg OAGColorSpec.isDisc hEq'; simp at this
  · rw [List.disjoint_iff_ne]
    intro c1 hc1 c2 hc2 hEq
    obtain ⟨ds, _, rfl⟩ := List.mem_map.1 hc1
    obtain ⟨mat, _, hmat⟩ := List.mem_filterMap.1 hc2
    split_ifs at hmat; injection hmat with hmat'; subst hmat'
    have := congrArg OAGColorSpec.isJump hEq; simp at this

theorem colorSpecAt_injective {kP E D : ℕ} : Function.Injective (colorSpecAt kP E D) := by
  intro r1 r2 h
  unfold colorSpecAt at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (allValidColors_nodup kP E D)).1 h)

private theorem archVec_sum_apply {ι : Type*} {K : ℕ} (s : Finset ι) (f : ι → ArchVec K) (c : Fin K) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (f a c + ·) ih

private theorem rat_div_den_dvd (a : ℤ) (b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den ∣ b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
  have hdnz : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hbnz : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    field_simp [hdnz, hbnz] at hq; linarith
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hdvd_z : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
  have hdvd_n : q.den ∣ q.num.natAbs * b := by
    have := Int.natAbs_dvd_natAbs.2 hdvd_z
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_n

/-! ### Helper 3: Jump Quotient Dimension (`HasQuotDimAtLeast` at Dense Jumps) -/

section RealizeQuotDims

variable {P : List ℕ} {E D : ℕ} {S : Type} [LinearOrder S]
  {col : S → Fin (numColors P.length E D)}
  {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime} {hE : 1 ≤ E} {hD : 1 ≤ D}

/-- For a dense jump `j : JumpPt col` (`isDisc = false`),
    `HasQuotDimAtLeast P[pIdx] (cutOf j.1) E 0 r ↔ r ≤ (ptSpec col j.1).getDelta pIdx (E - 1)`! -/
theorem hasQuotDimAtLeast_cutOf_jump_iff (hPnodup : P.Nodup)
    (j : JumpPt (P := P) (E := E) (D := D) col)
    (hnd : (ptSpec (P := P) (E := E) (D := D) col j.1).isDisc = false)
    (pIdx : Fin P.length) (r : ℕ) :
    HasQuotDimAtLeast (P[pIdx.val]'pIdx.isLt) (cutOf F hP hE hD j.1) E 0 r ↔
      r ≤ (ptSpec (P := P) (E := E) (D := D) col j.1).getDelta pIdx.val (E - 1) := by
  classical
  set p := P[pIdx.val]'pIdx.isLt
  have hp : p.Prime := hP p (List.getElem_mem pIdx.isLt)
  set δ := (ptSpec (P := P) (E := E) (D := D) col j.1).getDelta pIdx.val (E - 1)
  have hδ_le : δ ≤ D := colorSpecAt_delta_le hD (col j.1) pIdx.val (E - 1)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hq
    by_contra hlt_r; push Not at hlt_r
    obtain ⟨u, hu_plus, hu_ind⟩ := hq
    -- For each `t : Fin r`, apply `hu_plus t (archUpper (jumpUnit j))`:
    -- since `cutOf j.1 = archLower (jumpUnit j) < archUpper (jumpUnit j)`,
    -- `u t = h_t + p^E • g_t` with `h_t ∈ archUpper (jumpUnit j)`, so `h_t = 0 ∨ leadIdx h_t ≤ j`!
    have hlt_upper : cutOf F hP hE hD j.1 < archUpper (jumpUnit F hP hE hD j) := by
      have h1 : cutOf F hP hE hD j.1 = archLower (jumpUnit F hP hE hD j) := by
        have hidx : leadIdx (jumpUnit F hP hE hD j) (jumpUnit_ne_zero j) = j :=
          (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
        rw [archLower_eq_cutOf (jumpUnit_ne_zero j), hidx]
      rw [h1]; exact archLower_lt_archUpper (jumpUnit_ne_zero j)
    have hdecomp : ∀ t : Fin r, ∃ (v : ArchVec (1 + P.length * D)) (_ : v ∈ jumpSubgroup P E D (ptSpec col j.1))
        (h0 : OAGModel F hP hE hD) (_ : h0 ∈ cutOf F hP hE hD j.1) (g : OAGModel F hP hE hD),
        u t = singleElem F hP hE hD j v ‹_› + h0 + p • g := by
      intro t
      obtain ⟨ht, hht, gt, hut⟩ := hu_plus t (archUpper (jumpUnit F hP hE hD j)) hlt_upper
      have hpE : p ^ E • gt = p • (p ^ (E - 1) • gt) := by
        rw [← mul_smul, ← pow_succ', show E - 1 + 1 = E by omega]
      -- Show `ht = 0 ∨ leadIdx ht ≤ j`:
      have hht_le : ∀ hht0 : ht ≠ 0, leadIdx ht hht0 ≤ j := by
        intro hht0
        obtain ⟨n, hn⟩ := (archUpper_mem_iff_exists_nsmul ht).1 hht
        by_contra hgt_j; push Not at hgt_j
        have hidx : leadIdx (jumpUnit F hP hE hD j) (jumpUnit_ne_zero j) = j :=
          (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
        have hlt_n := nsmul_abs_lt_of_leadIdx_lt (jumpUnit_ne_zero j) hht0
          (by rw [hidx]; exact hgt_j) n
        exact not_lt_of_ge hn hlt_n
      by_cases hht0 : ht = 0
      · refine ⟨0, (jumpSubgroup P E D _).zero_mem, 0, (cutOf F hP hE hD j.1).zero_mem,
          p ^ (E - 1) • gt, ?_⟩
        rw [hut, hht0, hpE, zero_add, add_zero]
        have : singleElem F hP hE hD j 0 (jumpSubgroup P E D _).zero_mem = 0 :=
          OAGModel.ext (singleGerm_zero j)
        rw [this, zero_add]
      · rcases eq_or_lt_of_le (hht_le hht0) with heq_j | hlt_j
        · let v := leadVal ht hht0
          have hv_mem : v ∈ jumpSubgroup P E D (ptSpec col j.1) := heq_j ▸ leadVal_mem ht hht0
          let h0 := ht - singleElem F hP hE hD j v hv_mem
          have hh0_cut : h0 ∈ cutOf F hP hE hD j.1 := by
            rw [mem_cutOf_iff]
            by_cases h0_eq : h0 = 0
            · exact Or.inl h0_eq
            · right; refine ⟨h0_eq, ?_⟩
              obtain ⟨fht, hfht, Nht, hNht⟩ := leadData_spec ht hht0
              obtain ⟨fh0, hfh0, Nh0, hNh0⟩ := leadData_spec h0 h0_eq
              have hsub : GermSeq.mk fh0 = GermSeq.mk (fun N j' => fht N j' - (if j' = j then v else 0)) := by
                rw [← hfh0]; dsimp only [h0]; rw [OAGModel.val_sub, hfht]
                have hs : (singleElem F hP hE hD j v hv_mem).val = GermSeq.mk (fun _ j' => if j' = j then v else 0) := rfl
                rw [hs, GermSeq.mk_sub]; rfl
              obtain ⟨N3, hN3⟩ := GermSeq.eq_iff.1 hsub
              by_contra hge_j; push Not at hge_j
              let N := max (max Nht Nh0) N3
              have h1 := (hNh0 N (le_trans (le_max_right _ _) (le_max_left _ _))).1
              have h2 := congrFun (hN3 N (le_max_right _ _)) (leadIdx h0 h0_eq)
              rw [h1] at h2
              rcases eq_or_lt_of_le hge_j with heq_d | hlt_d
              · have hEq_j : leadIdx h0 h0_eq = j := Subtype.ext heq_d.symm
                have hNht' := (hNht N (le_trans (le_max_left _ _) (le_max_left _ _))).1
                rw [heq_j] at hNht'
                rw [hEq_j, if_pos rfl, hNht', sub_self] at h2
                exact leadVal_ne_zero h0 h0_eq h2
              · have hNht' := (hNht N (le_trans (le_max_left _ _) (le_max_left _ _))).2 (leadIdx h0 h0_eq)
                  (by rw [heq_j]; exact hlt_d)
                have hne_j : leadIdx h0 h0_eq ≠ j := fun h => ne_of_gt hlt_d (congrArg Subtype.val h)
                rw [if_neg hne_j, hNht', sub_zero] at h2
                exact leadVal_ne_zero h0 h0_eq h2
          refine ⟨v, hv_mem, h0, hh0_cut, p ^ (E - 1) • gt, ?_⟩
          rw [hut, hpE]; dsimp only [h0]; abel
        · refine ⟨0, (jumpSubgroup P E D _).zero_mem, ht, (mem_cutOf_iff j.1 ht).2 (Or.inr ⟨hht0, hlt_j⟩),
            p ^ (E - 1) • gt, ?_⟩
          have : singleElem F hP hE hD j 0 (jumpSubgroup P E D _).zero_mem = 0 :=
            OAGModel.ext (singleGerm_zero j)
          rw [this, zero_add, hut, hpE]
    choose vt hvt h0t hh0t gt hgt using hdecomp
    -- Map `vt t` into `Fin δ → ZMod p` via `(num : ZMod p) * (den : ZMod p)⁻¹`!
    let toZMod (q : ℚ) : ZMod p := (q.num : ZMod p) * (q.den : ZMod p)⁻¹
    have htoZMod_add : ∀ q1 q2 : ℚ, Nat.Coprime q1.den p → Nat.Coprime q2.den p →
        toZMod (q1 + q2) = toZMod q1 + toZMod q2 := by
      intro q1 q2 hc1 hc2
      have hu1 : ((q1.den : ZMod p)) ≠ 0 := fun h => by
        have hdvd := (ZMod.natCast_eq_zero_iff q1.den p).1 h
        have := Nat.dvd_gcd hdvd (dvd_refl p); rw [hc1.gcd_eq_one] at this; exact hp.not_dvd_one this
      have hu2 : ((q2.den : ZMod p)) ≠ 0 := fun h => by
        have hdvd := (ZMod.natCast_eq_zero_iff q2.den p).1 h
        have := Nat.dvd_gcd hdvd (dvd_refl p); rw [hc2.gcd_eq_one] at this; exact hp.not_dvd_one this
      have hc12 : Nat.Coprime (q1 + q2).den p := (hc1.mul_left hc2).coprime_dvd_left (Rat.add_den_dvd q1 q2)
      have hu12 : (((q1 + q2).den : ZMod p)) ≠ 0 := fun h => by
        have hdvd := (ZMod.natCast_eq_zero_iff (q1 + q2).den p).1 h
        have := Nat.dvd_gcd hdvd (dvd_refl p); rw [hc12.gcd_eq_one] at this; exact hp.not_dvd_one this
      haveI : Fact p.Prime := ⟨hp⟩
      -- Cross-multiply: `(q1 + q2).num * q1.den * q2.den = (q1.num * q2.den + q2.num * q1.den) * (q1 + q2).den` in `ℤ`!
      have hrat_eq : ((q1 + q2).num : ℚ) * (q1.den : ℚ) * (q2.den : ℚ) =
          ((q1.num : ℚ) * (q2.den : ℚ) + (q2.num : ℚ) * (q1.den : ℚ)) * ((q1 + q2).den : ℚ) := by
        have hq1 := Rat.num_div_den q1
        have hq2 := Rat.num_div_den q2
        have hq12 := Rat.num_div_den (q1 + q2)
        have hd1 : (q1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q1.den_nz
        have hd2 : (q2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q2.den_nz
        have hd12 : ((q1 + q2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q1 + q2).den_nz
        have hsum : ((q1 + q2).num : ℚ) / ((q1 + q2).den : ℚ) =
            (q1.num : ℚ) / (q1.den : ℚ) + (q2.num : ℚ) / (q2.den : ℚ) := by
          rw [hq1, hq2, hq12]
        field_simp at hsum; linarith
      have hint_eq : (q1 + q2).num * (q1.den : ℤ) * (q2.den : ℤ) =
          (q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ)) * ((q1 + q2).den : ℤ) := by
        exact_mod_cast hrat_eq
      have hzmod_eq : ((q1 + q2).num : ZMod p) * (q1.den : ZMod p) * (q2.den : ZMod p) =
          ((q1.num : ZMod p) * (q2.den : ZMod p) + (q2.num : ZMod p) * (q1.den : ZMod p)) * ((q1 + q2).den : ZMod p) := by
        have := congrArg (Int.cast (R := ZMod p)) hint_eq
        simpa using this
      dsimp only [toZMod]
      field_simp [hu1, hu2, hu12]
      linear_combination hzmod_eq
    have htoZMod_nsmul : ∀ (n : ℕ) (q : ℚ), Nat.Coprime q.den p →
        toZMod (n • q) = (n : ZMod p) * toZMod q := by
      intro n q hcq
      induction n with
      | zero => simp [toZMod]
      | succ n ih =>
        have hcn : Nat.Coprime (n • q).den p := by
          have : (n • q) = (n : ℚ) * q := by simp
          rw [this]
          exact (Nat.coprime_one_left p).mul_left hcq |>.coprime_dvd_left
            (by simpa using Rat.mul_den_dvd (n : ℚ) q)
        rw [succ_nsmul, htoZMod_add _ _ hcn hcq, ih, Nat.cast_succ, add_mul, one_mul]
    let M : Fin r → Fin δ → ZMod p := fun t i =>
      toZMod (vt t (coordIdx pIdx ⟨i.val, lt_of_lt_of_le i.isLt hδ_le⟩))
    obtain ⟨c, hcp, hcne, hM0⟩ := pigeonhole_zmod hp hlt_r M
    -- Let `w := ∑ t, c t • vt t ∈ jumpSubgroup P E D (ptSpec col j.1)`:
    let w : ArchVec (1 + P.length * D) := ∑ t : Fin r, c t • vt t
    have hw_mem : w ∈ jumpSubgroup P E D (ptSpec col j.1) :=
      (jumpSubgroup P E D _).sum_mem fun t _ => (jumpSubgroup P E D _).nsmul_mem (hvt t) _
    -- Show `w = p • w'` for `w' := (1 / p : ℚ) • w ∈ jumpSubgroup P E D (ptSpec col j.1)`!
    let w' : ArchVec (1 + P.length * D) := fun idx => w idx / (p : ℚ)
    have hw'_mem : w' ∈ jumpSubgroup P E D (ptSpec col j.1) := by
      change (if (ptSpec col j.1).isDisc then _ else _)
      rw [if_neg (by simp [hnd])]
      have hw_spec := hw_mem
      change (if (ptSpec col j.1).isDisc then _ else _) at hw_spec
      rw [if_neg (by simp [hnd])] at hw_spec
      intro qIdx i
      have hqi := hw_spec qIdx i
      split_ifs with hi
      · simp only [hi, ↓reduceIte] at hqi
        by_cases hqp : qIdx = pIdx
        · subst hqp
          -- Show `(p : ℤ) ∣ (w (coordIdx qIdx i)).num`!
          have hcop_t : ∀ t : Fin r, Nat.Coprime (vt t (coordIdx qIdx i)).den p := fun t => by
            have ht := hvt t
            change (if (ptSpec col j.1).isDisc then _ else _) at ht
            rw [if_neg (by simp [hnd])] at ht
            have hti := ht qIdx i; rwa [if_pos hi] at hti
          have htoZ : toZMod (w (coordIdx qIdx i)) = 0 := by
            have hsum_toZ : ∀ (U : Finset (Fin r)),
                toZMod (∑ t ∈ U, c t • vt t (coordIdx qIdx i)) =
                  ∑ t ∈ U, (c t : ZMod p) * toZMod (vt t (coordIdx qIdx i)) ∧
                Nat.Coprime (∑ t ∈ U, c t • vt t (coordIdx qIdx i)).den p := by
              intro U; induction U using Finset.induction_on with
              | empty => exact ⟨by simp [toZMod], by simpa using Nat.coprime_one_left p⟩
              | insert a s ha ih =>
                have hca : Nat.Coprime (c a • vt a (coordIdx qIdx i)).den p := by
                  have : c a • vt a (coordIdx qIdx i) = (c a : ℚ) * vt a (coordIdx qIdx i) := by simp
                  rw [this]
                  exact ((Nat.coprime_one_left p).mul_left (hcop_t a)).coprime_dvd_left
                    (by simpa using Rat.mul_den_dvd (c a : ℚ) _)
                rw [Finset.sum_insert ha, Finset.sum_insert ha,
                    htoZMod_add _ _ hca ih.2, htoZMod_nsmul _ _ (hcop_t a), ih.1]
                exact ⟨rfl, (hca.mul_left ih.2).coprime_dvd_left (Rat.add_den_dvd _ _)⟩
            have h1 := (hsum_toZ Finset.univ).1
            have hw_eq : w (coordIdx qIdx i) = ∑ t : Fin r, c t • vt t (coordIdx qIdx i) := by
              dsimp only [w]; rw [archVec_sum_apply]; rfl
            rw [hw_eq, h1]
            exact hM0 ⟨i.val, hi⟩
          have hdvd_num : (p : ℤ) ∣ (w (coordIdx qIdx i)).num := by
            haveI : Fact p.Prime := ⟨hp⟩
            have hu : ((w (coordIdx qIdx i)).den : ZMod p) ≠ 0 := fun h => by
              have hd := (ZMod.natCast_eq_zero_iff _ p).1 h
              have := Nat.dvd_gcd hd (dvd_refl p); rw [hqi.gcd_eq_one] at this; exact hp.not_dvd_one this
            have hnum0 : ((w (coordIdx qIdx i)).num : ZMod p) = 0 := by
              dsimp only [toZMod] at htoZ
              have := mul_eq_zero.1 htoZ
              exact this.resolve_right (inv_ne_zero hu)
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hnum0
          obtain ⟨k_num, hk_num⟩ := hdvd_num
          have hw'_eq : w' (coordIdx qIdx i) = (k_num : ℚ) / ((w (coordIdx qIdx i)).den : ℚ) := by
            dsimp only [w']
            conv_lhs => rw [← Rat.num_div_den (w (coordIdx qIdx i))]
            rw [hk_num]; push_cast
            have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
            field_simp [hp0]
          rw [hw'_eq]
          have hdvd_den : ((k_num : ℚ) / ((w (coordIdx qIdx i)).den : ℚ)).den ∣ (w (coordIdx qIdx i)).den :=
            rat_div_den_dvd k_num (w (coordIdx qIdx i)).den (w (coordIdx qIdx i)).den_nz
          exact hqi.coprime_dvd_left hdvd_den
        · -- `qIdx ≠ pIdx`: `P[qIdx] ≠ p` (by `hPnodup`), so `den (w / p) ∣ den w * p` is still coprime to `P[qIdx]`!
          have hq_prime : (P[qIdx.val]'qIdx.isLt).Prime := hP _ (List.getElem_mem qIdx.isLt)
          have hne_pq : p ≠ P[qIdx.val]'qIdx.isLt := fun h =>
            hqp (Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).1 h.symm))
          have hcop_pq : Nat.Coprime p (P[qIdx.val]'qIdx.isLt) :=
            (Nat.coprime_primes hp hq_prime).2 hne_pq
          have hw'_eq : w' (coordIdx qIdx i) = w (coordIdx qIdx i) * ((1 : ℚ) / (p : ℚ)) := by
            dsimp only [w']; ring
          rw [hw'_eq]
          have hden_inv : ((1 : ℚ) / (p : ℚ)).den ∣ p :=
            rat_div_den_dvd 1 p hp.ne_zero
          exact (hqi.mul_left (hcop_pq.coprime_dvd_left hden_inv)).coprime_dvd_left (Rat.mul_den_dvd _ _)
      · simp only [hi, ↓reduceIte] at hqi
        dsimp only [w']; rw [hqi, zero_div]
    have hw_eq_p : w = p • w' := by
      funext idx
      change w idx = (p : ℚ) * (w idx / (p : ℚ))
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      field_simp [hp0]
    -- Contradict `hu_ind c hcp hcne`!
    refine hu_ind c hcp hcne ?_
    refine ⟨∑ t : Fin r, c t • h0t t, (cutOf F hP hE hD j.1).sum_mem Finset.univ (fun t _ =>
      (cutOf F hP hE hD j.1).nsmul_mem (hh0t t) _),
      singleElem F hP hE hD j w' hw'_mem + ∑ t : Fin r, c t • gt t, ?_⟩
    have hsum_single : (∑ t : Fin r, c t • singleElem F hP hE hD j (vt t) (hvt t)) =
        p • singleElem F hP hE hD j w' hw'_mem := by
      apply OAGModel.ext
      have hval_sum : ∀ (U : Finset (Fin r)),
          (∑ t ∈ U, c t • singleElem F hP hE hD j (vt t) (hvt t)).val =
          singleGerm j (∑ t ∈ U, c t • vt t) := by
        intro U; induction U using Finset.induction_on with
        | empty => exact (singleGerm_zero j).symm
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih,
              OAGModel.val_nsmul, singleGerm_add]
          congr 1; exact singleGerm_nsmul (c a) j (vt a)
      rw [hval_sum Finset.univ, OAGModel.val_nsmul]
      change singleGerm j w = p • singleGerm j w'
      rw [hw_eq_p]; exact (singleGerm_nsmul p j w').symm
    calc (∑ t : Fin r, c t • u t)
        = ∑ t : Fin r, c t • (singleElem F hP hE hD j (vt t) (hvt t) + h0t t + p • gt t) :=
          Finset.sum_congr rfl fun t _ => by rw [hgt t]
      _ = (∑ t : Fin r, c t • singleElem F hP hE hD j (vt t) (hvt t)) +
          (∑ t : Fin r, c t • h0t t) + p • (∑ t : Fin r, c t • gt t) := by
          simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm _ p]
      _ = (∑ t : Fin r, c t • h0t t) + p • (singleElem F hP hE hD j w' hw'_mem + ∑ t : Fin r, c t • gt t) := by
          rw [hsum_single, smul_add]; abel
  · intro hr
    let u : Fin r → OAGModel F hP hE hD := fun i =>
      singleElem F hP hE hD j (ArchVec.unit (coordIdx pIdx ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩))
        (unit_coord_mem_jumpSubgroup hnd pIdx ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩
          (lt_of_lt_of_le i.isLt hr))
    refine ⟨u, fun i H' hH' => ?_, fun c hcp ⟨i0, hi0⟩ => ?_⟩
    · -- Since `cutOf j.1 < H'`, `jumpUnit j ∈ H'`, so `u i ∈ H'`!
      have hj_H' : jumpUnit F hP hE hD j ∈ H' := by
        have hnot_le : ¬ H' ≤ cutOf F hP hE hD j.1 := not_le_of_gt hH'
        rw [csub_le_iff_jumpUnit] at hnot_le; push Not at hnot_le
        obtain ⟨j', hj'H', hj'_not⟩ := hnot_le
        rw [jumpUnit_mem_cutOf_iff] at hj'_not; push Not at hj'_not
        rcases eq_or_lt_of_le hj'_not with heq | hlt
        · exact (Subtype.ext heq : j = j') ▸ hj'H'
        · exact jumpUnit_mem_of_lt H' hlt hj'H'
      refine ⟨u i, ?_, 0, by simp⟩
      rw [mem_csub_iff_jumpUnit_mem]; right
      have hui_ne : u i ≠ 0 := singleElem_ne_zero (ne_of_gt (ArchVec.unit_pos _))
      refine ⟨hui_ne, ?_⟩
      have hidx : leadIdx (u i) hui_ne = j := (lead_singleElem (ne_of_gt (ArchVec.unit_pos _))).1
      rwa [hidx]
    · simp only [↓reduceIte]
      rintro ⟨h, hh_cut, g, heq⟩
      let w : ArchVec (1 + P.length * D) :=
        ∑ i : Fin r, c i • ArchVec.unit (coordIdx pIdx ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩)
      have hsum_val : (∑ i : Fin r, c i • u i).val = singleGerm j w := by
        have haux : ∀ (U : Finset (Fin r)),
            (∑ i ∈ U, c i • u i).val =
            singleGerm j (∑ i ∈ U, c i • ArchVec.unit (coordIdx pIdx ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩)) := by
          intro U; induction U using Finset.induction_on with
          | empty => exact (singleGerm_zero j).symm
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih,
                OAGModel.val_nsmul, singleGerm_add]
            congr 1; exact singleGerm_nsmul (c a) j _
        exact haux Finset.univ
      let cIdx := coordIdx pIdx ⟨i0.val, lt_of_lt_of_le (lt_of_lt_of_le i0.isLt hr) hδ_le⟩
      have hw_coord : w cIdx = (c i0 : ℚ) * ArchVec.unit cIdx cIdx := by
        dsimp only [w]; rw [archVec_sum_apply]
        rw [Finset.sum_eq_single i0]
        · change (c i0 : ℚ) * ArchVec.unit cIdx cIdx = _; rfl
        · intro i _ hne
          have hcne : cIdx ≠ coordIdx pIdx ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩ := fun h => by
            have := coordIdx_injective (a₁ := (pIdx, ⟨i0.val, lt_of_lt_of_le (lt_of_lt_of_le i0.isLt hr) hδ_le⟩))
              (a₂ := (pIdx, ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩)) h
            exact hne (Fin.ext (congrArg Fin.val (Prod.mk.inj this).2).symm)
          change (c i : ℚ) * ArchVec.unit (coordIdx pIdx ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hr) hδ_le⟩) cIdx = 0
          rw [ArchVec.unit_apply_ne hcne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have hw_ne : w ≠ 0 := fun h0 => by
        have hc0 : w cIdx = 0 := congrFun h0 cIdx
        rw [hw_coord] at hc0
        have hu_ne : ArchVec.unit cIdx cIdx ≠ 0 := by
          unfold ArchVec.unit; split_ifs
          · simp [ArchVec.unitRaw]
          · change -(ArchVec.unitRaw cIdx cIdx) ≠ 0; simp [ArchVec.unitRaw]
        exact hi0 (Nat.cast_eq_zero.1 ((mul_eq_zero.1 hc0).resolve_right hu_ne))
      -- Therefore `p • g` has leading `(j, w)`, so `w = p • leadVal g` with `leadVal g ∈ jumpSubgroup`!
      have hsum_ne : (∑ i : Fin r, c i • u i) ≠ 0 := fun h0 => by
        have h0' : singleGerm j w = 0 := by rw [← hsum_val, h0]; rfl
        obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 h0'
        have := congrFun (hN0 N0 (le_refl _)) j
        simp only [↓reduceIte] at this; exact hw_ne this
      have hsum_lead : leadIdx (∑ i : Fin r, c i • u i) hsum_ne = j ∧
          leadVal (∑ i : Fin r, c i • u i) hsum_ne = w :=
        lead_eq_of_spec hsum_ne hw_ne hsum_val (N0 := 0) (fun _ _ =>
          ⟨by simp, fun j' hj' => by simp [ne_of_gt hj']⟩)
      have hpg_ne : p • g ≠ 0 := fun h0 => by
        rw [h0, add_zero] at heq
        rcases (mem_cutOf_iff j.1 _).1 (heq ▸ hh_cut) with h0' | ⟨_, hlt⟩
        · exact hsum_ne h0'
        · rw [hsum_lead.1] at hlt; exact lt_irrefl _ hlt
      have hg_ne : g ≠ 0 := fun h0 => hpg_ne (by simp [h0])
      obtain ⟨_, hg_idx, hg_val⟩ := leadIdx_nsmul hg_ne hp.ne_zero
      have hpg_lead : leadIdx (p • g) hpg_ne = j ∧ leadVal (p • g) hpg_ne = w := by
        rcases (mem_cutOf_iff j.1 h).1 hh_cut with rfl | ⟨hh0, hh_lt⟩
        · rw [zero_add] at heq
          have hc := lead_congr heq.symm hpg_ne
          exact ⟨hc.1.trans hsum_lead.1, hc.2.trans hsum_lead.2⟩
        · obtain ⟨fh, hfh, Nh, hNh⟩ := leadData_spec h hh0
          have hdiff : (p • g).val = GermSeq.mk (fun N j' => (if j' = j then w else 0) - fh N j') := by
            have : (p • g).val = (∑ i : Fin r, c i • u i).val - h.val := by
              rw [heq, OAGModel.val_add]; abel
            rw [this, hsum_val, hfh]; unfold singleGerm; rw [GermSeq.mk_sub]; rfl
          refine lead_eq_of_spec hpg_ne hw_ne hdiff (N0 := Nh) (fun N hN => ?_)
          exact ⟨by simp [(hNh N hN).2 j hh_lt], fun j' hj' => by simp [ne_of_gt hj', (hNh N hN).2 j' (lt_trans hh_lt hj')]⟩
      have hvg_mem : leadVal g hg_ne ∈ jumpSubgroup P E D (ptSpec col j.1) := by
        have hj_eq : leadIdx g hg_ne = j := by rw [← hg_idx, hpg_lead.1]
        exact hj_eq ▸ leadVal_mem g hg_ne
      change (if (ptSpec col j.1).isDisc then _ else _) at hvg_mem
      rw [if_neg (by simp [hnd])] at hvg_mem
      have hcop_g := hvg_mem pIdx ⟨i0.val, lt_of_lt_of_le (lt_of_lt_of_le i0.isLt hr) hδ_le⟩
      rw [if_pos (lt_of_lt_of_le i0.isLt hr)] at hcop_g
      have hcoord_eq : (c i0 : ℚ) * ArchVec.unit cIdx cIdx = (p : ℚ) * leadVal g hg_ne cIdx := by
        have := congrFun (hpg_lead.2.symm.trans hg_val) cIdx
        rw [hw_coord] at this; exact this
      -- Multiply by `(leadVal g hg_ne cIdx).den` to get `(p : ℤ) ∣ ± c i0 * den`!
      have hpm : ArchVec.unit cIdx cIdx = 1 ∨ ArchVec.unit cIdx cIdx = -1 := by
        unfold ArchVec.unit; split_ifs
        · left; simp [ArchVec.unitRaw]
        · right; change -(ArchVec.unitRaw cIdx cIdx) = -1; simp [ArchVec.unitRaw]
      have hdvd_c : p ∣ c i0 := by
        have hq := Rat.num_div_den (leadVal g hg_ne cIdx)
        have hden_nz : ((leadVal g hg_ne cIdx).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (leadVal g hg_ne cIdx).den_nz
        have hrat : (c i0 : ℚ) * ArchVec.unit cIdx cIdx * ((leadVal g hg_ne cIdx).den : ℚ) =
            (p : ℚ) * ((leadVal g hg_ne cIdx).num : ℚ) := by
          rw [hcoord_eq, mul_assoc]
          have hmul : leadVal g hg_ne cIdx * ((leadVal g hg_ne cIdx).den : ℚ) = ((leadVal g hg_ne cIdx).num : ℚ) := by
            conv_lhs => arg 1; rw [← hq]
            exact div_mul_cancel₀ _ hden_nz
          rw [hmul]
        rcases hpm with h1 | h1 <;> rw [h1] at hrat
        · have hint : (c i0 : ℤ) * ((leadVal g hg_ne cIdx).den : ℤ) = (p : ℤ) * (leadVal g hg_ne cIdx).num := by
            have : (c i0 : ℚ) * ((leadVal g hg_ne cIdx).den : ℚ) = (p : ℚ) * ((leadVal g hg_ne cIdx).num : ℚ) := by
              simpa using hrat
            exact_mod_cast this
          have hnat : p ∣ c i0 * (leadVal g hg_ne cIdx).den := by
            have := Int.natAbs_dvd_natAbs.2 (show (p : ℤ) ∣ (c i0 : ℤ) * ((leadVal g hg_ne cIdx).den : ℤ) from ⟨_, hint⟩)
            simpa [Int.natAbs_mul] using this
          exact hcop_g.symm.dvd_of_dvd_mul_right hnat
        · have hint : -((c i0 : ℤ) * ((leadVal g hg_ne cIdx).den : ℤ)) = (p : ℤ) * (leadVal g hg_ne cIdx).num := by
            have : -((c i0 : ℚ) * ((leadVal g hg_ne cIdx).den : ℚ)) = (p : ℚ) * ((leadVal g hg_ne cIdx).num : ℚ) := by
              linarith
            exact_mod_cast this
          have hnat : p ∣ c i0 * (leadVal g hg_ne cIdx).den := by
            have := Int.natAbs_dvd_natAbs.2 (show (p : ℤ) ∣ -((c i0 : ℤ) * ((leadVal g hg_ne cIdx).den : ℤ)) from ⟨_, hint⟩)
            simpa [Int.natAbs_neg, Int.natAbs_mul] using this
          exact hcop_g.symm.dvd_of_dvd_mul_right hnat
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd_c) (not_le_of_gt (hcp i0))

/-! ### Helper 4: Limit Point Quotient Dimension (`HasQuotDimAtLeast` at Limit Points) -/

/-- Peeling `t` steps of `genW κ r s` yields `genW κ (r + t) s + p^(k + 1) • g`! -/
theorem genW_peel_pow {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime}
    {hE : 1 ≤ E} {hD : 1 ≤ D}
    (κ : GenKey (P := P) (E := E) (D := D) col) {r s : ℕ} (hrs : s + 1 ≤ r) (t : ℕ) :
    ∃ g : OAGModel F hP hE hD,
      (⟨genW F hD κ r s, genW_mem_realizeGroup κ hrs⟩ : OAGModel F hP hE hD) =
        (⟨genW F hD κ (r + t) s, genW_mem_realizeGroup κ (by omega)⟩ : OAGModel F hP hE hD) +
        ((P[κ.1.2.1.val]'κ.1.2.1.isLt) ^ (κ.1.2.2.1.val + 1)) • g := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨gt, hgt⟩ := ih
    let b : OAGModel F hP hE hD := ⟨genB F hD κ (r + t), genB_mem_realizeGroup hE κ (r + t)⟩
    let c_b : ℕ := (Qother P κ.1.2.1) ^ (r + t - s)
    refine ⟨gt + c_b • b, ?_⟩
    rw [hgt, smul_add, add_comm (((P[κ.1.2.1.val]'κ.1.2.1.isLt) ^ (κ.1.2.2.1.val + 1)) • gt), ← add_assoc]
    congr 1; apply OAGModel.ext
    simp only [OAGModel.val_add, OAGModel.val_nsmul, b]
    rw [genW_step F hD κ (r + t) s, show r + (t + 1) = r + t + 1 by omega]
    conv_lhs => rw [add_comm]
    congr 1; rw [← mul_smul]

/-- Every `genW κ r s` with `κ.1.1 = x` belongs to `(cutOf x)^{+(κ.k + 1)}`! -/
theorem genW_mem_plus_cutOf {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime}
    {hE : 1 ≤ E} {hD : 1 ≤ D}
    (κ : GenKey (P := P) (E := E) (D := D) col) {r s : ℕ} (hrs : s + 1 ≤ r)
    (H' : CSub (OAGModel F hP hE hD)) (hH' : cutOf F hP hE hD κ.1.1 < H') :
    ∃ h ∈ H', ∃ g : OAGModel F hP hE hD,
      (⟨genW F hD κ r s, genW_mem_realizeGroup κ hrs⟩ : OAGModel F hP hE hD) =
        h + ((P[κ.1.2.1.val]'κ.1.2.1.isLt) ^ (κ.1.2.2.1.val + 1)) • g := by
  have hex_j : ∃ j0 : JumpPt (P := P) (E := E) (D := D) col,
      jumpUnit F hP hE hD j0 ∈ H' ∧ κ.1.1 < j0.1 := by
    have hnot_le : ¬ H' ≤ cutOf F hP hE hD κ.1.1 := not_le_of_gt hH'
    rw [csub_le_iff_jumpUnit] at hnot_le; push Not at hnot_le
    obtain ⟨j0, hj0H', hj0_not⟩ := hnot_le
    rw [jumpUnit_mem_cutOf_iff] at hj0_not; push Not at hj0_not
    have hne : j0.1 ≠ κ.1.1 := fun h => by
      have hκj := κ.2.1; rw [← h, j0.2] at hκj; simp at hκj
    exact ⟨j0, hj0H', lt_of_le_of_ne hj0_not hne.symm⟩
  obtain ⟨j0, hj0H', hκ_lt⟩ := hex_j
  obtain ⟨M, hM⟩ := F.cofinal κ j0.1 hκ_lt
  let M' := max M r
  obtain ⟨g, hg⟩ := genW_peel_pow (F := F) (hP := hP) (hE := hE) (hD := hD) κ hrs (M' - r)
  have hM'_eq : r + (M' - r) = M' := Nat.add_sub_of_le (le_max_right M r)
  refine ⟨⟨genW F hD κ (r + (M' - r)) s, genW_mem_realizeGroup κ (by omega)⟩, ?_, g, hg⟩
  rw [mem_csub_iff_jumpUnit_mem]
  by_cases h0 : (⟨genW F hD κ (r + (M' - r)) s, genW_mem_realizeGroup κ (by omega)⟩ : OAGModel F hP hE hD) = 0
  · exact Or.inl h0
  · right; refine ⟨h0, jumpUnit_mem_of_lt H' ?_ hj0H'⟩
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

/-- **Key Limit Valuation Lemma**:
    Suppose `rep_u` has a key `κ0 ∈ rep_u.keys` at base `x := κ0.1.1`, prime `p := P[pIdx]`,
    exponent `k0 := κ0.k`, and NO other key of `rep_u` has `F.depth κ' < F.depth κ0`
    (for example, all keys of `rep_u` have base `≥ x`, or `κ0` has minimal depth among keys with base `x`
    and no key of `rep_u` has base `< x`!).
    If `rep_u.eval = w + p • g` where EITHER:
    - `w ∈ cutOf x`, OR
    - `k0 + 2 ≤ k_w` (with `k_w ≥ 2`) and `∀ H' > cutOf x, ∃ h ∈ H', ∃ g', w = h + p^k_w • g'`,
    then `(p : ℤ) ∣ rep_u.coeff κ0`! -/
theorem p_dvd_coeff_at_limit {F : ForestData P E D S col} {hP : ∀ p ∈ P, p.Prime}
    (hPnodup : P.Nodup) {hE : 1 ≤ E} {hD : 1 ≤ D}
    (rep_u : ReducedRep F hD) (κ0 : GenKey (P := P) (E := E) (D := D) col)
    (hκ0 : κ0 ∈ rep_u.keys)
    (hno_lt_base : ∀ κ' ∈ rep_u.keys, κ0.1.1 ≤ κ'.1.1)
    (hno_supp_x : ∀ j ∈ rep_u.supp0, κ0.1.1 < j.1)
    (w g : OAGModel F hP hE hD)
    (heq : (⟨rep_u.eval, rep_u.eval_mem⟩ : OAGModel F hP hE hD) = w + (P[κ0.1.2.1.val]'κ0.1.2.1.isLt) • g)
    (hw : w ∈ cutOf F hP hE hD κ0.1.1 ∨
      ∃ k_w : ℕ, κ0.1.2.2.1.val + 2 ≤ k_w ∧ k_w ≤ E ∧
        ∀ H' : CSub (OAGModel F hP hE hD), cutOf F hP hE hD κ0.1.1 < H' →
          ∃ h ∈ H', ∃ g' : OAGModel F hP hE hD, w = h + ((P[κ0.1.2.1.val]'κ0.1.2.1.isLt) ^ k_w) • g') :
    ((P[κ0.1.2.1.val]'κ0.1.2.1.isLt) : ℤ) ∣ rep_u.coeff κ0 := by
  classical
  set pIdx := κ0.1.2.1
  set p := P[pIdx.val]'pIdx.isLt
  have hp : p.Prime := hP p (List.getElem_mem pIdx.isLt)
  obtain ⟨rep_g, hrep_g⟩ := exists_reduced_form hE g.mem
  -- Pick `m ≥ max 1 (max (rep_u.rArg κ0) (rep_g.rArg κ0))` so `(F.jAnc κ0 m).1` is strictly below:
  -- all `j ∈ rep_u.supp0 ∪ rep_g.supp0` with `κ0.1.1 < j.1`, AND
  -- all `κ'.1.1` for `κ' ∈ rep_u.keys ∪ rep_g.keys` with `κ0.1.1 < κ'.1.1`!
  let allSupp : Finset (JumpPt (P := P) (E := E) (D := D) col) := rep_u.supp0 ∪ rep_g.supp0
  let allKeys : Finset (GenKey (P := P) (E := E) (D := D) col) := rep_u.keys ∪ rep_g.keys
  let badPts : Finset S :=
    (allSupp.filter (fun j => κ0.1.1 < j.1)).image Subtype.val ∪
    (allKeys.filter (fun κ' => κ0.1.1 < κ'.1.1)).image (fun κ' => κ'.1.1)
  have hex_m : ∃ m ≥ max 1 (max (rep_u.rArg κ0) (rep_g.rArg κ0)),
      (∀ j ∈ allSupp, κ0.1.1 < j.1 → (F.jAnc κ0 m).1 < j.1) ∧
      (∀ κ' ∈ allKeys, κ0.1.1 < κ'.1.1 → (F.jAnc κ0 m).1 < κ'.1.1) := by
    let m0 := max 1 (max (rep_u.rArg κ0) (rep_g.rArg κ0))
    by_cases hB : badPts.Nonempty
    · have hmin_gt : κ0.1.1 < badPts.min' hB := by
        have hmem := Finset.min'_mem badPts hB
        rcases Finset.mem_union.1 hmem with h1 | h2
        · obtain ⟨j, hj, heq_j⟩ := Finset.mem_image.1 h1
          rw [← heq_j]; exact (Finset.mem_filter.1 hj).2
        · obtain ⟨κ', hκ', heq_k⟩ := Finset.mem_image.1 h2
          rw [← heq_k]; exact (Finset.mem_filter.1 hκ').2
      obtain ⟨M, hM⟩ := F.cofinal κ0 (badPts.min' hB) hmin_gt
      refine ⟨max M m0, le_max_right _ _, fun j hj hgt => ?_, fun κ' hκ' hgt => ?_⟩
      · exact lt_of_lt_of_le (hM _ (le_max_left _ _))
          (Finset.min'_le badPts _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hgt⟩, rfl⟩)))
      · exact lt_of_lt_of_le (hM _ (le_max_left _ _))
          (Finset.min'_le badPts _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨κ', Finset.mem_filter.2 ⟨hκ', hgt⟩, rfl⟩)))
    · refine ⟨m0, le_refl m0, fun j hj hgt => ?_, fun κ' hκ' hgt => ?_⟩
      · exact absurd ⟨j.1, Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hgt⟩, rfl⟩)⟩ hB
      · exact absurd ⟨κ'.1.1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨κ', Finset.mem_filter.2 ⟨hκ', hgt⟩, rfl⟩)⟩ hB
  obtain ⟨m, hm_ge, hm_supp, hm_keys⟩ := hex_m
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_ru : rep_u.rArg κ0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
  have hm_rg : rep_g.rArg κ0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge
  have hjAnc_gt : κ0.1.1 < (F.jAnc κ0 m).1 := lt_of_lt_of_le (F.z_gt κ0 m) (F.z_le_jAnc κ0 m)
  have hm_not_u : F.jAnc κ0 m ∉ rep_u.supp0 := fun hmem =>
    lt_irrefl _ (hm_supp _ (Finset.mem_union_left _ hmem) hjAnc_gt)
  have hm_not_g : F.jAnc κ0 m ∉ rep_g.supp0 := fun hmem =>
    lt_irrefl _ (hm_supp _ (Finset.mem_union_right _ hmem) hjAnc_gt)
  -- Notice: for `rep_u`, NO `κ' ∈ rep_u.keys` has `κ' ≠ κ0` contributing at `F.jAnc κ0 m`!
  -- Because every `κ' ∈ rep_u.keys` has `κ0.1.1 ≤ κ'.1.1`:
  -- if `κ'.1.1 = κ0.1.1` and `κ' ≠ κ0`: disjoint intervals by `interval_disjoint_same_base`!
  -- if `κ0.1.1 < κ'.1.1`: `(F.jAnc κ0 m).1 < κ'.1.1 < F.z κ' m'`!
  have hrep_u_at : ∀ N ≥ F.depth κ0 + 1,
      rep_u.seq N (F.jAnc κ0 m) =
        rep_u.coeff κ0 • wFin F hD (N - F.depth κ0) κ0 (rep_u.rArg κ0) (rep_u.sArg κ0) (F.jAnc κ0 m) := by
    intro N hN
    unfold ReducedRep.seq
    rw [rep_u.val0_zero _ hm_not_u, zero_add]
    rw [Finset.sum_eq_single κ0]
    · intro κ' hκ' hne
      have hw0 : wFin F hD (N - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') (F.jAnc κ0 m) = 0 := by
        by_contra hne0
        obtain ⟨m', _, hlo', hhi'⟩ := wFin_support hne0
        rcases eq_or_lt_of_le (hno_lt_base κ' hκ') with heq_x | hlt_x
        · exact F.interval_disjoint_same_base hne heq_x.symm m' m ⟨hlo', hhi'⟩ ⟨F.z_le_jAnc κ0 m, le_refl _⟩
        · exact not_lt_of_ge (le_of_lt (lt_of_lt_of_le (F.z_gt κ' m') hlo'))
            (hm_keys κ' (Finset.mem_union_left _ hκ') hlt_x)
      rw [hw0, smul_zero]
    · intro h; exact absurd hκ0 h
  rcases hw with hw_cut | ⟨k_w, hk_w_ge, hk_w_le, hw_plus⟩
  · -- Case 1: `w ∈ cutOf κ0.1.1`! `w` vanishes at `F.jAnc κ0 m`!
    have hev_eq : ∃ N0 : ℕ, ∀ N ≥ N0, rep_u.seq N (F.jAnc κ0 m) = p • rep_g.seq N (F.jAnc κ0 m) := by
      have hval_eq : rep_u.eval - p • rep_g.eval = w.val := by
        have := congrArg OAGModel.val heq
        simp only [OAGModel.val_add, OAGModel.val_nsmul, ← hrep_g] at this
        rw [this]; abel
      rcases (mem_cutOf_iff κ0.1.1 w).1 hw_cut with rfl | ⟨hw0, hw_lt⟩
      · rw [OAGModel.val_zero, sub_eq_zero, rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, GermSeq.nsmul_mk] at hval_eq
        obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 hval_eq
        exact ⟨N0, fun N hN => congrFun (hN0 N hN) (F.jAnc κ0 m)⟩
      · obtain ⟨fw, hfw, Nw, hNw⟩ := leadData_spec w hw0
        rw [rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, GermSeq.nsmul_mk, GermSeq.mk_sub, hfw] at hval_eq
        obtain ⟨N1, hN1⟩ := GermSeq.eq_iff.1 hval_eq
        refine ⟨max Nw N1, fun N hN => ?_⟩
        have h1 := congrFun (hN1 N (le_trans (le_max_right _ _) hN)) (F.jAnc κ0 m)
        have h2 := (hNw N (le_trans (le_max_left _ _) hN)).2 (F.jAnc κ0 m) (Subtype.mk_lt_mk.2 (lt_trans hw_lt hjAnc_gt))
        rw [h2] at h1; exact sub_eq_zero.1 h1
    obtain ⟨N0, hN0⟩ := hev_eq
    let N := max N0 (max (rep_u.keys.sup F.depth) (max (rep_g.keys.sup F.depth) (F.depth κ0)) + 1)
    let v_m := wFin F hD (N - F.depth κ0) κ0 1 0 (F.jAnc κ0 m)
    have hv_m_pos : 0 < v_m := by
      have hd : N - F.depth κ0 = (N - F.depth κ0 - 1) + 1 := by omega
      dsimp only [v_m]; rw [hd]
      exact wFin_at_jAnc_pos (F := F) hP (hD := hD) (N - F.depth κ0 - 1) κ0 (s := 0) hm1
    let s_u := rep_u.sArg κ0
    let s_g := if κ0 ∈ rep_g.keys then rep_g.sArg κ0 else 0
    have hmul_eq : (Qother P pIdx ^ (s_u + s_g)) • rep_u.seq N (F.jAnc κ0 m) =
        (Qother P pIdx ^ (s_u + s_g)) • (p • rep_g.seq N (F.jAnc κ0 m)) := by rw [hN0 N (le_max_left _ _)]
    have hLHS := rep_seq_at_jAnc_formula rep_u κ0 m N (s_u + s_g) hm1 (by omega) hm_not_u
      (by omega) (fun _ => hm_ru) (fun _ => by omega)
    have hRHS := rep_seq_at_jAnc_formula rep_g κ0 m N (s_u + s_g) hm1 (by omega) hm_not_g
      (by omega) (fun _ => hm_rg) (fun h => by dsimp only [s_g]; rw [if_pos h]; omega)
    have hAu_dvd : (p : ℤ) ∣ ∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
        rep_u.coeff κ' * ((Qother P pIdx ^ (s_u + s_g) *
          pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ0 : ℕ) : ℤ) := by
      apply Finset.dvd_sum; intro κ' hκ'
      obtain ⟨hκ'_mem, hdep_lt⟩ := Finset.mem_filter.1 hκ'
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (dvd_mul_of_dvd_right
        (dvd_pathCoeff_of_pos (F := F) (hD := hD) (F.depth κ0 - F.depth κ') (by omega) κ' κ0
          (rep_u.rs_valid κ' hκ'_mem) pIdx) _)) _
    rw [smul_comm (Qother P pIdx ^ (s_u + s_g)) p, hLHS, hRHS, ← natCast_zsmul, ← mul_zsmul] at hmul_eq
    simp only [hκ0, ↓reduceIte] at hmul_eq
    have hcoeff_eq : rep_u.coeff κ0 * (Qother P pIdx ^ (s_u + s_g - rep_u.sArg κ0) : ℕ) +
        (∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
          rep_u.coeff κ' * ((Qother P pIdx ^ (s_u + s_g) *
            pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ0 : ℕ) : ℤ)) =
        (p : ℤ) * ((open Classical in if κ0 ∈ rep_g.keys then rep_g.coeff κ0 * (Qother P pIdx ^ (s_u + s_g - rep_g.sArg κ0) : ℕ) else 0) +
          (∑ κ' ∈ rep_g.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_g.coeff κ' * ((Qother P pIdx ^ (s_u + s_g) *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ') κ0 : ℕ) : ℤ))) := by
      generalize hL : rep_u.coeff κ0 * (Qother P pIdx ^ (s_u + s_g - rep_u.sArg κ0) : ℕ) +
          (∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_u.coeff κ' * ((Qother P pIdx ^ (s_u + s_g) *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ0 : ℕ) : ℤ)) = lhsC at hmul_eq ⊢
      generalize hR : (p : ℤ) * ((open Classical in if κ0 ∈ rep_g.keys then rep_g.coeff κ0 * (Qother P pIdx ^ (s_u + s_g - rep_g.sArg κ0) : ℕ) else 0) +
          (∑ κ' ∈ rep_g.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_g.coeff κ' * ((Qother P pIdx ^ (s_u + s_g) *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ') κ0 : ℕ) : ℤ))) = rhsC at hmul_eq ⊢
      by_contra hne
      have hsub : (lhsC - rhsC) • v_m = 0 := by rw [sub_zsmul, hmul_eq, add_neg_cancel]
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hgt
      · have := zsmul_pos hv_m_pos (neg_pos.2 hlt)
        rw [neg_zsmul, hsub, neg_zero] at this; exact lt_irrefl _ this
      · have := zsmul_pos hv_m_pos hgt; rw [hsub] at this; exact lt_irrefl _ this
    have hdvd_prod : (p : ℤ) ∣ rep_u.coeff κ0 * (Qother P pIdx ^ (s_u + s_g - rep_u.sArg κ0) : ℕ) :=
      (dvd_add_left hAu_dvd).1 ⟨_, hcoeff_eq⟩
    have hcop : Nat.Coprime (Qother P pIdx ^ (s_u + s_g - rep_u.sArg κ0)) p :=
      (coprime_Qother hP hPnodup pIdx).symm.pow_left _
    have hnat : p ∣ (rep_u.coeff κ0).natAbs * (Qother P pIdx ^ (s_u + s_g - rep_u.sArg κ0)) := by
      have := Int.natAbs_dvd_natAbs.2 hdvd_prod
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact Int.ofNat_dvd_left.2 (hcop.symm.dvd_of_dvd_mul_right hnat)
  · -- Case 2: `κ0.k + 2 ≤ k_w` and `w ∈ (cutOf κ0.1.1)^{+k_w}`!
    -- Split on whether `F.z κ0 m` is a jump!
    have hk0_lt_E : κ0.1.2.2.1.val + 1 < E := by omega
    by_cases hJ : (ptSpec (P := P) (E := E) (D := D) col (F.z κ0 m)).isJump = true
    · -- Subcase 2a: `F.z κ0 m` is a jump (`F.z κ0 m = (F.jAnc κ0 m).1`)!
      have hH'_gt : cutOf F hP hE hD κ0.1.1 < cutOf F hP hE hD (F.jAnc κ0 m).1 := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [csub_le_iff_jumpUnit]; intro j hj
          rw [jumpUnit_mem_cutOf_iff] at hj ⊢; exact lt_trans hj hjAnc_gt
        · intro hEq
          have hj1 : jumpUnit F hP hE hD (F.jAnc κ0 (m + 1)) ∈ cutOf F hP hE hD (F.jAnc κ0 m).1 :=
            (jumpUnit_mem_cutOf_iff _ _).2 (F.jAnc_strictAnti κ0 (Nat.lt_succ_self m))
          rw [← hEq, jumpUnit_mem_cutOf_iff] at hj1
          exact not_lt_of_gt (lt_of_lt_of_le (F.z_gt κ0 (m + 1)) (F.z_le_jAnc κ0 (m + 1))) hj1
      obtain ⟨h, hh_cut, g', hw_eq⟩ := hw_plus (cutOf F hP hE hD (F.jAnc κ0 m).1) hH'_gt
      obtain ⟨rep_g', hrep_g'⟩ := exists_reduced_form hE g'.mem
      have hev_eq : ∃ N0 : ℕ, ∀ N ≥ N0,
          rep_u.seq N (F.jAnc κ0 m) = p • rep_g.seq N (F.jAnc κ0 m) + (p ^ k_w) • rep_g'.seq N (F.jAnc κ0 m) := by
        have hval_eq : rep_u.eval - (p • rep_g.eval + (p ^ k_w) • rep_g'.eval) = h.val := by
          have := congrArg OAGModel.val (heq.trans (by rw [hw_eq]))
          simp only [OAGModel.val_add, OAGModel.val_nsmul, ← hrep_g, ← hrep_g'] at this
          rw [this]; abel
        rcases (mem_cutOf_iff (F.jAnc κ0 m).1 h).1 hh_cut with rfl | ⟨hh0, hh_lt⟩
        · rw [OAGModel.val_zero, sub_eq_zero, rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, rep_g'.eval_eq_mk_seq,
              GermSeq.nsmul_mk, GermSeq.nsmul_mk, GermSeq.mk_add] at hval_eq
          obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 hval_eq
          exact ⟨N0, fun N hN => congrFun (hN0 N hN) (F.jAnc κ0 m)⟩
        · obtain ⟨fh, hfh, Nh, hNh⟩ := leadData_spec h hh0
          rw [rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, rep_g'.eval_eq_mk_seq,
              GermSeq.nsmul_mk, GermSeq.nsmul_mk, GermSeq.mk_add, GermSeq.mk_sub, hfh] at hval_eq
          obtain ⟨N1, hN1⟩ := GermSeq.eq_iff.1 hval_eq
          refine ⟨max Nh N1, fun N hN => ?_⟩
          have h1 := congrFun (hN1 N (le_trans (le_max_right _ _) hN)) (F.jAnc κ0 m)
          have h2 := (hNh N (le_trans (le_max_left _ _) hN)).2 (F.jAnc κ0 m) hh_lt
          rw [h2] at h1; exact sub_eq_zero.1 h1
      obtain ⟨N0, hN0⟩ := hev_eq
      let N := max N0 (max (rep_u.keys.sup F.depth) (max (rep_g.keys.sup F.depth) (F.depth κ0)) + 1)
      let jb := jumpBaseElem (E := E) (ptSpec col (F.jAnc κ0 m).1) pIdx hD
      have hjb_pos : (ptSpec col (F.jAnc κ0 m).1).isDisc = true ∨
          1 ≤ (ptSpec col (F.jAnc κ0 m).1).getDelta pIdx.val (E - 1) := by
        have hzeq : F.z κ0 m = (F.jAnc κ0 m).1 := F.z_eq_jAnc_of_jump κ0 m hJ
        rw [← hzeq]
        have hdel := F.z_delta_pos κ0 m hk0_lt_E
        rw [colorSpecAt_jump_delta_top hE (col (F.z κ0 m)) hJ hdel] at hdel
        exact Or.inr hdel
      have hjb_mem : jb ∈ jumpSubgroup P E D (ptSpec col (F.jAnc κ0 m).1) :=
        jumpBaseElem_mem pIdx hD hjb_pos
      have hjb_eq_step : jumpStepElem (P := P) (E := E) (D := D) hD (ptSpec col (F.jAnc κ0 m).1) pIdx κ0.1.2.2.1 = jb := by
        unfold jumpStepElem; rw [if_neg (by omega)]
      have hwFin_jb : ∀ (r0 s0 : ℕ), r0 ≤ m →
          wFin F hD (N - F.depth κ0) κ0 r0 s0 (F.jAnc κ0 m) =
            (p ^ (κ0.1.2.2.1.val + 1) * Qother P pIdx ^ (m - s0)) • jb := by
        intro r0 s0 hr0m
        have hd : N - F.depth κ0 = (N - F.depth κ0 - 1) + 1 := by omega
        rw [hd, wFin_at_jAnc (F := F) (hD := hD) _ κ0 hr0m, if_pos hJ, hjb_eq_step]
      let s_g := if κ0 ∈ rep_g.keys then rep_g.sArg κ0 else 0
      have hmul_eq : (Qother P pIdx ^ s_g) • rep_u.seq N (F.jAnc κ0 m) =
          (Qother P pIdx ^ s_g) • (p • rep_g.seq N (F.jAnc κ0 m) + (p ^ k_w) • rep_g'.seq N (F.jAnc κ0 m)) := by
        rw [hN0 N (le_max_left _ _)]
      have hU_eq : (Qother P pIdx ^ s_g) • rep_u.seq N (F.jAnc κ0 m) =
          (p ^ (κ0.1.2.2.1.val + 1)) •
            ((rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0)) : ℕ) : ℤ)) • jb) := by
        rw [hrep_u_at N (by omega), hwFin_jb _ _ hm_ru]
        rw [smul_comm (Qother P pIdx ^ s_g) (rep_u.coeff κ0), ← mul_smul, ← natCast_zsmul, ← mul_zsmul,
            ← natCast_zsmul, ← mul_zsmul]
        congr 1; push_cast [pow_add]; ring
      have hG := rep_seq_at_jAnc_formula rep_g κ0 m N s_g hm1 (by omega) hm_not_g (by omega)
        (fun _ => hm_rg) (fun h => by dsimp only [s_g]; rw [if_pos h])
      have hG_sub : ∃ v1 ∈ jumpSubgroup P E D (ptSpec col (F.jAnc κ0 m).1),
          (Qother P pIdx ^ s_g) • (p • rep_g.seq N (F.jAnc κ0 m)) =
            (p ^ (κ0.1.2.2.1.val + 1)) • (p • v1) := by
        rw [smul_comm (Qother P pIdx ^ s_g) p, hG, hwFin_jb 1 0 hm1]
        set Cg : ℤ := (open Classical in if κ0 ∈ rep_g.keys then rep_g.coeff κ0 * (Qother P pIdx ^ (s_g - rep_g.sArg κ0) : ℕ) else 0) +
          ∑ κ' ∈ rep_g.keys.filter (fun κ' => F.depth κ' < F.depth κ0),
            rep_g.coeff κ' * ((Qother P pIdx ^ s_g *
              pathCoeff F hD (F.depth κ0 - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ') κ0 : ℕ) : ℤ)
        refine ⟨(Cg * (Qother P pIdx ^ (m - 0) : ℕ)) • jb, (jumpSubgroup P E D _).zsmul_mem hjb_mem _, ?_⟩
        simp only [← natCast_zsmul, ← mul_zsmul]
        congr 1; push_cast; ring
      have hG'_mem : rep_g'.seq N (F.jAnc κ0 m) ∈ jumpSubgroup P E D (ptSpec col (F.jAnc κ0 m).1) := by
        unfold ReducedRep.seq
        apply (jumpSubgroup P E D _).add_mem (rep_g'.val0_mem _)
        exact (jumpSubgroup P E D _).sum_mem fun κ' _ =>
          (jumpSubgroup P E D _).zsmul_mem (wFin_mem_jumpSubgroup hE hD _ κ' _ _ _) _
      have hG'_sub : ∃ v2 ∈ jumpSubgroup P E D (ptSpec col (F.jAnc κ0 m).1),
          (Qother P pIdx ^ s_g) • ((p ^ k_w) • rep_g'.seq N (F.jAnc κ0 m)) =
            (p ^ (κ0.1.2.2.1.val + 1)) • (p • v2) := by
        refine ⟨(Qother P pIdx ^ s_g * p ^ (k_w - (κ0.1.2.2.1.val + 2))) • rep_g'.seq N (F.jAnc κ0 m),
          (jumpSubgroup P E D _).nsmul_mem hG'_mem _, ?_⟩
        rw [← mul_smul, ← mul_smul, ← mul_smul]; congr 1
        calc Qother P pIdx ^ s_g * p ^ k_w
            = Qother P pIdx ^ s_g * (p ^ (κ0.1.2.2.1.val + 1) * (p * p ^ (k_w - (κ0.1.2.2.1.val + 2)))) := by
              rw [← pow_succ', ← pow_add, show κ0.1.2.2.1.val + 1 + (k_w - (κ0.1.2.2.1.val + 2) + 1) = k_w by omega]
          _ = p ^ (κ0.1.2.2.1.val + 1) * p * (Qother P pIdx ^ s_g * p ^ (k_w - (κ0.1.2.2.1.val + 2))) := by ring
      obtain ⟨v1, hv1, hG_eq⟩ := hG_sub
      obtain ⟨v2, hv2, hG'_eq⟩ := hG'_sub
      rw [smul_add, hU_eq, hG_eq, hG'_eq, ← smul_add, ← smul_add] at hmul_eq
      -- Cancel `p ^ (κ0.k + 1)` in `ArchVec`!
      have hcancel : (rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0)) : ℕ) : ℤ)) • jb =
          p • (v1 + v2) := by
        funext c
        have hc := congrFun hmul_eq c
        change ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℚ) * (((rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0)) : ℕ) : ℤ)) • jb) c) =
          ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℚ) * ((p • (v1 + v2)) c) at hc
        exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)) hc
      -- Therefore `(p : ℤ) ∣ rep_u.coeff κ0 * Q^(...)` (otherwise Bézout gives `jb ∈ p • jumpSubgroup`!)
      have hdvd_p : (p : ℤ) ∣ rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0)) : ℕ) : ℤ) := by
        by_contra hndvd
        set M : ℤ := rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0)) : ℕ) : ℤ)
        have hcop_M : Nat.Coprime M.natAbs p := by
          rw [Nat.coprime_comm]
          exact hp.coprime_iff_not_dvd.2 (fun h => hndvd (Int.ofNat_dvd_left.2 h))
        -- Bézout: `Nat.gcdA M.natAbs p * M.natAbs + Nat.gcdB M.natAbs p * p = 1`
        have hbez := Nat.gcd_eq_gcd_ab M.natAbs p
        rw [hcop_M.gcd_eq_one, Nat.cast_one] at hbez
        let a : ℤ := if 0 ≤ M then Nat.gcdA M.natAbs p else -Nat.gcdA M.natAbs p
        let b : ℤ := Nat.gcdB M.natAbs p
        have hab : a * M + b * (p : ℤ) = 1 := by
          dsimp only [a, b]
          split_ifs with hM
          · have hM_eq : (M.natAbs : ℤ) = M := Int.natAbs_of_nonneg hM
            rw [← hM_eq, mul_comm _ (M.natAbs : ℤ), mul_comm _ (p : ℤ)]; exact hbez.symm
          · have hM_eq : (M.natAbs : ℤ) = -M := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hM)
            rw [neg_mul, ← mul_neg, ← hM_eq, mul_comm _ (M.natAbs : ℤ), mul_comm _ (p : ℤ)]; exact hbez.symm
        have hjb_in : jb = p • (a • (v1 + v2) + b • jb) := by
          funext c
          have hc := congrFun hcancel c
          change (M : ℚ) * jb c = (p : ℚ) * (v1 c + v2 c) at hc
          have hab_q : (a : ℚ) * (M : ℚ) + (b : ℚ) * (p : ℚ) = 1 := by exact_mod_cast hab
          change jb c = (p : ℚ) * ((a : ℚ) * (v1 c + v2 c) + (b : ℚ) * jb c)
          linear_combination -jb c * hab_q + (a : ℚ) * hc
        exact jumpBaseElem_not_mem_nsmul hP pIdx hD hjb_pos (a • (v1 + v2) + b • jb)
          ((jumpSubgroup P E D _).add_mem ((jumpSubgroup P E D _).zsmul_mem ((jumpSubgroup P E D _).add_mem hv1 hv2) a)
            ((jumpSubgroup P E D _).zsmul_mem hjb_mem b)) hjb_in
      have hcop : Nat.Coprime (Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0))) p :=
        (coprime_Qother hP hPnodup pIdx).symm.pow_left _
      have hnat : p ∣ (rep_u.coeff κ0).natAbs * (Qother P pIdx ^ (s_g + (m - rep_u.sArg κ0))) := by
        have := Int.natAbs_dvd_natAbs.2 hdvd_p
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      exact Int.ofNat_dvd_left.2 (hcop.symm.dvd_of_dvd_mul_right hnat)
    · -- Subcase 2b: `F.z κ0 m` is NOT a jump!
      have hnj : (ptSpec (P := P) (E := E) (D := D) col (F.z κ0 m)).isJump = false := by
        cases hc : (ptSpec (P := P) (E := E) (D := D) col (F.z κ0 m)).isJump
        · rfl
        · exact absurd hc hJ
      -- Pick `H' := cutOf (F.z κ0 m) > cutOf κ0.1.1`!
      -- Wait: `cutOf κ0.1.1 < cutOf (F.z κ0 m)` uses `cutOf_lt_iff` (needs `hf`!) — OR directly:
      -- `F.jAnc κ0 m` is a jump with `κ0.1.1 < F.z κ0 m < F.jAnc κ0 m`, wait: is there a jump in `[κ0.1.1, F.z κ0 m)`?
      -- YES, `F.jAnc κ0 (m + 1) < F.z κ0 m` (by `jAnc_lt_z_of_lt`) AND `κ0.1.1 < F.jAnc κ0 (m + 1)`!
      -- So `jumpUnit (F.jAnc κ0 (m + 1)) ∈ cutOf (F.z κ0 m) \ cutOf κ0.1.1`, ZERO `hf` needed!!
      have hH'_gt : cutOf F hP hE hD κ0.1.1 < cutOf F hP hE hD (F.z κ0 m) := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [csub_le_iff_jumpUnit]; intro j hj
          rw [jumpUnit_mem_cutOf_iff] at hj ⊢; exact lt_trans hj (F.z_gt κ0 m)
        · intro hEq
          have hj1 : jumpUnit F hP hE hD (F.jAnc κ0 (m + 1)) ∈ cutOf F hP hE hD (F.z κ0 m) :=
            (jumpUnit_mem_cutOf_iff _ _).2 (F.jAnc_lt_z_of_lt κ0 (Nat.lt_succ_self m))
          rw [← hEq, jumpUnit_mem_cutOf_iff] at hj1
          exact not_lt_of_gt (lt_of_lt_of_le (F.z_gt κ0 (m + 1)) (F.z_le_jAnc κ0 (m + 1))) hj1
      obtain ⟨h, hh_cut, g', hw_eq⟩ := hw_plus (cutOf F hP hE hD (F.z κ0 m)) hH'_gt
      obtain ⟨rep_g', hrep_g'⟩ := exists_reduced_form hE g'.mem
      let κ_ch := F.childKey hD κ0 m hnj
      -- Pick `m' ≥ max 1 (rep_g'.rArg κ_ch)` so `F.jAnc κ_ch m' ∉ rep_u.supp0 ∪ rep_g.supp0 ∪ rep_g'.supp0`!
      let allSupp' := rep_u.supp0 ∪ rep_g.supp0 ∪ rep_g'.supp0
      let badPts' : Finset S := (allSupp'.filter (fun j => κ_ch.1.1 < j.1)).image Subtype.val
      have hex_m' : ∃ m' ≥ max 1 (rep_g'.rArg κ_ch),
          F.jAnc κ_ch m' ∉ rep_u.supp0 ∧ F.jAnc κ_ch m' ∉ rep_g.supp0 ∧ F.jAnc κ_ch m' ∉ rep_g'.supp0 := by
        let m0' := max 1 (rep_g'.rArg κ_ch)
        by_cases hB : badPts'.Nonempty
        · have hmin_gt : κ_ch.1.1 < badPts'.min' hB := by
            obtain ⟨j, hj, heq_j⟩ := Finset.mem_image.1 (Finset.min'_mem badPts' hB)
            rw [← heq_j]; exact (Finset.mem_filter.1 hj).2
          obtain ⟨M', hM'⟩ := F.cofinal κ_ch (badPts'.min' hB) hmin_gt
          let m' := max M' m0'
          have hgt' : κ_ch.1.1 < (F.jAnc κ_ch m').1 := lt_of_lt_of_le (F.z_gt κ_ch m') (F.z_le_jAnc κ_ch m')
          refine ⟨m', le_max_right _ _, ?_, ?_, ?_⟩ <;> intro hmem
          · have hin : (F.jAnc κ_ch m').1 ∈ badPts' := Finset.mem_image.2
              ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_left rep_g'.supp0 (Finset.mem_union_left rep_g.supp0 hmem), hgt'⟩, rfl⟩
            exact lt_irrefl _ (lt_of_lt_of_le (hM' m' (le_max_left _ _)) (Finset.min'_le badPts' _ hin))
          · have hin : (F.jAnc κ_ch m').1 ∈ badPts' := Finset.mem_image.2
              ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_left rep_g'.supp0 (Finset.mem_union_right rep_u.supp0 hmem), hgt'⟩, rfl⟩
            exact lt_irrefl _ (lt_of_lt_of_le (hM' m' (le_max_left _ _)) (Finset.min'_le badPts' _ hin))
          · have hin : (F.jAnc κ_ch m').1 ∈ badPts' := Finset.mem_image.2
              ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_right (rep_u.supp0 ∪ rep_g.supp0) hmem, hgt'⟩, rfl⟩
            exact lt_irrefl _ (lt_of_lt_of_le (hM' m' (le_max_left _ _)) (Finset.min'_le badPts' _ hin))
        · have hgt' : κ_ch.1.1 < (F.jAnc κ_ch m0').1 := lt_of_lt_of_le (F.z_gt κ_ch m0') (F.z_le_jAnc κ_ch m0')
          refine ⟨m0', le_refl m0', ?_, ?_, ?_⟩ <;> intro hmem
          · exact hB ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_left rep_g'.supp0 (Finset.mem_union_left rep_g.supp0 hmem), hgt'⟩, rfl⟩⟩
          · exact hB ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_left rep_g'.supp0 (Finset.mem_union_right rep_u.supp0 hmem), hgt'⟩, rfl⟩⟩
          · exact hB ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_union_right (rep_u.supp0 ∪ rep_g.supp0) hmem, hgt'⟩, rfl⟩⟩
      obtain ⟨m', hm'_ge, hm'_not_u, hm'_not_g, hm'_not_g'⟩ := hex_m'
      have hm'1 : 1 ≤ m' := le_trans (le_max_left _ _) hm'_ge
      have hm'_rg' : rep_g'.rArg κ_ch ≤ m' := le_trans (le_max_right _ _) hm'_ge
      have hj'_gt : F.z κ0 m < (F.jAnc κ_ch m').1 := lt_of_lt_of_le (F.z_gt κ_ch m') (F.z_le_jAnc κ_ch m')
      -- `h ∈ cutOf (F.z κ0 m)` vanishes at `F.jAnc κ_ch m'`, so `rep_u.seq N j' = p • rep_g.seq N j' + p^k_w • rep_g'.seq N j'`!
      have hev_eq : ∃ N0 : ℕ, ∀ N ≥ N0,
          rep_u.seq N (F.jAnc κ_ch m') = p • rep_g.seq N (F.jAnc κ_ch m') + (p ^ k_w) • rep_g'.seq N (F.jAnc κ_ch m') := by
        have hval_eq : rep_u.eval - (p • rep_g.eval + (p ^ k_w) • rep_g'.eval) = h.val := by
          have := congrArg OAGModel.val (heq.trans (by rw [hw_eq]))
          simp only [OAGModel.val_add, OAGModel.val_nsmul, ← hrep_g, ← hrep_g'] at this
          rw [this]; abel
        rcases (mem_cutOf_iff (F.z κ0 m) h).1 hh_cut with rfl | ⟨hh0, hh_lt⟩
        · rw [OAGModel.val_zero, sub_eq_zero, rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, rep_g'.eval_eq_mk_seq,
              GermSeq.nsmul_mk, GermSeq.nsmul_mk, GermSeq.mk_add] at hval_eq
          obtain ⟨N0, hN0⟩ := GermSeq.eq_iff.1 hval_eq
          exact ⟨N0, fun N hN => congrFun (hN0 N hN) (F.jAnc κ_ch m')⟩
        · obtain ⟨fh, hfh, Nh, hNh⟩ := leadData_spec h hh0
          rw [rep_u.eval_eq_mk_seq, rep_g.eval_eq_mk_seq, rep_g'.eval_eq_mk_seq,
              GermSeq.nsmul_mk, GermSeq.nsmul_mk, GermSeq.mk_add, GermSeq.mk_sub, hfh] at hval_eq
          obtain ⟨N1, hN1⟩ := GermSeq.eq_iff.1 hval_eq
          refine ⟨max Nh N1, fun N hN => ?_⟩
          have h1 := congrFun (hN1 N (le_trans (le_max_right _ _) hN)) (F.jAnc κ_ch m')
          have h2 := (hNh N (le_trans (le_max_left _ _) hN)).2 (F.jAnc κ_ch m') (Subtype.mk_lt_mk.2 (lt_trans hh_lt hj'_gt))
          rw [h2] at h1; exact sub_eq_zero.1 h1
      obtain ⟨N0, hN0⟩ := hev_eq
      let N := max N0 (max (rep_u.keys.sup F.depth) (max (rep_g.keys.sup F.depth) (max (rep_g'.keys.sup F.depth) (F.depth κ_ch))) + 1)
      let v_m' := wFin F hD (N - F.depth κ_ch) κ_ch 1 0 (F.jAnc κ_ch m')
      have hv_m'_pos : 0 < v_m' := by
        have hd : N - F.depth κ_ch = (N - F.depth κ_ch - 1) + 1 := by omega
        dsimp only [v_m']; rw [hd]
        exact wFin_at_jAnc_pos (F := F) hP (hD := hD) (N - F.depth κ_ch - 1) κ_ch (s := 0) hm'1
      -- Show `κ_ch ∉ rep_u.keys` and `κ_ch ∉ rep_g.keys` (since `κ0.1.1 < κ_ch.1.1 < (F.jAnc κ0 m).1`)!
      have hch_not_u : κ_ch ∉ rep_u.keys := fun hmem =>
        not_lt_of_ge (F.z_le_jAnc κ0 m) (hm_keys κ_ch (Finset.mem_union_left _ hmem) (F.z_gt κ0 m))
      have hch_not_g : κ_ch ∉ rep_g.keys := fun hmem =>
        not_lt_of_ge (F.z_le_jAnc κ0 m) (hm_keys κ_ch (Finset.mem_union_right _ hmem) (F.z_gt κ0 m))
      -- Multiply `hN0 N` by `Q^{s_g'}` and apply `rep_seq_at_jAnc_formula` to `rep_u`, `rep_g`, `rep_g'` at `κ_ch`!
      let s_g' := if κ_ch ∈ rep_g'.keys then rep_g'.sArg κ_ch else 0
      have hmul_eq : (Qother P κ_ch.1.2.1 ^ s_g') • rep_u.seq N (F.jAnc κ_ch m') =
          (Qother P κ_ch.1.2.1 ^ s_g') • (p • rep_g.seq N (F.jAnc κ_ch m') + (p ^ k_w) • rep_g'.seq N (F.jAnc κ_ch m')) := by
        rw [hN0 N (le_max_left _ _)]
      have hU := rep_seq_at_jAnc_formula rep_u κ_ch m' N s_g' hm'1 (by omega) hm'_not_u (by omega)
        (fun h => absurd h hch_not_u) (fun h => absurd h hch_not_u)
      have hG := rep_seq_at_jAnc_formula rep_g κ_ch m' N s_g' hm'1 (by omega) hm'_not_g (by omega)
        (fun h => absurd h hch_not_g) (fun h => absurd h hch_not_g)
      have hG' := rep_seq_at_jAnc_formula rep_g' κ_ch m' N s_g' hm'1 (by omega) hm'_not_g' (by omega)
        (fun _ => hm'_rg') (fun h => by dsimp only [s_g']; rw [if_pos h])
      -- In `rep_u`, the ONLY key `κ' ∈ rep_u.keys` with `F.depth κ' < F.depth κ_ch` and `pathCoeff ≠ 0` is `κ0`!
      -- Why? Any `κ' ∈ rep_u.keys` has `κ0.1.1 ≤ κ'.1.1`:
      --   - if `κ0.1.1 < κ'.1.1`: `(F.jAnc κ0 m).1 < κ'.1.1`, so `κ_ch.1.1 = F.z κ0 m < κ'.1.1`, hence `pathCoeff = 0`!
      --   - if `κ'.1.1 = κ0.1.1` and `κ' ≠ κ0`: `pathCoeff = 0` by `interval_disjoint_same_base`!
      have hAu_eq : (∑ κ' ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ_ch),
          rep_u.coeff κ' * ((Qother P κ_ch.1.2.1 ^ s_g' *
            pathCoeff F hD (F.depth κ_ch - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ_ch : ℕ) : ℤ)) =
          rep_u.coeff κ0 * ((Qother P pIdx ^ s_g' * (p ^ (κ0.1.2.2.1.val + 1) * Qother P pIdx ^ (m - rep_u.sArg κ0)) : ℕ) : ℤ) := by
        have hκ0_in : κ0 ∈ rep_u.keys.filter (fun κ' => F.depth κ' < F.depth κ_ch) :=
          Finset.mem_filter.2 ⟨hκ0, by rw [F.childKey_depth hD κ0 m hnj]; omega⟩
        rw [Finset.sum_eq_single κ0]
        · have hpc_κ0 : pathCoeff F hD (F.depth κ_ch - F.depth κ0) κ0 (rep_u.rArg κ0) (rep_u.sArg κ0) κ_ch =
              p ^ (κ0.1.2.2.1.val + 1) * Qother P pIdx ^ (m - rep_u.sArg κ0) := by
            have hd1 : F.depth κ_ch - F.depth κ0 = 1 := by rw [F.childKey_depth hD κ0 m hnj]; omega
            rw [hd1]; unfold pathCoeff; dsimp only
            have hex : ∃ m1 ≥ rep_u.rArg κ0, F.z κ0 m1 ≤ κ_ch.1.1 ∧ κ_ch.1.1 < (F.jAnc κ0 m1).1 :=
              ⟨m, hm_ru, le_refl _, F.z_lt_jAnc_of_not_jump κ0 m hnj⟩
            have hch : hex.choose = m := by
              by_contra hne
              exact F.interval_disjoint_same κ0 hne ⟨hex.choose_spec.2.1, le_of_lt hex.choose_spec.2.2⟩
                ⟨le_refl _, F.z_le_jAnc κ0 m⟩
            simp only [hex, ↓reduceDIte, hch, hnj, Bool.false_eq_true, ↓reduceDIte]
            simp [pathCoeff, κ_ch, p, pIdx]
          rw [hpc_κ0]; rfl
        · intro κ' hκ' hne
          obtain ⟨hκ'_mem, hdep_lt⟩ := Finset.mem_filter.1 hκ'
          have hpc0 : pathCoeff F hD (F.depth κ_ch - F.depth κ') κ' (rep_u.rArg κ') (rep_u.sArg κ') κ_ch = 0 := by
            by_contra hne_pc
            obtain ⟨m1, _, hlo1, hlt1⟩ := pathCoeff_ne_zero_jAnc_lt (F.depth κ_ch - F.depth κ') κ' κ_ch
              (rep_u.rArg κ') (rep_u.sArg κ') (by omega) hne_pc
            rcases eq_or_lt_of_le (hno_lt_base κ' hκ'_mem) with heq_x | hlt_x
            · exact F.interval_disjoint_same_base hne heq_x.symm m1 m
                ⟨hlo1, le_of_lt (lt_trans (F.z_gt κ_ch 0) (lt_of_le_of_lt (F.z_le_jAnc κ_ch 0) (hlt1 0)))⟩
                ⟨le_refl _, F.z_le_jAnc κ0 m⟩
            · exact not_lt_of_ge (le_trans (le_of_lt (F.z_gt κ' m1)) (le_trans hlo1 (F.z_le_jAnc κ0 m)))
                (hm_keys κ' (Finset.mem_union_left _ hκ'_mem) hlt_x)
          simp [hpc0]
        · intro h; exact absurd hκ0_in h
      -- In `rep_g`, EVERY proper ancestor `κ'` of `κ_ch` has `p ^ (κ0.k + 1) ∣ pathCoeff` (by `pow_dvd_pathCoeff_child`),
      -- so `p • rep_g` is divisible by `p ^ (κ0.k + 2)`!
      have hAg_dvd : ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) ∣
          ∑ κ' ∈ rep_g.keys.filter (fun κ' => F.depth κ' < F.depth κ_ch),
            rep_g.coeff κ' * ((Qother P κ_ch.1.2.1 ^ s_g' *
              pathCoeff F hD (F.depth κ_ch - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ') κ_ch : ℕ) : ℤ) := by
        apply Finset.dvd_sum; intro κ' hκ'
        obtain ⟨_, hdep_lt⟩ := Finset.mem_filter.1 hκ'
        apply dvd_mul_of_dvd_right; apply Int.ofNat_dvd.2; apply dvd_mul_of_dvd_right
        exact pow_dvd_pathCoeff_child κ0 m hnj (F.depth κ_ch - F.depth κ') κ' (rep_g.rArg κ') (rep_g.sArg κ')
          (by omega) (by have hdep_ch := F.childKey_depth hD κ0 m hnj; dsimp only [κ_ch] at hdep_lt ⊢; omega)
      -- Combine `hU`, `hG`, `hG'` to conclude `p ^ (κ0.k + 2) ∣ rep_u.coeff κ0 * p^(κ0.k + 1) * Q^(...)`!
      rw [smul_add, smul_comm (Qother P κ_ch.1.2.1 ^ s_g') p, smul_comm (Qother P κ_ch.1.2.1 ^ s_g') (p ^ k_w),
          hU, hG, hG'] at hmul_eq
      simp only [hch_not_u, hch_not_g, ↓reduceIte, zero_add] at hmul_eq
      rw [hAu_eq, ← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul] at hmul_eq
      obtain ⟨Ag_q, hAg_q⟩ := hAg_dvd
      have hkw_dvd : ((p ^ (κ0.1.2.2.1.val + 2) : ℕ) : ℤ) ∣ ((p ^ k_w : ℕ) : ℤ) :=
        Int.ofNat_dvd.2 (pow_dvd_pow p hk_w_ge)
      obtain ⟨kw_q, hkw_q⟩ := hkw_dvd
      have hcoeff_eq : rep_u.coeff κ0 * ((Qother P pIdx ^ s_g' * (p ^ (κ0.1.2.2.1.val + 1) * Qother P pIdx ^ (m - rep_u.sArg κ0)) : ℕ) : ℤ) =
          (p : ℤ) * ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) * Ag_q +
          ((p ^ (κ0.1.2.2.1.val + 2) : ℕ) : ℤ) * kw_q *
            ((open Classical in if κ_ch ∈ rep_g'.keys then rep_g'.coeff κ_ch * (Qother P κ_ch.1.2.1 ^ (s_g' - rep_g'.sArg κ_ch) : ℕ) else 0) +
              (∑ κ' ∈ rep_g'.keys.filter (fun κ' => F.depth κ' < F.depth κ_ch),
                rep_g'.coeff κ' * ((Qother P κ_ch.1.2.1 ^ s_g' *
                  pathCoeff F hD (F.depth κ_ch - F.depth κ') κ' (rep_g'.rArg κ') (rep_g'.sArg κ') κ_ch : ℕ) : ℤ))) := by
        rw [hAg_q, hkw_q] at hmul_eq
        generalize hL : rep_u.coeff κ0 * ((Qother P pIdx ^ s_g' * (p ^ (κ0.1.2.2.1.val + 1) * Qother P pIdx ^ (m - rep_u.sArg κ0)) : ℕ) : ℤ) = lhsC at hmul_eq ⊢
        generalize hR : (p : ℤ) * (((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) * Ag_q) +
            (((p ^ (κ0.1.2.2.1.val + 2) : ℕ) : ℤ) * kw_q) *
              ((open Classical in if κ_ch ∈ rep_g'.keys then rep_g'.coeff κ_ch * (Qother P κ_ch.1.2.1 ^ (s_g' - rep_g'.sArg κ_ch) : ℕ) else 0) +
                (∑ κ' ∈ rep_g'.keys.filter (fun κ' => F.depth κ' < F.depth κ_ch),
                  rep_g'.coeff κ' * ((Qother P κ_ch.1.2.1 ^ s_g' *
                    pathCoeff F hD (F.depth κ_ch - F.depth κ') κ' (rep_g'.rArg κ') (rep_g'.sArg κ') κ_ch : ℕ) : ℤ))) = rhsC at hmul_eq
        have hEq_lr : lhsC = rhsC := by
          by_contra hne
          have hsub : (lhsC - rhsC) • v_m' = 0 := by rw [sub_zsmul, hmul_eq, add_neg_cancel]
          rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hgt
          · have := zsmul_pos hv_m'_pos (neg_pos.2 hlt)
            rw [neg_zsmul, hsub, neg_zero] at this; exact lt_irrefl _ this
          · have := zsmul_pos hv_m'_pos hgt; rw [hsub] at this; exact lt_irrefl _ this
        rw [hEq_lr, ← hR]; ring
      have hdvd_pow : ((p ^ (κ0.1.2.2.1.val + 2) : ℕ) : ℤ) ∣
          rep_u.coeff κ0 * ((Qother P pIdx ^ s_g' * (p ^ (κ0.1.2.2.1.val + 1) * Qother P pIdx ^ (m - rep_u.sArg κ0)) : ℕ) : ℤ) := by
        rw [hcoeff_eq]
        refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        have hpow_eq : (p : ℤ) * ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) = ((p ^ (κ0.1.2.2.1.val + 2) : ℕ) : ℤ) := by
          push_cast; rw [← pow_succ']
        rw [hpow_eq]; exact dvd_mul_right _ _
      have hdvd_p : (p : ℤ) ∣ rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g' + (m - rep_u.sArg κ0)) : ℕ) : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd_pow
        have hq' : ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) * (rep_u.coeff κ0 * ((Qother P pIdx ^ (s_g' + (m - rep_u.sArg κ0)) : ℕ) : ℤ)) =
            ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) * ((p : ℤ) * q) := by
          push_cast [pow_add] at hq ⊢; linear_combination hq
        have hp_pow_ne : ((p ^ (κ0.1.2.2.1.val + 1) : ℕ) : ℤ) ≠ 0 :=
          Int.ofNat_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
        exact ⟨q, mul_left_cancel₀ hp_pow_ne hq'⟩
      have hcop : Nat.Coprime (Qother P pIdx ^ (s_g' + (m - rep_u.sArg κ0))) p :=
        (coprime_Qother hP hPnodup pIdx).symm.pow_left _
      have hnat : p ∣ (rep_u.coeff κ0).natAbs * (Qother P pIdx ^ (s_g' + (m - rep_u.sArg κ0))) := by
        have := Int.natAbs_dvd_natAbs.2 hdvd_p
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      exact Int.ofNat_dvd_left.2 (hcop.symm.dvd_of_dvd_mul_right hnat)

/-- Exact `HasQuotDimAtLeast` at a limit point `x : S` (`isJump = false`)! -/
theorem hasQuotDimAtLeast_cutOf_limit_iff (hPnodup : P.Nodup)
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col)
    (x : S) (hnj : (ptSpec (P := P) (E := E) (D := D) col x).isJump = false)
    (pIdx : Fin P.length) (k : Fin E) (r : ℕ) :
    HasQuotDimAtLeast (P[pIdx.val]'pIdx.isLt) (cutOf F hP hE hD x)
      (k.val + 1) (if k.val + 1 < E then k.val + 2 else 0) r ↔
      r ≤ (ptSpec (P := P) (E := E) (D := D) col x).getDelta pIdx.val k.val := by
  classical
  set p := P[pIdx.val]'pIdx.isLt
  have hp : p.Prime := hP p (List.getElem_mem pIdx.isLt)
  set δ := (ptSpec (P := P) (E := E) (D := D) col x).getDelta pIdx.val k.val
  have hδ_le : δ ≤ D := colorSpecAt_delta_le hD (col x) pIdx.val k.val
  set k2 := if k.val + 1 < E then k.val + 2 else 0
  -- Helper: canonical generator `genW κ_i 1 0` for `i : Fin δ`!
  let κOf (i : Fin δ) : GenKey (P := P) (E := E) (D := D) col :=
    ⟨(x, pIdx, k, ⟨i.val, lt_of_lt_of_le i.isLt hδ_le⟩), hnj, i.isLt⟩
  let uOf (i : Fin δ) : OAGModel F hP hE hD :=
    ⟨genW F hD (κOf i) 1 0, genW_mem_realizeGroup (κOf i) (le_refl 1)⟩
  constructor
  · -- Upper bound (`→`): decompose each `u t` mod `(cutOf x)^{+k2} + p • G` into `span_{𝔽_p} {uOf i | i : Fin δ}`!
    intro hq
    by_contra hgt; push Not at hgt
    obtain ⟨u, hu_plus, hu_ind⟩ := hq
    -- Helper: membership in `(cutOf x)^{+k2}` (which is `cutOf x` if `k2 = 0`, or `∀ H' > cutOf x, ... + p^k2 • g` if `k2 ≠ 0`):
    let InMod (w : OAGModel F hP hE hD) : Prop :=
      if k2 = 0 then w ∈ cutOf F hP hE hD x
      else ∀ H' : CSub (OAGModel F hP hE hD), cutOf F hP hE hD x < H' →
        ∃ h ∈ H', ∃ g : OAGModel F hP hE hD, w = h + (p ^ k2) • g
    have hInMod_zero : InMod 0 := by
      dsimp only [InMod]; split_ifs
      · exact (cutOf F hP hE hD x).zero_mem
      · intro H' _; exact ⟨0, H'.zero_mem, 0, by simp⟩
    have hInMod_add : ∀ a b, InMod a → InMod b → InMod (a + b) := by
      intro a b ha hb; dsimp only [InMod] at ha hb ⊢; split_ifs at ha hb ⊢
      · exact (cutOf F hP hE hD x).add_mem ha hb
      · intro H' hH'
        obtain ⟨h1, hh1, g1, hEq1⟩ := ha H' hH'
        obtain ⟨h2, hh2, g2, hEq2⟩ := hb H' hH'
        exact ⟨h1 + h2, H'.add_mem hh1 hh2, g1 + g2, by rw [hEq1, hEq2, smul_add]; abel⟩
    have hInMod_nsmul : ∀ (n : ℕ) a, InMod a → InMod (n • a) := by
      intro n a ha; induction n with
      | zero => simpa using hInMod_zero
      | succ n ih => rw [succ_nsmul]; exact hInMod_add _ _ ih ha
    have hInMod_zsmul : ∀ (c : ℤ) a, InMod a → InMod (c • a) := by
      intro c a ha; cases c with
      | ofNat n => simpa using hInMod_nsmul n a ha
      | negSucc n =>
        rw [negSucc_zsmul]
        have hn := hInMod_nsmul (n + 1) a ha
        dsimp only [InMod] at hn ⊢; split_ifs at hn ⊢
        · exact (cutOf F hP hE hD x).neg_mem hn
        · intro H' hH'
          obtain ⟨h, hh, g, hEq⟩ := hn H' hH'
          exact ⟨-h, H'.neg_mem hh, -g, by rw [hEq, smul_neg, neg_add]⟩
    have hcut_inMod : ∀ h ∈ cutOf F hP hE hD x, InMod h := by
      intro h hh; dsimp only [InMod]; split_ifs
      · exact hh
      · intro H' hH'; exact ⟨h, le_of_lt hH' _ hh, 0, by simp⟩
    -- Decompose ANY `v : OAGModel` with `v ∈ (cutOf x)^{+(k+1)}` into `(∑ i, (M i) • uOf i) + w + p • g`!
    have hdecomp : ∀ t : Fin r, ∃ (Mt : Fin δ → ZMod p) (wt gt : OAGModel F hP hE hD),
        InMod wt ∧
        u t = (∑ i : Fin δ, (Mt i).val • uOf i) + wt + p • gt := by
      intro t
      obtain ⟨rep, hrep⟩ := exists_reduced_form hE (u t).mem
      -- Partition `rep.supp0` into `j.1 < x` and `x < j.1` (note `j.1 ≠ x` since `hnj`)!
      let supp_lo := rep.supp0.filter (fun j => j.1 < x)
      let supp_hi := rep.supp0.filter (fun j => x < j.1)
      -- Partition `rep.keys` into:
      --   `keys_lo`: `κ.1.1 < x` (in `cutOf x + p • G`!)
      --   `keys_other_p`: `x ≤ κ.1.1 ∧ κ.pIdx ≠ pIdx` (in `p • G`!)
      --   `keys_hi_k`: `κ.1.1 = x ∧ κ.pIdx = pIdx ∧ k.val < κ.k.val` (in `(cutOf x)^{+k2}`!)
      --   `keys_eq_k`: `κ.1.1 = x ∧ κ.pIdx = pIdx ∧ κ.k = k` (gives `Mt`!)
      --   `keys_rem`: `(κ.1.1 = x ∧ κ.pIdx = pIdx ∧ κ.k < k) ∨ (x < κ.1.1 ∧ κ.pIdx = pIdx)` (shown to be in `p • G`!)
      let keys_lo := rep.keys.filter (fun κ => κ.1.1 < x)
      let keys_other := rep.keys.filter (fun κ => x ≤ κ.1.1 ∧ κ.1.2.1 ≠ pIdx)
      let keys_hi_k := rep.keys.filter (fun κ => κ.1.1 = x ∧ κ.1.2.1 = pIdx ∧ k.val < κ.1.2.2.1.val)
      let keys_eq_k := rep.keys.filter (fun κ => κ.1.1 = x ∧ κ.1.2.1 = pIdx ∧ κ.1.2.2.1 = k)
      let keys_rem := rep.keys.filter (fun κ => (κ.1.1 = x ∧ κ.1.2.1 = pIdx ∧ κ.1.2.2.1.val < k.val) ∨ (x < κ.1.1 ∧ κ.1.2.1 = pIdx))
      -- (1) `supp_lo` is in `cutOf x` (hence `InMod`):
      have hsupp_lo_cut : ∃ h1 ∈ cutOf F hP hE hD x, h1.val = ∑ j ∈ supp_lo, singleGerm j (rep.val0 j) := by
        refine ⟨∑ j ∈ supp_lo, singleElem F hP hE hD j (rep.val0 j) (rep.val0_mem j),
          (cutOf F hP hE hD x).sum_mem supp_lo fun j hj => ?_, ?_⟩
        · rw [mem_cutOf_iff]
          by_cases h0 : singleElem F hP hE hD j (rep.val0 j) (rep.val0_mem j) = 0
          · exact Or.inl h0
          · right; refine ⟨h0, ?_⟩
            have hv0 : rep.val0 j ≠ 0 := fun hv => h0 (OAGModel.ext (by simp [singleElem, hv, singleGerm_zero]))
            rw [(lead_singleElem hv0).1]; exact (Finset.mem_filter.1 hj).2
        · clear hrep; induction supp_lo using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]; rfl
      -- (2) `keys_lo` is in `cutOf x + p • G`:
      have hkeys_lo_mem : ∃ h2 ∈ cutOf F hP hE hD x, ∃ g2 : OAGModel F hP hE hD,
          (∑ κ ∈ keys_lo, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) = h2.val + p • g2.val := by
        have hs : ∀ κ ∈ keys_lo, ∃ hκ ∈ cutOf F hP hE hD x, ∃ gκ : OAGModel F hP hE hD,
            rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ) = hκ.val + p • gκ.val := by
          intro κ hκ
          obtain ⟨hκ_mem, hlt⟩ := Finset.mem_filter.1 hκ
          obtain ⟨h0, hh0, g0, heq0⟩ := genW_mem_csub_add_nsmul_of_cutOf_lt (cutOf F hP hE hD x) κ
            (rep.rs_valid κ hκ_mem) ((cutOf_lt_iff hf).2 hlt) pIdx
          refine ⟨rep.coeff κ • h0, (cutOf F hP hE hD x).zsmul_mem hh0 _, rep.coeff κ • g0, ?_⟩
          have := congrArg OAGModel.val heq0
          simp only [OAGModel.val_add, OAGModel.val_nsmul] at this
          rw [this, smul_add, OAGModel.val_zsmul, OAGModel.val_zsmul, smul_comm]
        choose hκ hhκ gκ hgκ using hs
        refine ⟨∑ κ ∈ keys_lo.attach, hκ κ.1 κ.2, (cutOf F hP hE hD x).sum_mem keys_lo.attach fun κ _ => hhκ κ.1 κ.2,
          ∑ κ ∈ keys_lo.attach, gκ κ.1 κ.2, ?_⟩
        have hv_s : ∀ (f : {κ // κ ∈ keys_lo} → OAGModel F hP hE hD),
            (∑ κ ∈ keys_lo.attach, f κ).val = ∑ κ ∈ keys_lo.attach, (f κ).val := fun f => by
          clear hgκ hhκ; induction keys_lo.attach using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]
        rw [hv_s, hv_s, Finset.smul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_attach keys_lo (fun κ => rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ))]
        exact Finset.sum_congr rfl fun κ _ => hgκ κ.1 κ.2
      -- (3) `keys_other` is in `p • G`:
      have hkeys_other_mem : ∃ g3 : OAGModel F hP hE hD,
          (∑ κ ∈ keys_other, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) = p • g3.val := by
        have hs : ∀ κ ∈ keys_other, ∃ gκ : OAGModel F hP hE hD,
            rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ) = p • gκ.val := by
          intro κ hκ
          obtain ⟨hκ_mem, _, hne_p⟩ := Finset.mem_filter.1 hκ
          obtain ⟨w, hw_mem, hw_eq⟩ := genW_mem_nsmul_other hE κ (rep.rs_valid κ hκ_mem) (Ne.symm hne_p)
          exact ⟨⟨rep.coeff κ • w, (RealizeGroup F hD).zsmul_mem hw_mem _⟩, by rw [hw_eq, smul_comm]⟩
        choose gκ hgκ using hs
        refine ⟨∑ κ ∈ keys_other.attach, gκ κ.1 κ.2, ?_⟩
        have hv_s : (∑ κ ∈ keys_other.attach, gκ κ.1 κ.2).val = ∑ κ ∈ keys_other.attach, (gκ κ.1 κ.2).val := by
          clear hgκ; induction keys_other.attach using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]
        rw [hv_s, Finset.smul_sum, ← Finset.sum_attach keys_other (fun κ => rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ))]
        exact Finset.sum_congr rfl fun κ _ => hgκ κ.1 κ.2
      -- (4) `keys_hi_k` is in `InMod`:
      have hkeys_hi_k_mem : ∃ w4 : OAGModel F hP hE hD, InMod w4 ∧
          w4.val = ∑ κ ∈ keys_hi_k, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ) := by
        refine ⟨∑ κ ∈ keys_hi_k.attach, rep.coeff κ.1 • ⟨genW F hD κ.1 (rep.rArg κ.1) (rep.sArg κ.1),
            genW_mem_realizeGroup κ.1 (rep.rs_valid κ.1 (Finset.mem_filter.1 κ.2).1)⟩, ?_, ?_⟩
        · have hsum_inMod : ∀ (U : Finset {κ // κ ∈ keys_hi_k}),
              InMod (∑ κ ∈ U, rep.coeff κ.1 • ⟨genW F hD κ.1 (rep.rArg κ.1) (rep.sArg κ.1),
                genW_mem_realizeGroup κ.1 (rep.rs_valid κ.1 (Finset.mem_filter.1 κ.2).1)⟩) := by
            intro U; induction U using Finset.induction_on with
            | empty => simpa using hInMod_zero
            | insert a s ha ih =>
              rw [Finset.sum_insert ha]; apply hInMod_add _ _ _ ih
              apply hInMod_zsmul
              obtain ⟨hκ_mem, hx_eq, hp_eq, hk_lt⟩ := Finset.mem_filter.1 a.2
              have hk_lt_E : k.val + 1 < E := by have := a.1.1.2.2.1.isLt; omega
              have hk2_eq : k2 = k.val + 2 := if_pos hk_lt_E
              dsimp only [InMod]; rw [hk2_eq, if_neg (by omega)]
              intro H' hH'
              obtain ⟨h, hh, g, hg⟩ := genW_mem_plus_cutOf a.1 (rep.rs_valid a.1 hκ_mem) H' (hx_eq ▸ hH')
              have hp_eq' : P[a.1.1.2.1.val]'a.1.1.2.1.isLt = p := by
                dsimp only [p]; congr 1; exact congrArg Fin.val hp_eq
              rw [hp_eq'] at hg
              refine ⟨h, hh, (p ^ (a.1.1.2.2.1.val + 1 - (k.val + 2))) • g, ?_⟩
              rw [hg, ← mul_smul, ← pow_add, show k.val + 2 + (a.1.1.2.2.1.val + 1 - (k.val + 2)) = a.1.1.2.2.1.val + 1 by omega]
          exact hsum_inMod keys_hi_k.attach
        · have hv_s : ∀ (U : Finset {κ // κ ∈ keys_hi_k}),
              (∑ κ ∈ U, rep.coeff κ.1 • (⟨genW F hD κ.1 (rep.rArg κ.1) (rep.sArg κ.1),
                genW_mem_realizeGroup κ.1 (rep.rs_valid κ.1 (Finset.mem_filter.1 κ.2).1)⟩ : OAGModel F hP hE hD)).val =
              ∑ κ ∈ U, rep.coeff κ.1 • genW F hD κ.1 (rep.rArg κ.1) (rep.sArg κ.1) := by
            intro U; induction U using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, OAGModel.val_zsmul, ih]
          rw [hv_s keys_hi_k.attach, Finset.sum_attach keys_hi_k (fun κ => rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ))]
      -- (5) `keys_eq_k`: express each `rep.coeff κ • genW κ r s` mod `p • G` as `(Mt i).val • uOf i`!
      haveI : Fact p.Prime := ⟨hp⟩
      let Mt : Fin δ → ZMod p := fun i =>
        if κOf i ∈ rep.keys then
          (rep.coeff (κOf i) : ZMod p) * ((Qother P pIdx ^ rep.sArg (κOf i) : ℕ) : ZMod p)⁻¹
        else 0
      have hkeys_eq_k_mem : ∃ g5 : OAGModel F hP hE hD,
          (∑ κ ∈ keys_eq_k, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) =
          (∑ i : Fin δ, (Mt i).val • uOf i).val + p • g5.val := by
        have hsingle : ∀ i : Fin δ, ∃ gi : OAGModel F hP hE hD,
            (if κOf i ∈ rep.keys then rep.coeff (κOf i) • genW F hD (κOf i) (rep.rArg (κOf i)) (rep.sArg (κOf i)) else 0) =
            ((Mt i).val • uOf i).val + p • gi.val := by
          intro i
          by_cases hmem : κOf i ∈ rep.keys
          · rw [if_pos hmem]
            set κi := κOf i
            set r0 := rep.rArg κi
            set s0 := rep.sArg κi
            have hrs0 : s0 + 1 ≤ r0 := rep.rs_valid κi hmem
            -- `Q^s0 • genW κi r0 s0 = genW κi r0 0`, and `genW κi 1 0 = genW κi r0 0 + p^(k+1) • g_peel`!
            have hQpow : ∀ d : ℕ, d ≤ s0 →
                (Qother P pIdx ^ d) • genW F hD κi r0 s0 = genW F hD κi r0 (s0 - d) := by
              intro d; induction d with
              | zero => intro _; simp
              | succ d ih =>
                intro hd
                rw [pow_succ', mul_smul, ih (by omega)]
                have h1 : s0 - d = (s0 - (d + 1)) + 1 := by omega
                rw [h1]; exact genW_mul_Q F hD κi (by omega)
            have hQr0 : (Qother P pIdx ^ s0) • genW F hD κi r0 s0 = genW F hD κi r0 0 := by
              simpa using hQpow s0 (le_refl s0)
            obtain ⟨gp, hgp⟩ := genW_peel_pow (F := F) (hP := hP) (hE := hE) (hD := hD) κi (le_refl 1) (r0 - 1)
            have hgp' : (uOf i).val = genW F hD κi r0 0 + p • ((p ^ k.val) • gp).val := by
              have h1 := congrArg OAGModel.val hgp
              simp only [OAGModel.val_add, OAGModel.val_nsmul] at h1
              rw [show 1 + (r0 - 1) = r0 by omega] at h1
              change genW F hD κi 1 0 = _
              rw [h1]; congr 1; rw [OAGModel.val_nsmul, ← mul_smul, pow_succ']
            -- Find integer `invQ` with `invQ * Q^s0 ≡ 1 [ZMOD p]`, i.e., `1 = invQ * Q^s0 + b * p`!
            have hcopQ : Nat.Coprime (Qother P pIdx ^ s0) p := (coprime_Qother hP hPnodup pIdx).symm.pow_left s0
            have hbez := Nat.gcd_eq_gcd_ab (Qother P pIdx ^ s0) p
            rw [hcopQ.gcd_eq_one, Nat.cast_one] at hbez
            let aQ : ℤ := Nat.gcdA (Qother P pIdx ^ s0) p
            let bQ : ℤ := Nat.gcdB (Qother P pIdx ^ s0) p
            have habQ : ((Qother P pIdx ^ s0 : ℕ) : ℤ) * aQ + (p : ℤ) * bQ = 1 := by linarith
            -- Show `(Mt i).val : ℤ ≡ rep.coeff κi * aQ [ZMOD p]`!
            have hMt_eq : ((Mt i).val : ZMod p) = ((rep.coeff κi * aQ) : ZMod p) := by
              rw [ZMod.natCast_zmod_val]; dsimp only [Mt]; rw [if_pos hmem]
              have hQ_inv : ((Qother P pIdx ^ s0 : ℕ) : ZMod p) * (aQ : ZMod p) = 1 := by
                have := congrArg (Int.cast (R := ZMod p)) habQ
                simpa using this
              have hQ_ne : ((Qother P pIdx ^ s0 : ℕ) : ZMod p) ≠ 0 := fun h => by
                rw [h, zero_mul] at hQ_inv; exact zero_ne_one hQ_inv
              have haQ_eq : (aQ : ZMod p) = ((Qother P pIdx ^ s0 : ℕ) : ZMod p)⁻¹ :=
                (mul_left_cancel₀ hQ_ne (by rw [hQ_inv, mul_inv_cancel₀ hQ_ne])).symm
              rw [haQ_eq]
            have hdvd_diff : (p : ℤ) ∣ (rep.coeff κi * aQ - ((Mt i).val : ℤ)) :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; rw [hMt_eq, sub_self])
            obtain ⟨q_diff, hq_diff⟩ := hdvd_diff
            -- Compute `rep.coeff κi • genW κi r0 s0 - (Mt i).val • (uOf i).val ∈ p • G`!
            let g_elem : OAGModel F hP hE hD :=
              (rep.coeff κi * bQ) • ⟨genW F hD κi r0 s0, genW_mem_realizeGroup κi hrs0⟩ +
              q_diff • uOf i - (rep.coeff κi * aQ) • ((p ^ k.val) • gp)
            refine ⟨g_elem, ?_⟩
            have hstep1 : genW F hD κi r0 s0 = aQ • genW F hD κi r0 0 + (p : ℤ) • (bQ • genW F hD κi r0 s0) := by
              calc genW F hD κi r0 s0 = (1 : ℤ) • genW F hD κi r0 s0 := (one_zsmul _).symm
                _ = (((Qother P pIdx ^ s0 : ℕ) : ℤ) * aQ + (p : ℤ) * bQ) • genW F hD κi r0 s0 := by rw [habQ]
                _ = aQ • (((Qother P pIdx ^ s0 : ℕ) : ℤ) • genW F hD κi r0 s0) + (p : ℤ) • (bQ • genW F hD κi r0 s0) := by
                    rw [add_zsmul, mul_comm _ aQ, mul_zsmul, mul_zsmul]
                _ = aQ • genW F hD κi r0 0 + (p : ℤ) • (bQ • genW F hD κi r0 s0) := by rw [natCast_zsmul, hQr0]
            have hstep2 : genW F hD κi r0 0 = (uOf i).val - p • ((p ^ k.val) • gp).val := by rw [hgp']; abel
            have hstep3 : rep.coeff κi * aQ = ((Mt i).val : ℤ) + (p : ℤ) * q_diff := by linarith
            calc rep.coeff κi • genW F hD κi r0 s0
                = (rep.coeff κi * aQ) • ((uOf i).val - p • ((p ^ k.val) • gp).val) +
                  (p : ℤ) • ((rep.coeff κi * bQ) • genW F hD κi r0 s0) := by
                    conv_lhs => rw [hstep1, hstep2]
                    rw [smul_add, ← mul_zsmul]
                    congr 1
                    rw [← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
                    congr 1; ring
              _ = ((Mt i).val : ℤ) • (uOf i).val +
                  p • ((rep.coeff κi * bQ) • genW F hD κi r0 s0 + q_diff • (uOf i).val - (rep.coeff κi * aQ) • ((p ^ k.val) • gp).val) := by
                    rw [smul_sub, hstep3, add_zsmul, mul_smul, natCast_zsmul, natCast_zsmul,
                        smul_comm _ p, smul_sub, smul_add]; abel
              _ = ((Mt i).val • uOf i).val + p • g_elem.val := by
                    simp only [g_elem, OAGModel.val_add, OAGModel.val_sub, OAGModel.val_zsmul, OAGModel.val_nsmul, natCast_zsmul]
          · rw [if_neg hmem]; dsimp only [Mt]; rw [if_neg hmem]; exact ⟨0, by simp⟩
        choose gi hgi using hsingle
        refine ⟨∑ i : Fin δ, gi i, ?_⟩
        have hv_sum : ∀ (f : Fin δ → OAGModel F hP hE hD),
            (∑ i : Fin δ, f i).val = ∑ i : Fin δ, (f i).val := fun f => by
          have : ∀ (U : Finset (Fin δ)), (∑ i ∈ U, f i).val = ∑ i ∈ U, (f i).val := by
            intro U; induction U using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]
          exact this Finset.univ
        rw [hv_sum, hv_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        have hsum_eq : (∑ κ ∈ keys_eq_k, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) =
            ∑ i : Fin δ, if κOf i ∈ rep.keys then rep.coeff (κOf i) • genW F hD (κOf i) (rep.rArg (κOf i)) (rep.sArg (κOf i)) else 0 := by
          have himg : keys_eq_k = (Finset.univ.filter (fun i : Fin δ => κOf i ∈ rep.keys)).image κOf := by
            ext κ; simp only [keys_eq_k, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hκ_mem, hx_eq, hp_eq, hk_eq⟩
              have hi_lt : κ.1.2.2.2.val < δ := by
                have h2 := κ.2.2; rw [hx_eq, hp_eq, hk_eq] at h2; exact h2
              have hκ_eq : κOf ⟨κ.1.2.2.2.val, hi_lt⟩ = κ :=
                Subtype.ext (Prod.ext hx_eq.symm (Prod.ext hp_eq.symm (Prod.ext hk_eq.symm (Fin.ext rfl))))
              refine ⟨⟨κ.1.2.2.2.val, hi_lt⟩, hκ_eq.symm ▸ hκ_mem, hκ_eq⟩
            · rintro ⟨i, hi_mem, rfl⟩; exact ⟨hi_mem, rfl, rfl, rfl⟩
          rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [κOf] using congrArg (fun κ => κ.1.2.2.2.val) h))]
          rw [Finset.sum_filter]
        rw [hsum_eq]
        exact Finset.sum_congr rfl fun i _ => hgi i
      obtain ⟨h1, hh1, hh1_val⟩ := hsupp_lo_cut
      obtain ⟨h2, hh2, g2, hh2_val⟩ := hkeys_lo_mem
      obtain ⟨g3, hg3_val⟩ := hkeys_other_mem
      obtain ⟨w4, hw4_inMod, hw4_val⟩ := hkeys_hi_k_mem
      obtain ⟨g5, hg5_val⟩ := hkeys_eq_k_mem
      -- (6) Build `rep_rem` for `supp_hi` + `keys_rem`!
      let rep_rem : ReducedRep F hD := {
        supp0 := supp_hi
        val0 := fun j => if j ∈ supp_hi then rep.val0 j else 0
        val0_mem := fun j => by
          split_ifs
          · exact rep.val0_mem j
          · exact (jumpSubgroup P E D _).zero_mem
        val0_zero := fun j hj => if_neg hj
        keys := keys_rem
        coeff := rep.coeff
        rArg := rep.rArg
        sArg := rep.sArg
        rs_valid := fun κ hκ => rep.rs_valid κ (Finset.mem_filter.1 hκ).1
        coeff_ne := fun κ hκ => rep.coeff_ne κ (Finset.mem_filter.1 hκ).1 }
      have hu_split : u t = (∑ i : Fin δ, (Mt i).val • uOf i) + (h1 + h2 + w4) + p • (g2 + g3 + g5) +
          ⟨rep_rem.eval, rep_rem.eval_mem⟩ := by
        apply OAGModel.ext
        simp only [OAGModel.val_add, OAGModel.val_nsmul, ← hrep]
        unfold ReducedRep.eval; dsimp only [rep_rem]
        have hsupp_part : (∑ j ∈ rep.supp0, singleGerm j (rep.val0 j)) =
            (∑ j ∈ supp_lo, singleGerm j (rep.val0 j)) +
            (∑ j ∈ supp_hi, singleGerm j (if j ∈ supp_hi then rep.val0 j else 0)) := by
          have hpart : rep.supp0 = supp_lo ∪ supp_hi := by
            ext j; simp only [supp_lo, supp_hi, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hj
              rcases lt_trichotomy j.1 x with hlt | heq | hgt
              · exact Or.inl ⟨hj, hlt⟩
              · exfalso; have := j.2; rw [heq, hnj] at this; simp at this
              · exact Or.inr ⟨hj, hgt⟩
            · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
          rw [hpart, Finset.sum_union (Finset.disjoint_left.2 fun j h1 h2 =>
              lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)]
          congr 1; apply Finset.sum_congr rfl; intro j hj; rw [if_pos hj]
        have hkeys_part : (∑ κ ∈ rep.keys, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) =
            (∑ κ ∈ keys_lo, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) +
            (∑ κ ∈ keys_other, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) +
            (∑ κ ∈ keys_hi_k, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) +
            (∑ κ ∈ keys_eq_k, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) +
            (∑ κ ∈ keys_rem, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) := by
          have hpart : rep.keys = keys_lo ∪ keys_other ∪ keys_hi_k ∪ keys_eq_k ∪ keys_rem := by
            ext κ; simp only [keys_lo, keys_other, keys_hi_k, keys_eq_k, keys_rem, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hκ
              rcases lt_trichotomy κ.1.1 x with hlt | heq | hgt
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hκ, hlt⟩)))
              · by_cases hp_eq : κ.1.2.1 = pIdx
                · rcases lt_trichotomy κ.1.2.2.1.val k.val with hk1 | hk2 | hk3
                  · exact Or.inr ⟨hκ, Or.inl ⟨heq, hp_eq, hk1⟩⟩
                  · exact Or.inl (Or.inr ⟨hκ, heq, hp_eq, Fin.ext hk2⟩)
                  · exact Or.inl (Or.inl (Or.inr ⟨hκ, heq, hp_eq, hk3⟩))
                · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hκ, le_of_eq heq.symm, hp_eq⟩)))
              · by_cases hp_eq : κ.1.2.1 = pIdx
                · exact Or.inr ⟨hκ, Or.inr ⟨hgt, hp_eq⟩⟩
                · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hκ, le_of_lt hgt, hp_eq⟩)))
            · rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union]
          · rw [Finset.disjoint_left]; intro κ h1 h2
            simp only [keys_lo, keys_other, Finset.mem_filter] at h1 h2; exact not_lt_of_ge h2.2.1 h1.2
          · rw [Finset.disjoint_left]; intro κ h1 h2
            simp only [keys_lo, keys_other, keys_hi_k, Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, hlt⟩ | ⟨_, _, hne⟩
            · exact ne_of_lt hlt h2.2.1
            · exact hne h2.2.2.1
          · rw [Finset.disjoint_left]; intro κ h1 h2
            simp only [keys_lo, keys_other, keys_hi_k, keys_eq_k, Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with (⟨_, hlt⟩ | ⟨_, _, hne⟩) | ⟨_, _, _, hk_lt⟩
            · exact ne_of_lt hlt h2.2.1
            · exact hne h2.2.2.1
            · rw [h2.2.2.2] at hk_lt; exact lt_irrefl _ hk_lt
          · rw [Finset.disjoint_left]; intro κ h1 h2
            simp only [keys_lo, keys_other, keys_hi_k, keys_eq_k, keys_rem, Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h2.2 with ⟨hx, hp2, hk_lt⟩ | ⟨hgt, hp2⟩
            · rcases h1 with ((⟨_, hlt⟩ | ⟨_, _, hne⟩) | ⟨_, _, _, hk_gt⟩) | ⟨_, _, _, hk_eq⟩
              · exact ne_of_lt hlt hx
              · exact hne hp2
              · exact lt_asymm hk_lt hk_gt
              · rw [hk_eq] at hk_lt; exact lt_irrefl _ hk_lt
            · rcases h1 with ((⟨_, hlt⟩ | ⟨_, _, hne⟩) | ⟨_, hx, _, _⟩) | ⟨_, hx, _, _⟩
              · exact lt_asymm hlt hgt
              · exact hne hp2
              · exact ne_of_gt hgt hx
              · exact ne_of_gt hgt hx
        rw [hsupp_part, hkeys_part, ← hh1_val, hh2_val, hg3_val, ← hw4_val, hg5_val, smul_add, smul_add]
        abel
      -- Now show `⟨rep_rem.eval, rep_rem.eval_mem⟩ ∈ p • G`!
      -- Notice `⟨rep_rem.eval, rep_rem.eval_mem⟩ = w_rem + p • g_rem` where `w_rem ∈ (cutOf x)^{+(k + 1)}`!
      have hrem_plus : ∃ w_rem g_rem : OAGModel F hP hE hD,
          (∀ H' : CSub (OAGModel F hP hE hD), cutOf F hP hE hD x < H' →
            ∃ h ∈ H', ∃ g : OAGModel F hP hE hD, w_rem = h + (p ^ (k.val + 1)) • g) ∧
          (⟨rep_rem.eval, rep_rem.eval_mem⟩ : OAGModel F hP hE hD) = w_rem + p • g_rem := by
        refine ⟨u t - (∑ i : Fin δ, (Mt i).val • uOf i) - (h1 + h2 + w4), -(g2 + g3 + g5), fun H' hH' => ?_, ?_⟩
        · obtain ⟨hu_h, hu_hh, hu_g, hu_eq⟩ := hu_plus t H' hH'
          -- Each `uOf i ∈ (cutOf x)^{+(k + 1)}`:
          have huOf_plus : ∀ i : Fin δ, ∃ h ∈ H', ∃ g : OAGModel F hP hE hD, uOf i = h + (p ^ (k.val + 1)) • g :=
            fun i => genW_mem_plus_cutOf (κOf i) (le_refl 1) H' hH'
          choose hU hhU gU hgU using huOf_plus
          have hw4_plus : ∃ h ∈ H', ∃ g : OAGModel F hP hE hD, w4 = h + (p ^ (k.val + 1)) • g := by
            dsimp only [InMod] at hw4_inMod; split_ifs at hw4_inMod with hk20
            · exact ⟨w4, le_of_lt hH' _ hw4_inMod, 0, by simp⟩
            · obtain ⟨h, hh, g, hg⟩ := hw4_inMod H' hH'
              have hk2_ge : k.val + 1 ≤ k2 := by dsimp only [k2] at hk20 ⊢; split_ifs at hk20 ⊢ <;> omega
              refine ⟨h, hh, (p ^ (k2 - (k.val + 1))) • g, ?_⟩
              rw [hg, ← mul_smul, ← pow_add, show k.val + 1 + (k2 - (k.val + 1)) = k2 by omega]
          obtain ⟨h4, hh4, g4, hg4⟩ := hw4_plus
          refine ⟨hu_h - (∑ i : Fin δ, (Mt i).val • hU i) - (h1 + h2 + h4),
            H'.sub_mem (H'.sub_mem hu_hh (H'.sum_mem Finset.univ fun i _ => H'.nsmul_mem (hhU i) _))
              (H'.add_mem (H'.add_mem (le_of_lt hH' _ hh1) (le_of_lt hH' _ hh2)) hh4),
            hu_g - (∑ i : Fin δ, (Mt i).val • gU i) - g4, ?_⟩
          have hsum_uOf : (∑ i : Fin δ, (Mt i).val • uOf i) =
              (∑ i : Fin δ, (Mt i).val • hU i) + (p ^ (k.val + 1)) • (∑ i : Fin δ, (Mt i).val • gU i) := by
            calc (∑ i : Fin δ, (Mt i).val • uOf i)
                = ∑ i : Fin δ, (Mt i).val • (hU i + (p ^ (k.val + 1)) • gU i) :=
                  Finset.sum_congr rfl fun i _ => by rw [hgU i]
              _ = (∑ i : Fin δ, (Mt i).val • hU i) + (p ^ (k.val + 1)) • (∑ i : Fin δ, (Mt i).val • gU i) := by
                  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm _ (p ^ (k.val + 1))]
          rw [hu_eq, hsum_uOf, hg4, smul_sub, smul_sub]; abel
        · rw [hu_split, smul_neg]; abel
      obtain ⟨w_rem, g_rem, hw_rem_plus, hrem_eq⟩ := hrem_plus
      -- First show EVERY `κ0 ∈ keys_rem` with `κ0.1.1 = x` has `(p : ℤ) ∣ rep.coeff κ0` (by `p_dvd_coeff_at_limit`!)
      let keys_rem_x := keys_rem.filter (fun κ => κ.1.1 = x)
      let keys_rem_gt := keys_rem.filter (fun κ => x < κ.1.1)
      have hrem_x_dvd : ∀ κ0 ∈ keys_rem_x, (p : ℤ) ∣ rep.coeff κ0 := by
        intro κ0 hκ0
        obtain ⟨hκ0_rem, hx_eq⟩ := Finset.mem_filter.1 hκ0
        obtain ⟨hκ0_mem, hcond⟩ := Finset.mem_filter.1 hκ0_rem
        rcases hcond with ⟨_, hp_eq, hk_lt⟩ | ⟨hgt_x, _⟩
        · have hp_eq' : P[κ0.1.2.1.val]'κ0.1.2.1.isLt = p := by
            dsimp only [p]; congr 1; exact congrArg Fin.val hp_eq
          rw [← hp_eq']
          exact p_dvd_coeff_at_limit hPnodup rep_rem κ0 hκ0_rem
            (fun κ' hκ' => by
              rw [hx_eq]; rcases (Finset.mem_filter.1 hκ').2 with ⟨h1, _, _⟩ | ⟨h1, _⟩
              · exact le_of_eq h1.symm
              · exact le_of_lt h1)
            (fun j hj => by rw [hx_eq]; exact (Finset.mem_filter.1 hj).2)
            w_rem g_rem (by rwa [hp_eq'])
            (Or.inr ⟨k.val + 1, by omega, k.isLt, fun H' hH' => by
              rw [hp_eq']; exact hw_rem_plus H' (hx_eq ▸ hH')⟩)
        · exact absurd hx_eq (ne_of_gt hgt_x)
      -- Subtract `keys_rem_x` (all in `p • G`), leaving `rep_above` with ALL `supp0` and `keys` strictly `> x`!
      have hkeys_rem_x_mem : ∃ gx : OAGModel F hP hE hD,
          (∑ κ ∈ keys_rem_x, rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ)) = p • gx.val := by
        have hs : ∀ κ ∈ keys_rem_x, ∃ gκ : OAGModel F hP hE hD,
            rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ) = p • gκ.val := by
          intro κ hκ
          obtain ⟨q, hq⟩ := hrem_x_dvd κ hκ
          refine ⟨⟨q • genW F hD κ (rep.rArg κ) (rep.sArg κ),
            (RealizeGroup F hD).zsmul_mem (genW_mem_realizeGroup κ (rep.rs_valid κ (Finset.mem_filter.1 (Finset.mem_filter.1 hκ).1).1)) q⟩, ?_⟩
          rw [hq, mul_zsmul, natCast_zsmul]
        choose gκ hgκ using hs
        refine ⟨∑ κ ∈ keys_rem_x.attach, gκ κ.1 κ.2, ?_⟩
        have hv_s : (∑ κ ∈ keys_rem_x.attach, gκ κ.1 κ.2).val = ∑ κ ∈ keys_rem_x.attach, (gκ κ.1 κ.2).val := by
          clear hgκ; induction keys_rem_x.attach using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, ih]
        rw [hv_s, Finset.smul_sum, ← Finset.sum_attach keys_rem_x (fun κ => rep.coeff κ • genW F hD κ (rep.rArg κ) (rep.sArg κ))]
        exact Finset.sum_congr rfl fun κ _ => hgκ κ.1 κ.2
      obtain ⟨gx, hgx⟩ := hkeys_rem_x_mem
      let rep_above : ReducedRep F hD := {
        supp0 := supp_hi
        val0 := fun j => if j ∈ supp_hi then rep.val0 j else 0
        val0_mem := fun j => by
          split_ifs
          · exact rep.val0_mem j
          · exact (jumpSubgroup P E D _).zero_mem
        val0_zero := fun j hj => if_neg hj
        keys := keys_rem_gt
        coeff := rep.coeff
        rArg := rep.rArg
        sArg := rep.sArg
        rs_valid := fun κ hκ => rep.rs_valid κ (Finset.mem_filter.1 (Finset.mem_filter.1 hκ).1).1
        coeff_ne := fun κ hκ => rep.coeff_ne κ (Finset.mem_filter.1 (Finset.mem_filter.1 hκ).1).1 }
      have hrem_split : (⟨rep_rem.eval, rep_rem.eval_mem⟩ : OAGModel F hP hE hD) =
          p • gx + ⟨rep_above.eval, rep_above.eval_mem⟩ := by
        apply OAGModel.ext
        rw [OAGModel.val_add, OAGModel.val_nsmul, ← hgx]
        unfold ReducedRep.eval; dsimp only [rep_rem, rep_above]
        have hpart : keys_rem = keys_rem_x ∪ keys_rem_gt := by
          ext κ; simp only [keys_rem_x, keys_rem_gt, keys_rem, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hκ, (⟨hx, hp2, hk_lt⟩ | ⟨hgt_x, hp2⟩)⟩
            · exact Or.inl ⟨⟨hκ, Or.inl ⟨hx, hp2, hk_lt⟩⟩, hx⟩
            · exact Or.inr ⟨⟨hκ, Or.inr ⟨hgt_x, hp2⟩⟩, hgt_x⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        rw [hpart, Finset.sum_union (Finset.disjoint_left.2 fun κ h1 h2 =>
            ne_of_lt (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2.symm)]
        abel
      -- Show `⟨rep_above.eval, rep_above.eval_mem⟩ ∈ p • G` via `mem_nsmul_of_above_cut`!
      have habove_mem : ∃ ga : OAGModel F hP hE hD,
          (⟨rep_above.eval, rep_above.eval_mem⟩ : OAGModel F hP hE hD) = p • ga := by
        let hiPts : Finset S := supp_hi.image Subtype.val ∪ keys_rem_gt.image (fun κ => κ.1.1)
        by_cases hne : hiPts.Nonempty
        · have hmin_gt : x < hiPts.min' hne := by
            have hmem := Finset.min'_mem hiPts hne
            rcases Finset.mem_union.1 hmem with h1 | h2
            · obtain ⟨j, hj, heq_j⟩ := Finset.mem_image.1 h1
              rw [← heq_j]; exact (Finset.mem_filter.1 hj).2
            · obtain ⟨κ, hκ, heq_k⟩ := Finset.mem_image.1 h2
              rw [← heq_k]; exact (Finset.mem_filter.1 hκ).2
          obtain ⟨z1, hz1J, hlo1, hhi1⟩ := hf.jump_between x (hiPts.min' hne) hmin_gt
          have hx_lt_z1 : x < z1 := lt_of_le_of_ne hlo1 (fun h => by rw [← h, hnj] at hz1J; simp at hz1J)
          let j_1 : JumpPt (P := P) (E := E) (D := D) col := ⟨z1, hz1J⟩
          obtain ⟨h', hh', g', hw_eq'⟩ := hw_rem_plus (cutOf F hP hE hD j_1.1) ((cutOf_lt_iff hf).2 hx_lt_z1)
          apply mem_nsmul_of_above_cut hPnodup pIdx j_1 rep_above
          · intro j hj
            exact Subtype.mk_lt_mk.2 (lt_of_lt_of_le hhi1 (Finset.min'_le hiPts j.1 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, rfl⟩))))
          · intro κ hκ
            exact lt_of_lt_of_le hhi1 (Finset.min'_le hiPts κ.1.1 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨κ, hκ, rfl⟩)))
          · refine ⟨h', hh', (p ^ k.val) • g' + g_rem - gx, ?_⟩
            have h1 : (⟨rep_above.eval, rep_above.eval_mem⟩ : OAGModel F hP hE hD) = w_rem + p • g_rem - p • gx := by
              rw [← hrem_eq, hrem_split]; abel
            rw [h1, hw_eq', smul_sub, smul_add, ← mul_smul, pow_succ']; abel
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hs0 : supp_hi = ∅ := by
            ext j; simp only [Finset.notMem_empty, iff_false]
            intro hj; exact Finset.notMem_empty j.1 (hne ▸ Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, rfl⟩))
          have hk0 : keys_rem_gt = ∅ := by
            ext κ; simp only [Finset.notMem_empty, iff_false]
            intro hκ; exact Finset.notMem_empty κ.1.1 (hne ▸ Finset.mem_union_right _ (Finset.mem_image.2 ⟨κ, hκ, rfl⟩))
          exact ⟨0, OAGModel.ext (by simp [ReducedRep.eval, rep_above, hs0, hk0])⟩
      obtain ⟨ga, hga⟩ := habove_mem
      refine ⟨Mt, h1 + h2 + w4, g2 + g3 + g5 + gx + ga,
        hInMod_add _ _ (hInMod_add _ _ (hcut_inMod h1 hh1) (hcut_inMod h2 hh2)) hw4_inMod, ?_⟩
      rw [hu_split, hrem_split, hga]; simp only [smul_add]; abel
    choose Mt wt gt hwt_inMod hut_eq using hdecomp
    obtain ⟨c, hcp, hcne, hM0⟩ := pigeonhole_zmod hp hgt Mt
    -- Show `∑ t, c t • u t = (∑ t, c t • wt t) + p • g_final`!
    have hcoeff_dvd : ∀ i : Fin δ, p ∣ ∑ t : Fin r, c t * (Mt t i).val := by
      intro i
      haveI : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have := hM0 i
      simpa [ZMod.natCast_zmod_val] using this
    choose qi hqi using hcoeff_dvd
    let w_fin : OAGModel F hP hE hD := ∑ t : Fin r, c t • wt t
    have hw_fin_inMod : InMod w_fin := by
      have haux : ∀ (U : Finset (Fin r)), InMod (∑ t ∈ U, c t • wt t) := by
        intro U; induction U using Finset.induction_on with
        | empty => simpa using hInMod_zero
        | insert a s ha ih => rw [Finset.sum_insert ha]; exact hInMod_add _ _ (hInMod_nsmul _ _ (hwt_inMod a)) ih
      exact haux Finset.univ
    let g_fin : OAGModel F hP hE hD := (∑ i : Fin δ, qi i • uOf i) + (∑ t : Fin r, c t • gt t)
    have hsum_eq : (∑ t : Fin r, c t • u t) = w_fin + p • g_fin := by
      calc (∑ t : Fin r, c t • u t)
          = ∑ t : Fin r, c t • ((∑ i : Fin δ, (Mt t i).val • uOf i) + wt t + p • gt t) :=
            Finset.sum_congr rfl fun t _ => by rw [hut_eq t]
        _ = (∑ t : Fin r, ∑ i : Fin δ, (c t * (Mt t i).val) • uOf i) + w_fin + p • (∑ t : Fin r, c t • gt t) := by
            dsimp only [w_fin]; simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, smul_comm _ p]
        _ = (∑ i : Fin δ, (∑ t : Fin r, c t * (Mt t i).val) • uOf i) + w_fin + p • (∑ t : Fin r, c t • gt t) := by
            congr 2; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
        _ = p • (∑ i : Fin δ, qi i • uOf i) + w_fin + p • (∑ t : Fin r, c t • gt t) := by
            congr 2; rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [hqi i, mul_smul]
        _ = w_fin + p • g_fin := by dsimp only [g_fin]; rw [smul_add]; abel
    have hind := hu_ind c hcp hcne
    dsimp only [InMod] at hw_fin_inMod
    split_ifs at hind hw_fin_inMod with hk20
    · exact hind ⟨w_fin, hw_fin_inMod, g_fin, hsum_eq⟩
    · exact hind ⟨w_fin, hw_fin_inMod, g_fin, hsum_eq⟩
  · -- Lower bound (`←`): `{uOf ⟨i.val, ...⟩ | i : Fin r}` witness `HasQuotDimAtLeast`!
    intro hr
    let u : Fin r → OAGModel F hP hE hD := fun i => uOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
    refine ⟨u, fun i H' hH' => genW_mem_plus_cutOf (κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) (le_refl 1) H' hH',
      fun c hcp ⟨i0, hi0⟩ => ?_⟩
    -- Build `rep_u` for `∑ i : Fin r, c i • u i`!
    let nonzeroI := Finset.univ.filter (fun i : Fin r => c i ≠ 0)
    have hi0_mem : i0 ∈ nonzeroI := Finset.mem_filter.2 ⟨Finset.mem_univ i0, hi0⟩
    have hκ_inj : Function.Injective (fun i : Fin r => κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) := fun a b h =>
      Fin.ext (by simpa [κOf] using congrArg (fun κ => κ.1.2.2.2.val) h)
    let rep_u : ReducedRep F hD := {
      supp0 := ∅
      val0 := fun _ => 0
      val0_mem := fun _ => (jumpSubgroup P E D _).zero_mem
      val0_zero := fun _ _ => rfl
      keys := nonzeroI.image (fun i => κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)
      coeff := fun κ => if h : ∃ i : Fin r, κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ = κ then (c h.choose : ℤ) else 0
      rArg := fun _ => 1
      sArg := fun _ => 0
      rs_valid := fun _ _ => le_refl 1
      coeff_ne := fun κ hκ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hκ
        have hex : ∃ i' : Fin r, κOf ⟨i'.val, lt_of_lt_of_le i'.isLt hr⟩ = κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := ⟨i, rfl⟩
        have hch : hex.choose = i := hκ_inj hex.choose_spec
        simp only [hex, ↓reduceDIte, hch]
        exact Int.ofNat_ne_zero.2 (Finset.mem_filter.1 hi).2 }
    have hrep_u_eval : (⟨rep_u.eval, rep_u.eval_mem⟩ : OAGModel F hP hE hD) = ∑ i : Fin r, c i • u i := by
      apply OAGModel.ext
      have hv_s : (∑ i : Fin r, c i • u i).val = ∑ i : Fin r, (c i : ℤ) • genW F hD (κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) 1 0 := by
        have haux : ∀ (U : Finset (Fin r)),
            (∑ i ∈ U, c i • u i).val = ∑ i ∈ U, (c i : ℤ) • genW F hD (κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) 1 0 := by
          intro U; induction U using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, OAGModel.val_add, OAGModel.val_nsmul, natCast_zsmul, ih]
        exact haux Finset.univ
      rw [hv_s]; unfold ReducedRep.eval; dsimp only [rep_u]
      rw [Finset.sum_empty, zero_add, Finset.sum_image (fun a _ b _ h => hκ_inj h)]
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin r => c i ≠ 0) Finset.univ)]
      · apply Finset.sum_congr rfl; intro i _
        have hex : ∃ i' : Fin r, κOf ⟨i'.val, lt_of_lt_of_le i'.isLt hr⟩ = κOf ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := ⟨i, rfl⟩
        have hch : hex.choose = i := hκ_inj hex.choose_spec
        simp only [hex, ↓reduceDIte, hch]
      · intro i _ hnot
        have hc0 : c i = 0 := by by_contra hne; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
        simp [hc0]
    let κ0 := κOf ⟨i0.val, lt_of_lt_of_le i0.isLt hr⟩
    have hκ0_mem : κ0 ∈ rep_u.keys := Finset.mem_image.2 ⟨i0, hi0_mem, rfl⟩
    have hcoeff_κ0 : rep_u.coeff κ0 = (c i0 : ℤ) := by
      dsimp only [rep_u]
      have hex : ∃ i' : Fin r, κOf ⟨i'.val, lt_of_lt_of_le i'.isLt hr⟩ = κ0 := ⟨i0, rfl⟩
      have hch : hex.choose = i0 := hκ_inj hex.choose_spec
      simp only [hex, ↓reduceDIte, hch]
    split_ifs with hk20
    · rintro ⟨w, hw_cut, g, heq⟩
      have hdvd := p_dvd_coeff_at_limit hPnodup rep_u κ0 hκ0_mem
        (fun κ' hκ' => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hκ'; exact le_refl x)
        (fun _ h => absurd h (Finset.notMem_empty _))
        w g (hrep_u_eval.trans heq) (Or.inl hw_cut)
      rw [hcoeff_κ0] at hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (Int.ofNat_dvd.1 hdvd)) (not_le_of_gt (hcp i0))
    · rintro ⟨w, hw_plus, g, heq⟩
      have hk_lt_E : k.val + 1 < E := by dsimp only [k2] at hk20; split_ifs at hk20 with h; exact h; exact absurd rfl hk20
      have hdvd := p_dvd_coeff_at_limit hPnodup rep_u κ0 hκ0_mem
        (fun κ' hκ' => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hκ'; exact le_refl x)
        (fun _ h => absurd h (Finset.notMem_empty _))
        w g (hrep_u_eval.trans heq)
        (Or.inr ⟨k2, by dsimp only [k2]; rw [if_pos hk_lt_E], by dsimp only [k2]; rw [if_pos hk_lt_E]; omega, hw_plus⟩)
      rw [hcoeff_κ0] at hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (Int.ofNat_dvd.1 hdvd)) (not_le_of_gt (hcp i0))

/-! ### Spine Order Isomorphism & `spineAxioms_realize` -/

/-- For every `x : S`, `cutOf x` belongs to `OAGSpine (OAGModel F hP hE hD) P`! -/
theorem cutOf_mem_spine (hPnodup : P.Nodup)
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) (x : S) :
    IsJump (cutOf F hP hE hD x) ∨ ∃ p ∈ P, HasJumpDimAtLeast p (cutOf F hP hE hD x) 1 := by
  by_cases hJ : (ptSpec (P := P) (E := E) (D := D) col x).isJump = true
  · exact Or.inl ((isJump_cutOf_iff hf x).2 hJ)
  · right
    have hnj : (ptSpec (P := P) (E := E) (D := D) col x).isJump = false := by
      cases hc : (ptSpec (P := P) (E := E) (D := D) col x).isJump
      · rfl
      · exact absurd hc hJ
    obtain ⟨_, pIdxN, hpIdxN, kN, hkN, hdel⟩ := colorSpecAt_limit_has_delta (col x) hnj
    let pIdx : Fin P.length := ⟨pIdxN, hpIdxN⟩
    let k : Fin E := ⟨kN, hkN⟩
    refine ⟨P[pIdx.val]'pIdx.isLt, List.getElem_mem pIdx.isLt, ?_⟩
    have hp : (P[pIdx.val]'pIdx.isLt).Prime := hP _ (List.getElem_mem pIdx.isLt)
    rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp _ 1]
    have hq := (hasQuotDimAtLeast_cutOf_limit_iff (F := F) (hP := hP) (hE := hE) (hD := hD) hPnodup hf x hnj pIdx k 1).2 hdel
    obtain ⟨u, hu_plus, hu_ind⟩ := hq
    refine ⟨u, fun i H' hH' => ?_, fun c hcp hcne => ?_⟩
    · obtain ⟨h, hh, g, hg⟩ := hu_plus i H' hH'
      refine ⟨h, hh, (P[pIdx.val]'pIdx.isLt ^ k.val) • g, ?_⟩
      rw [hg, pow_one, ← mul_smul, pow_succ']
    · simp only [↓reduceIte]
      rintro ⟨h, hh_cut, g, heq⟩
      have hind := hu_ind c hcp hcne
      by_cases hklt : k.val + 1 < E
      · simp only [hklt, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false] at hind
        exact hind ⟨h, fun H' hH' => ⟨h, le_of_lt hH' _ hh_cut, 0, by simp⟩, g, heq⟩
      · simp only [hklt, ↓reduceIte] at hind
        exact hind ⟨h, hh_cut, g, heq⟩

/-- **Main Spine Isomorphism**: `OAGSpine (OAGModel F hP hE hD) P ≃o S`, preserving `oagSpineCol P E D`! -/
theorem oagModel_spine_iso (hPnodup : P.Nodup)
    (hf : SpineAxiomFacts (P := P) (E := E) (D := D) col) :
    ∃ e : S ≃o OAGSpine (OAGModel F hP hE hD) P,
      ∀ x : S, oagSpineCol (G := OAGModel F hP hE hD) P E D (e x) = col x := by
  classical
  let toFun : S → OAGSpine (OAGModel F hP hE hD) P := fun x => ⟨cutOf F hP hE hD x, cutOf_mem_spine hPnodup hf x⟩
  have hsurj : Function.Surjective toFun := by
    intro ⟨H, hH⟩
    rcases hH with hJ | ⟨p, hp_mem, hdim⟩
    · obtain ⟨j, rfl⟩ := (isJump_iff_exists_jumpPt H).1 hJ
      exact ⟨j.1, Subtype.ext rfl⟩
    · by_contra hnot
      have hnot_cut : ∀ x : S, H ≠ cutOf F hP hE hD x := fun x hx => hnot ⟨x, Subtype.ext hx.symm⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp_mem
      exact not_hasJumpDimAtLeast_of_not_cutOf hPnodup H hnot_cut ⟨i, hi⟩ hdim
  have hbij : Function.Bijective toFun := ⟨fun _ _ h => cutOf_injective hf (congrArg Subtype.val h), hsurj⟩
  let eIso : S ≃o OAGSpine (OAGModel F hP hE hD) P :=
    { toEquiv := Equiv.ofBijective toFun hbij
      map_rel_iff' := fun {a b} => cutOf_le_iff hf }
  refine ⟨eIso, fun x => ?_⟩
  apply colorSpecAt_injective
  rw [colorSpecAt_oagSpineCol hP hE hD (eIso x)]
  -- Show `oagSpineColorSpec P E D (eIso x) = ptSpec col x`!
  have hspec_eq : oagSpineColorSpec (G := OAGModel F hP hE hD) P E D (eIso x) = ptSpec col x := by
    have hx_valid : ptSpec (P := P) (E := E) (D := D) col x ∈ allValidColors P.length E D :=
      List.getElem_mem (col x).isLt
    have hJ_eq : decide (IsJump (cutOf F hP hE hD x)) = (ptSpec (P := P) (E := E) (D := D) col x).isJump := by
      rw [isJump_cutOf_iff hf x]; cases hc : (ptSpec (P := P) (E := E) (D := D) col x).isJump <;> simp
    have hD_eq : decide (IsDiscreteAt (cutOf F hP hE hD x)) = (ptSpec (P := P) (E := E) (D := D) col x).isDisc := by
      by_cases hJ : (ptSpec (P := P) (E := E) (D := D) col x).isJump = true
      · rw [isDiscreteAt_cutOf_iff ⟨x, hJ⟩]; cases hc : (ptSpec (P := P) (E := E) (D := D) col x).isDisc <;> simp
      · have hnotD : ¬ IsDiscreteAt (cutOf F hP hE hD x) := fun ⟨st, hst⟩ =>
          hJ ((isJump_cutOf_iff hf x).1 ⟨st, ne_of_gt hst.1, (archLower_eq_of_isStep hst).symm⟩)
        have hspec_nd : (ptSpec (P := P) (E := E) (D := D) col x).isDisc = false := by
          simp only [allValidColors, List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap] at hx_valid
          rcases hx_valid with h1 | (⟨ds, _, h1⟩ | ⟨mat, _, h1⟩)
          · rw [h1] at hJ; exact absurd rfl hJ
          · rw [← h1] at hJ; exact absurd rfl hJ
          · split_ifs at h1; injection h1 with h1'; rw [← h1']
        rw [decide_eq_false hnotD, hspec_nd]
    -- Show `delta` matrices match entry-by-entry!
    have hdelta_len : (ptSpec (P := P) (E := E) (D := D) col x).delta.length = P.length := by
      simp only [allValidColors, List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap] at hx_valid
      rcases hx_valid with h1 | (⟨ds, hds, h1⟩ | ⟨mat, hmat, h1⟩)
      · rw [h1]; simp
      · rw [← h1]; simp [(mem_listPow_iff _ _).1 hds |>.1]
      · split_ifs at h1; injection h1 with h1'; rw [← h1']; exact (mem_listPow_iff _ _).1 hmat |>.1
    have hrow_len_mem : ∀ r ∈ (ptSpec (P := P) (E := E) (D := D) col x).delta, r.length = E := by
      intro r hr
      simp only [allValidColors, List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap] at hx_valid
      rcases hx_valid with h1 | (⟨ds, hds, h1⟩ | ⟨mat, hmat, h1⟩)
      · rw [h1] at hr; have := List.eq_of_mem_replicate hr; rw [this]; simp; omega
      · rw [← h1] at hr; obtain ⟨d, _, hd⟩ := List.mem_map.1 hr; rw [← hd]; simp; omega
      · split_ifs at h1; injection h1 with h1'; rw [← h1'] at hr
        exact (mem_listPow_iff _ _).1 ((mem_listPow_iff _ _).1 hmat |>.2 r hr) |>.1
    have hrow_len : ∀ (i : ℕ) (hi : i < (ptSpec (P := P) (E := E) (D := D) col x).delta.length),
        ((ptSpec (P := P) (E := E) (D := D) col x).delta[i]'hi).length = E :=
      fun i hi => hrow_len_mem _ (List.getElem_mem hi)
    have heIso_val : (eIso x).1 = cutOf F hP hE hD x := rfl
    unfold oagSpineColorSpec; rw [heIso_val]
    cases hcs : ptSpec (P := P) (E := E) (D := D) col x with
    | mk isJ isD del =>
      rw [hcs] at hJ_eq hD_eq hdelta_len hrow_len
      dsimp only at hJ_eq hD_eq hdelta_len hrow_len
      rw [hJ_eq, hD_eq]
      congr 1
      · apply List.ext_getElem
        · simp [hdelta_len]
        · intro i hi1 hi2
          have hiP : i < P.length := by simpa using hi1
          simp only [List.getElem_map]
          apply List.ext_getElem
          · simp [hrow_len i hi2]
          · intro k hk1 hk2
            have hkE : k < E := by simpa using hk1
            simp only [List.getElem_map, List.getElem_range]
            have hget_eq : (del[i]'hi2)[k]'hk2 = (ptSpec (P := P) (E := E) (D := D) col x).getDelta i k := by
              rw [hcs]; unfold OAGColorSpec.getDelta
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hi2, Option.getD_some,
                  List.getElem?_eq_getElem hk2, Option.getD_some]
            rw [hget_eq]
            have hdel_le : (ptSpec (P := P) (E := E) (D := D) col x).getDelta i k ≤ D :=
              colorSpecAt_delta_le hD (col x) i k
            have hp : (P[i]'hiP).Prime := hP _ (List.getElem_mem hiP)
            by_cases hJ : (ptSpec (P := P) (E := E) (D := D) col x).isJump = true
            · by_cases hlt : k + 1 < E
              · rw [if_pos hlt]
                have h0_spec : (ptSpec (P := P) (E := E) (D := D) col x).getDelta i k = 0 := by
                  by_contra hne
                  have := colorSpecAt_jump_delta_top hE (col x) hJ
                    (by omega : 1 ≤ (ptSpec (P := P) (E := E) (D := D) col x).getDelta i k)
                  omega
                rw [h0_spec]
                by_contra hne
                have h1 := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) (k + 1) (k + 2) D 1 hD).2 (by omega)
                exact not_hasQuotDimAtLeast_of_isJump hp ((isJump_cutOf_iff hf x).2 hJ) (by omega) (le_refl 1) h1
              · rw [if_neg hlt]
                have hk_eq : k = E - 1 := by omega
                rw [hk_eq]
                by_cases hdisc : (ptSpec (P := P) (E := E) (D := D) col x).isDisc = true
                · have hdisc_cut : IsDiscreteAt (cutOf F hP hE hD x) := (isDiscreteAt_cutOf_iff ⟨x, hJ⟩).2 hdisc
                  have ⟨hd1, hd2⟩ := hasQuotDimAtLeast_of_isDiscreteAt hp hdisc_cut hE
                  have hge1 := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) E 0 D 1 hD).1 hd1
                  have hle1 : quotDimCap (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) E 0 D ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    have h2 := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) E 0 D 2 (by
                      have := quotDimCap_le (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) E 0 D; omega)).2 hgt
                    exact hd2 h2
                  have hspec1 : (ptSpec (P := P) (E := E) (D := D) col x).getDelta i (E - 1) = 1 := by
                    simp only [allValidColors, List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap] at hx_valid
                    rcases hx_valid with h1 | (⟨ds, _, h1⟩ | ⟨mat, _, h1⟩)
                    · rw [h1]; unfold OAGColorSpec.getDelta
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hiP, Option.getD_some]
                      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; simp
                    · rw [← h1] at hdisc; simp at hdisc
                    · split_ifs at h1; injection h1 with h1'; rw [← h1'] at hdisc; simp at hdisc
                  omega
                · have hnd : (ptSpec (P := P) (E := E) (D := D) col x).isDisc = false := by
                    cases hc : (ptSpec (P := P) (E := E) (D := D) col x).isDisc
                    · rfl
                    · exact absurd hc hdisc
                  apply le_antisymm
                  · set q := quotDimCap (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) E 0 D
                    have hq_le : q ≤ D := quotDimCap_le (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) E 0 D
                    have hq_sat := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) E 0 D q hq_le).2 (le_refl q)
                    exact (hasQuotDimAtLeast_cutOf_jump_iff hPnodup ⟨x, hJ⟩ hnd ⟨i, hiP⟩ q).1 hq_sat
                  · have hq_sat := (hasQuotDimAtLeast_cutOf_jump_iff (F := F) (hP := hP) (hE := hE) (hD := hD)
                        hPnodup ⟨x, hJ⟩ hnd ⟨i, hiP⟩ ((ptSpec (P := P) (E := E) (D := D) col x).getDelta i (E - 1))).2 (le_refl _)
                    exact (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) E 0 D _ (by rwa [← hk_eq])).1 hq_sat
            · have hnj : (ptSpec (P := P) (E := E) (D := D) col x).isJump = false := by
                cases hc : (ptSpec (P := P) (E := E) (D := D) col x).isJump
                · rfl
                · exact absurd hc hJ
              have hiff_lim := hasQuotDimAtLeast_cutOf_limit_iff (F := F) (hP := hP) (hE := hE) (hD := hD)
                hPnodup hf x hnj ⟨i, hiP⟩ ⟨k, hkE⟩
              by_cases hlt : k + 1 < E
              · rw [if_pos hlt]
                apply le_antisymm
                · set q := quotDimCap (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) (k + 1) (k + 2) D
                  have hq_le := quotDimCap_le (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) (k + 1) (k + 2) D
                  have hq_sat := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) (k + 1) (k + 2) D q hq_le).2 (le_refl q)
                  have hq_sat' := hiff_lim q; rw [if_pos hlt] at hq_sat'; exact hq_sat'.1 hq_sat
                · have hq_sat' := hiff_lim ((ptSpec (P := P) (E := E) (D := D) col x).getDelta i k)
                  rw [if_pos hlt] at hq_sat'
                  exact (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) (k + 1) (k + 2) D _ hdel_le).1 (hq_sat'.2 (le_refl _))
              · rw [if_neg hlt]
                have hk_eq : k + 1 = E := by omega
                apply le_antisymm
                · set q := quotDimCap (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) E 0 D
                  have hq_le := quotDimCap_le (G := OAGModel F hP hE hD) P[i] (cutOf F hP hE hD x) E 0 D
                  have hq_sat := (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) E 0 D q hq_le).2 (le_refl q)
                  have hq_sat' := hiff_lim q; rw [if_neg hlt, hk_eq] at hq_sat'; exact hq_sat'.1 hq_sat
                · have hq_sat' := hiff_lim ((ptSpec (P := P) (E := E) (D := D) col x).getDelta i k)
                  rw [if_neg hlt, hk_eq] at hq_sat'
                  exact (hasQuotDimAtLeast_iff_le_quotDimCap P[i] (cutOf F hP hE hD x) E 0 D _ hdel_le).1 (hq_sat'.2 (le_refl _))
  exact hspec_eq

end RealizeQuotDims

/-- **Realization Theorem (`spineAxioms_realize`)**:
    For any prime list `P` (`P.Nodup`), `E ≥ 1`, `D ≥ 1`, any colored linear order `(L, col)`
    satisfying `spineAxioms P.length E D`, and any sentence `η : COForm (numColors P.length E D) 0`,
    there exists a nontrivial ordered abelian group `G` whose spine satisfies `η` iff `(L, col)` does! -/
theorem spineAxioms_realize {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (hPnodup : P.Nodup)
    {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D)
    (L : Type) [LinearOrder L] (col : L → Fin (numColors P.length E D))
    (hax : (spineAxioms P.length E D).Realize col Fin.elim0)
    (η : COForm (numColors P.length E D) 0) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G) (_ : Nontrivial G),
      η.Realize (oagSpineCol (G := G) P E D) Fin.elim0 ↔ η.Realize col Fin.elim0 := by
  let q := max (spineAxioms P.length E D).qrank η.qrank
  obtain ⟨Sset, hS_cnt, hS_type⟩ := exists_countable_same_type col q
  haveI : Countable Sset := hS_cnt.to_subtype
  let colS : Sset → Fin (numColors P.length E D) := fun x => col x.1
  have haxS : (spineAxioms P.length E D).Realize colS Fin.elim0 := by
    rw [← evalSentence_iff colS q (spineAxioms P.length E D) (le_max_left _ _),
        hS_type, evalSentence_iff col q (spineAxioms P.length E D) (le_max_left _ _)]
    exact hax
  have hf : SpineAxiomFacts (P := P) (E := E) (D := D) colS := spineAxiomFacts_of_realize haxS
  let F : ForestData P E D Sset colS := buildForestData hE hD hf
  obtain ⟨j0_s, hj0⟩ := hf.ex_jump
  haveI : Nontrivial (OAGModel F hP hE hD) := OAGModel.nontrivial_of_jump ⟨j0_s, hj0⟩
  obtain ⟨e, he_col⟩ := oagModel_spine_iso (F := F) (hP := hP) (hE := hE) (hD := hD) hPnodup hf
  refine ⟨OAGModel F hP hE hD, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← evalSentence_iff (oagSpineCol (G := OAGModel F hP hE hD) P E D) q η (le_max_right _ _),
      ← typeOf_orderIso colS (oagSpineCol (G := OAGModel F hP hE hD) P E D) e he_col q,
      hS_type, evalSentence_iff col q η (le_max_right _ _)]

end FODecide.OrderedAbelianGroups

