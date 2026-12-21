module

public import NotWrong.Tactics.Procedures.SemenovFlattenProof

/-!
# Semenov Arithmetic: Soundness and Completeness of Block QE and `decideSem`

Proves:
- `elimAllLinOnly_iff` and `elimAllLinOnly_coeff_zero`
- `dom_bound` (exponential dominance inequality `4 * |rest| < 2 ^ xs aMax`)
- `elimActiveIneqs_iff`
- `elimBlock_iff` and `elimBlock_isQF`
- `elimEx_iff`, `qe_iff`, `qe_isQF`, and `decideSem_iff`
-/

@[expose] public section

namespace FODecide.Semenov

/-! ## Helper Lemmas on Lists and `LinSys` -/

theorem le_maxList : ∀ (ns : List Nat) (n : Nat), n ∈ ns → n ≤ maxList ns
  | [], _, h => absurd h List.not_mem_nil
  | m :: ms, n, h => by
      simp only [List.mem_cons] at h
      simp only [maxList]
      rcases h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxList ms n hrest) (Nat.le_max_right _ _)

theorem coeffAt_eq_zero_of_ge : ∀ (cs : List Int) (v : Nat), cs.length ≤ v → coeffAt cs v = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, v + 1, h => coeffAt_eq_zero_of_ge cs v (by simp at h; omega)

theorem coeff_eq_zero_of_ge_maxVar (s : LinSys) (v : Nat) (hv : s.maxVar ≤ v) :
    (∀ e ∈ s.ineqs, e.coeff v = 0) ∧ (∀ c ∈ s.congs, c.expr.coeff v = 0) := by
  unfold LinSys.maxVar at hv
  have h1 : maxList (s.ineqs.map fun e => e.coeffs.length) ≤ v :=
    Nat.le_trans (Nat.le_max_left _ _) hv
  have h2 : maxList (s.congs.map fun c => c.expr.coeffs.length) ≤ v :=
    Nat.le_trans (Nat.le_max_right _ _) hv
  constructor
  · intro e he
    have hle : e.coeffs.length ≤ maxList (s.ineqs.map fun e => e.coeffs.length) :=
      le_maxList _ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact coeffAt_eq_zero_of_ge e.coeffs v (Nat.le_trans hle h1)
  · intro c hc
    have hle : c.expr.coeffs.length ≤ maxList (s.congs.map fun c => c.expr.coeffs.length) :=
      le_maxList _ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact coeffAt_eq_zero_of_ge c.expr.coeffs v (Nat.le_trans hle h2)

theorem coeffAt_zeroCoeff_ne : ∀ (cs : List Int) (v w : Nat), w ≠ v →
    coeffAt (zeroCoeff cs v) w = coeffAt cs w
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: cs, v + 1, w + 1, h => coeffAt_zeroCoeff_ne cs v w (by omega)

theorem LinExpr.coeff_clearVar_ne (e : LinExpr) (v w : Nat) (h : w ≠ v) :
    (e.clearVar v).coeff w = e.coeff w :=
  coeffAt_zeroCoeff_ne e.coeffs v w h

theorem LinExpr.coeff_ofVar_ne (v w : Nat) (h : w ≠ v) : (LinExpr.ofVar v).coeff w = 0 := by
  simp only [LinExpr.ofVar, LinExpr.coeff]
  suffices ∀ (k j : Nat), j ≠ k → coeffAt (setCoeff [] k 1) j = 0 from this v w h
  intro k
  induction k with
  | zero =>
      intro j hj
      cases j with
      | zero => exact absurd rfl hj
      | succ _ => rfl
  | succ k ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j' => exact ih j' (by omega)

theorem elimLinVarCore_preserves_zero (v w : Nat) (s : LinSys)
    (hi0 : ∀ e ∈ s.ineqs, e.coeff w = 0) (hc0 : ∀ c ∈ s.congs, c.expr.coeff w = 0) :
    ∀ s' ∈ elimLinVarCore v s,
      (∀ e ∈ s'.ineqs, e.coeff w = 0) ∧ (∀ c ∈ s'.congs, c.expr.coeff w = 0) := by
  by_cases hwv : w = v
  · subst hwv; exact elimLinVarCore_coeff_zero w s
  · intro s' hs'
    unfold elimLinVarCore at hs'
    dsimp only at hs'
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs'
    rcases hs' with ⟨B, hB, δ, _, rfl⟩
    have hineqs0 : ∀ e ∈ LinExpr.ofVar v :: (s.ineqs ++
        s.congs.filterMap (fun c => if c.mod = 0 then some c.expr else none) ++
        (s.congs.filterMap (fun c => if c.mod = 0 then some c.expr else none)).map LinExpr.neg),
        e.coeff w = 0 := by
      intro e he
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filterMap] at he
      rcases he with rfl | ((h1 | ⟨c, hc, hce⟩) | ⟨e0, ⟨c, hc, hce⟩, rfl⟩)
      · exact LinExpr.coeff_ofVar_ne v w hwv
      · exact hi0 e h1
      · split at hce
        · cases hce; exact hc0 c hc
        · cases hce
      · split at hce
        · cases hce; rw [LinExpr.neg, LinExpr.coeff_smul, hc0 c hc]; simp
        · cases hce
    have hB0 : B.coeff w = 0 := by
      simp only [List.mem_filterMap] at hB
      rcases hB with ⟨e, he, hBe⟩
      split at hBe
      · cases hBe; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar_ne e v w hwv, hineqs0 e he]; simp
      · cases hBe
    have hy0 : (B.add (LinExpr.ofConst (δ : Int))).coeff w = 0 := by
      rw [LinExpr.coeff_add, hB0]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
    constructor
    · intro e he
      simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at he
      rcases he with (⟨he1, _⟩ | ⟨B', hB', rfl⟩) | ⟨U, hU, rfl⟩
      · exact hineqs0 e he1
      · rw [LinExpr.sub, LinExpr.coeff_add, hy0, LinExpr.neg, LinExpr.coeff_smul]
        simp only [List.mem_filterMap] at hB'
        rcases hB' with ⟨e0, he0, hBe0⟩
        split at hBe0
        · cases hBe0; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar_ne e0 v w hwv, hineqs0 e0 he0]; simp
        · cases hBe0
      · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.neg, LinExpr.coeff_smul, hy0]
        simp only [List.mem_filterMap] at hU
        rcases hU with ⟨e0, he0, hUe0⟩
        split at hUe0
        · cases hUe0; rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar_ne e0 v w hwv, hineqs0 e0 he0]; simp
        · cases hUe0
    · intro c hc
      simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨hc1, _⟩, _⟩ | ⟨⟨m, S⟩, hS, rfl⟩
      · exact hc0 c hc1
      · dsimp only
        rw [LinExpr.coeff_add, hy0, Int.zero_add]
        simp only [List.mem_cons, List.mem_filterMap] at hS
        rcases hS with h0 | ⟨c0, hc0m, hc0e⟩
        · cases h0; simp [LinExpr.zero, LinExpr.coeff, coeffAt]
        · split at hc0e
          · cases hc0e
          · cases hc0e
            simp only [List.mem_filter] at hc0m
            rw [LinExpr.coeff_smul, LinExpr.coeff_clearVar_ne c0.expr v w hwv, hc0 c0 hc0m.1]; simp

theorem elimLinVar_preserves_zero (v w : Nat) (s : LinSys)
    (hi0 : ∀ e ∈ s.ineqs, e.coeff w = 0) (hc0 : ∀ c ∈ s.congs, c.expr.coeff w = 0) :
    ∀ s' ∈ elimLinVar v s,
      (∀ e ∈ s'.ineqs, e.coeff w = 0) ∧ (∀ c ∈ s'.congs, c.expr.coeff w = 0) := by
  intro s' hs'
  unfold elimLinVar at hs'
  cases hsimp : s.simplify? with
  | none => rw [hsimp] at hs'; cases hs'
  | some s0 =>
      rw [hsimp] at hs'
      have hsub0 := LinSys.simplify?_subset s s0 hsimp
      have hi0' : ∀ e ∈ s0.ineqs, e.coeff w = 0 := fun e he => hi0 e (hsub0.1 e he)
      have hc0' : ∀ c ∈ s0.congs, c.expr.coeff w = 0 := fun c hc => hc0 c (hsub0.2 c hc)
      by_cases hall : (s0.ineqs.all (fun e => e.coeff v == 0) && s0.congs.all (fun c => c.expr.coeff v == 0)) = true
      · simp only [hall, ↓reduceIte, List.mem_singleton] at hs'
        subst hs'; exact ⟨hi0', hc0'⟩
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hs'
        rcases hs' with ⟨s1, hs1, hsimp1⟩
        have hsub1 := LinSys.simplify?_subset s1 s' hsimp1
        have hpz := elimLinVarCore_preserves_zero v w s0 hi0' hc0' s1 hs1
        exact ⟨fun e he => hpz.1 e (hsub1.1 e he), fun c hc => hpz.2 c (hsub1.2 c hc)⟩

theorem elimLinVars_iff (exps : List (Nat × Nat)) (ρ : Nat → Int) :
    ∀ (vs : List Nat) (syss : List LinSys),
      (∀ v ∈ vs, inExps v exps = false) →
      ((∃ s ∈ syss, ∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s.eval xs ρ) ↔
       (∃ s' ∈ elimLinVars vs syss, ∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s'.eval xs ρ))
  | [], syss, _ => Iff.rfl
  | v :: vs, syss, hvs => by
      have hv_notin : inExps v exps = false := hvs v (List.mem_cons_self ..)
      have hne : ∀ p ∈ exps, p.1 ≠ v ∧ p.2 ≠ v := by
        intro p hp
        unfold inExps at hv_notin
        have h1 : (p.1 == v || p.2 == v) = false := by
          cases h : (p.1 == v || p.2 == v)
          · rfl
          · have : exps.any (fun p => p.1 == v || p.2 == v) = true := List.any_eq_true.mpr ⟨p, hp, h⟩
            rw [this] at hv_notin; cases hv_notin
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
        exact h1
      have hstep :
          (∃ s ∈ syss, ∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s.eval xs ρ) ↔
          (∃ s' ∈ syss.flatMap (elimLinVar v), ∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s'.eval xs ρ) := by
        simp only [List.mem_flatMap]
        constructor
        · rintro ⟨s, hs, xs, hexp, hse⟩
          have ⟨s', hs', hse'⟩ := (elimLinVar_iff v s xs ρ).mp ⟨xs v, by
            have heq : updNat xs v (xs v) = xs := funext fun i => by unfold updNat; split <;> simp_all
            rw [heq]; exact hse⟩
          exact ⟨s', ⟨s, hs, hs'⟩, xs, hexp, hse'⟩
        · rintro ⟨s', ⟨s, hs, hs'⟩, xs, hexp, hse'⟩
          have ⟨x, hx⟩ := (elimLinVar_iff v s xs ρ).mpr ⟨s', hs', hse'⟩
          refine ⟨s, hs, updNat xs v x, ?_, hx⟩
          intro p hp
          have ⟨h1, h2⟩ := hne p hp
          simp only [updNat, h1, h2, ↓reduceIte]
          exact hexp p hp
      exact hstep.trans (elimLinVars_iff exps ρ vs (syss.flatMap (elimLinVar v))
        (fun w hw => hvs w (List.mem_cons_of_mem _ hw)))

theorem elimLinVars_zero :
    ∀ (vs : List Nat) (syss : List LinSys) (w : Nat),
      (w ∈ vs ∨ ∀ s ∈ syss, (∀ e ∈ s.ineqs, e.coeff w = 0) ∧ (∀ c ∈ s.congs, c.expr.coeff w = 0)) →
      ∀ s' ∈ elimLinVars vs syss, (∀ e ∈ s'.ineqs, e.coeff w = 0) ∧ (∀ c ∈ s'.congs, c.expr.coeff w = 0)
  | [], syss, w, h, s', hs' => by
      rcases h with hmem | hall
      · exact absurd hmem List.not_mem_nil
      · exact hall s' hs'
  | v :: vs, syss, w, h, s', hs' => by
      apply elimLinVars_zero vs (syss.flatMap (elimLinVar v)) w _ s' hs'
      rcases h with hmem | hall
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · right
          intro s1 hs1
          simp only [List.mem_flatMap] at hs1
          rcases hs1 with ⟨s0, _, hs0⟩
          exact elimLinVar_coeff_zero w s0 s1 hs0
        · exact Or.inl hrest
      · right
        intro s1 hs1
        simp only [List.mem_flatMap] at hs1
        rcases hs1 with ⟨s0, hs0m, hs0⟩
        exact elimLinVar_preserves_zero v w s0 (hall s0 hs0m).1 (hall s0 hs0m).2 s1 hs0

theorem elimAllLinOnly_iff (exps : List (Nat × Nat)) (s : LinSys) (ρ : Nat → Int) :
    (∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s.eval xs ρ) ↔
    (∃ s' ∈ elimAllLinOnly exps s, ∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s'.eval xs ρ) := by
  unfold elimAllLinOnly
  cases hsimp : s.simplify? with
  | none =>
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      rintro ⟨xs, _, hse⟩
      have h := LinSys.simplify?_iff s xs ρ
      rw [hsimp] at h
      exact h hse
  | some s0 =>
      have h := elimLinVars_iff exps ρ ((List.range s0.maxVar).filter fun v => !inExps v exps) [s0] (by
        intro v hv
        simp only [List.mem_filter, Bool.not_eq_true'] at hv
        exact hv.2)
      simp only [List.mem_singleton, exists_eq_left] at h
      rw [← h]
      apply exists_congr
      intro xs
      apply and_congr Iff.rfl
      have hs := LinSys.simplify?_iff s xs ρ
      rw [hsimp] at hs
      exact hs.symm

theorem elimAllLinOnly_coeff_zero (exps : List (Nat × Nat)) (s : LinSys) :
    ∀ s' ∈ elimAllLinOnly exps s, ∀ w : Nat, inExps w exps = false →
      (∀ e ∈ s'.ineqs, e.coeff w = 0) ∧ (∀ c ∈ s'.congs, c.expr.coeff w = 0) := by
  intro s' hs' w hw
  unfold elimAllLinOnly at hs'
  cases hsimp : s.simplify? with
  | none => rw [hsimp] at hs'; cases hs'
  | some s0 =>
      rw [hsimp] at hs'
      apply elimLinVars_zero _ [s0] w _ s' hs'
      by_cases hlt : w < s0.maxVar
      · left
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hw]⟩
      · right
        intro s1 hs1
        simp only [List.mem_singleton] at hs1
        subst hs1
        exact coeff_eq_zero_of_ge_maxVar s1 w (by omega)

theorem evalCoeffs_eq_zero (xs : Nat → Nat) :
    ∀ (cs : List Int) (start : Nat), (∀ i, coeffAt cs i = 0) → evalCoeffs xs cs start = 0
  | [], _, _ => rfl
  | c :: cs, start, h => by
      have hc : c = 0 := h 0
      rw [evalCoeffs, hc, Int.zero_mul, Int.zero_add]
      exact evalCoeffs_eq_zero xs cs (start + 1) (fun i => h (i + 1))

theorem LinSys.toSemForm_isQF (s : LinSys) : s.toSemForm.isQF = true := by
  apply SemForm.isQF_andList
  intro φ hφ
  simp only [List.mem_append, List.mem_map] at hφ
  rcases hφ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem LinSys.toSemForm_iff (s : LinSys) (ρ : Nat → Int)
    (hi0 : ∀ e ∈ s.ineqs, ∀ w, e.coeff w = 0)
    (hc0 : ∀ c ∈ s.congs, ∀ w, c.expr.coeff w = 0) :
    s.toSemForm.eval ρ ↔ ∃ xs : Nat → Nat, s.eval xs ρ := by
  unfold LinSys.toSemForm
  rw [SemForm.eval_andList]
  have heval : ∀ (xs : Nat → Nat) (e : LinExpr), (∀ w, e.coeff w = 0) → e.eval xs ρ = e.param.eval ρ := by
    intro xs e h
    simp only [LinExpr.eval, evalCoeffs_eq_zero xs e.coeffs 0 h, Int.zero_add]
  constructor
  · intro h
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro e he
      rw [heval _ e (hi0 e he)]
      exact h (SemForm.le0 e.param) (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    · intro c hc
      have h1 := h (SemForm.dvd c.mod c.expr.param) (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      simp only [LinCong.eval, SemForm.eval, heval _ c.expr (hc0 c hc)] at h1 ⊢
      exact h1
  · rintro ⟨xs, hi, hc⟩ φ hφ
    simp only [List.mem_append, List.mem_map] at hφ
    rcases hφ with ⟨e, he, rfl⟩ | ⟨c, hc', rfl⟩
    · have h := hi e he; rw [heval xs e (hi0 e he)] at h; exact h
    · have h := hc c hc'; simp only [LinCong.eval, heval xs c.expr (hc0 c hc')] at h; exact h

theorem LinSys.eval_substVar (xs : Nat → Nat) (ρ : Nat → Int) (s : LinSys) (v : Nat) (repl : LinExpr)
    (h : (xs v : Int) = repl.eval xs ρ) :
    (s.substVar v repl).eval xs ρ ↔ s.eval xs ρ := by
  unfold LinSys.substVar LinSys.eval
  constructor <;> intro ⟨hi, hc⟩ <;> refine ⟨?_, ?_⟩
  · intro e he
    have := hi _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    rwa [LinExpr.eval_substVar xs ρ e repl v h] at this
  · intro c hcm
    have := hc _ (List.mem_map.mpr ⟨c, hcm, rfl⟩)
    simp only [LinCong.eval, LinExpr.eval_substVar xs ρ c.expr repl v h] at this ⊢
    exact this
  · intro e he
    simp only [List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩
    rw [LinExpr.eval_substVar xs ρ e0 repl v h]
    exact hi e0 he0
  · intro c hcm
    simp only [List.mem_map] at hcm
    rcases hcm with ⟨c0, hc0, rfl⟩
    simp only [LinCong.eval, LinExpr.eval_substVar xs ρ c0.expr repl v h]
    exact hc c0 hc0

theorem LinSys.eval_normalizeZeroMod (xs : Nat → Nat) (ρ : Nat → Int) (s : LinSys) :
    s.normalizeZeroMod.eval xs ρ ↔ s.eval xs ρ := by
  unfold LinSys.normalizeZeroMod LinSys.eval
  constructor
  · intro ⟨hi, hc⟩
    refine ⟨fun e he => hi e (by simp [he]), fun c hcm => ?_⟩
    unfold LinCong.eval
    by_cases hm0 : c.mod = 0
    · simp only [hm0, ↓reduceIte]
      have h1 : 0 ≤ c.expr.eval xs ρ :=
        hi _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, hcm, by simp [hm0]⟩)))
      have h2 : 0 ≤ c.expr.neg.eval xs ρ :=
        hi _ (List.mem_append_right _ (List.mem_map.mpr ⟨c.expr, List.mem_filterMap.mpr ⟨c, hcm, by simp [hm0]⟩, rfl⟩))
      rw [LinExpr.eval_neg] at h2; omega
    · simp only [hm0, ↓reduceIte]
      have h := hc c (List.mem_filter.mpr ⟨hcm, by simp [hm0]⟩)
      simp only [LinCong.eval, hm0, ↓reduceIte] at h
      exact h
  · intro ⟨hi, hc⟩
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_map, List.mem_filterMap] at he
      rcases he with (he1 | ⟨c, hcm, hce⟩) | ⟨e0, ⟨c, hcm, hce⟩, rfl⟩
      · exact hi e he1
      · split at hce
        · rename_i hm0; cases hce
          have h := hc c hcm; simp only [LinCong.eval, hm0, ↓reduceIte] at h; omega
        · cases hce
      · split at hce
        · rename_i hm0; cases hce
          have h := hc c hcm; simp only [LinCong.eval, hm0, ↓reduceIte] at h
          rw [LinExpr.eval_neg]; omega
        · cases hce
    · intro c hcm
      simp only [List.mem_filter] at hcm
      exact hc c hcm.1

/-! ## Helper Lemmas for `findDupBase`, `findDupExp`, `pickEach` -/

theorem findDupBase_spec : ∀ (exps : List (Nat × Nat)) (a1 a2 : Nat) (rest : List (Nat × Nat)),
    findDupBase exps = some (a1, a2, rest) →
    rest.length + 1 = exps.length ∧
    ∀ xs : Nat → Nat,
      (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ↔
      ((∀ p ∈ rest, xs p.1 = 2 ^ xs p.2) ∧ xs a1 = xs a2)
  | [], _, _, _, h => by simp [findDupBase] at h
  | (b, a) :: ps, a1, a2, rest, h => by
      unfold findDupBase at h
      cases hfind : ps.find? (fun p => p.1 == b) with
      | some p =>
          rw [hfind] at h
          cases h
          have hpmem : p ∈ ps := List.mem_of_find?_eq_some hfind
          have hpb : p.1 = b := by
            have := List.find?_some hfind; simp at this; exact this
          have hlen : (ps.erase (b, p.2)).length + 1 = ps.length := by
            have hpeq : (b, p.2) = p := by cases p; simp at hpb; subst hpb; rfl
            rw [hpeq]
            have h1 := List.length_erase_of_mem hpmem
            have hpos : 1 ≤ ps.length := List.length_pos_of_mem hpmem
            omega
          refine ⟨by simp [hlen], fun xs => ?_⟩
          constructor
          · intro hall
            have h1 : xs b = 2 ^ xs a := hall (b, a) (List.mem_cons_self ..)
            have h2 : xs b = 2 ^ xs p.2 := by
              have := hall p (List.mem_cons_of_mem _ hpmem); rwa [hpb] at this
            have haeq : xs a = xs p.2 := by
              have hpow : 2 ^ xs a = 2 ^ xs p.2 := h1.symm.trans h2
              by_cases hlt : xs a < xs p.2
              · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt; omega
              · by_cases hgt : xs p.2 < xs a
                · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
                · omega
            exact ⟨fun q hq => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq'
              · exact h1
              · exact hall q (List.mem_cons_of_mem _ (List.mem_of_mem_erase hq')), haeq⟩
          · intro ⟨hrest, haeq⟩ q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact hrest (b, a) (List.mem_cons_self ..)
            · by_cases hqeq : q = (b, p.2)
              · subst hqeq
                have h1 : xs b = 2 ^ xs a := hrest (b, a) (List.mem_cons_self ..)
                rw [h1, haeq]
              · exact hrest q (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hqeq).mpr hq'))
      | none =>
          rw [hfind] at h
          cases hrec : findDupBase ps with
          | none => rw [hrec] at h; cases h
          | some res =>
              rw [hrec] at h
              rcases res with ⟨a1', a2', rest'⟩
              cases h
              have ⟨hlen, hiff⟩ := findDupBase_spec ps a1 a2 rest' hrec
              refine ⟨by simp [hlen], fun xs => ?_⟩
              simp only [List.mem_cons, forall_eq_or_imp]
              rw [hiff xs]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem findDupBase_none_nodup : ∀ (exps : List (Nat × Nat)),
    findDupBase exps = none →
    ∀ p q, p ∈ exps → q ∈ exps → p.1 = q.1 → p = q
  | [], _ => fun _ _ hp => absurd hp List.not_mem_nil
  | (b, a) :: ps, h => by
      unfold findDupBase at h
      cases hfind : ps.find? (fun p => p.1 == b) with
      | some _ => rw [hfind] at h; cases h
      | none =>
          rw [hfind] at h
          cases hrec : findDupBase ps with
          | some _ => rw [hrec] at h; cases h
          | none =>
              have hno : ∀ r ∈ ps, r.1 ≠ b := by
                intro r hr hrb
                have := List.find?_eq_none.mp hfind r hr
                simp [hrb] at this
              have ih := findDupBase_none_nodup ps hrec
              intro p q hp hq hpq
              simp only [List.mem_cons] at hp hq
              rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
              · rfl
              · exact absurd hpq.symm (hno q hq')
              · exact absurd hpq (hno p hp')
              · exact ih p q hp' hq' hpq

theorem findDupExp_spec : ∀ (exps : List (Nat × Nat)) (b1 b2 : Nat) (rest : List (Nat × Nat)),
    findDupExp exps = some (b1, b2, rest) →
    rest.length + 1 = exps.length ∧
    ∀ xs : Nat → Nat,
      (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ↔
      ((∀ p ∈ rest, xs p.1 = 2 ^ xs p.2) ∧ xs b1 = xs b2)
  | [], _, _, _, h => by simp [findDupExp] at h
  | (b, a) :: ps, b1, b2, rest, h => by
      unfold findDupExp at h
      cases hfind : ps.find? (fun p => p.2 == a) with
      | some p =>
          rw [hfind] at h
          cases h
          have hpmem : p ∈ ps := List.mem_of_find?_eq_some hfind
          have hpa : p.2 = a := by
            have := List.find?_some hfind; simp at this; exact this
          have hlen : (ps.erase (p.1, a)).length + 1 = ps.length := by
            have hpeq : (p.1, a) = p := by cases p; simp at hpa; subst hpa; rfl
            rw [hpeq]
            have h1 := List.length_erase_of_mem hpmem
            have hpos : 1 ≤ ps.length := List.length_pos_of_mem hpmem
            omega
          refine ⟨by simp [hlen], fun xs => ?_⟩
          constructor
          · intro hall
            have h1 : xs b = 2 ^ xs a := hall (b, a) (List.mem_cons_self ..)
            have h2 : xs p.1 = 2 ^ xs a := by
              have := hall p (List.mem_cons_of_mem _ hpmem); rwa [hpa] at this
            exact ⟨fun q hq => by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq'
              · exact h1
              · exact hall q (List.mem_cons_of_mem _ (List.mem_of_mem_erase hq')), h1.trans h2.symm⟩
          · intro ⟨hrest, hbeq⟩ q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact hrest (b, a) (List.mem_cons_self ..)
            · by_cases hqeq : q = (p.1, a)
              · subst hqeq
                have h1 : xs b = 2 ^ xs a := hrest (b, a) (List.mem_cons_self ..)
                rw [← hbeq, h1]
              · exact hrest q (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hqeq).mpr hq'))
      | none =>
          rw [hfind] at h
          cases hrec : findDupExp ps with
          | none => rw [hrec] at h; cases h
          | some res =>
              rw [hrec] at h
              rcases res with ⟨b1', b2', rest'⟩
              cases h
              have ⟨hlen, hiff⟩ := findDupExp_spec ps b1 b2 rest' hrec
              refine ⟨by simp [hlen], fun xs => ?_⟩
              simp only [List.mem_cons, forall_eq_or_imp]
              rw [hiff xs]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem pickEach_spec : ∀ (exps : List (Nat × Nat)) (p : Nat × Nat) (rest : List (Nat × Nat)),
    (p, rest) ∈ pickEach exps →
    rest.length + 1 = exps.length ∧
    (∀ q, q ∈ exps ↔ q = p ∨ q ∈ rest)
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, p, rest, h => by
      simp only [pickEach, List.mem_cons, List.mem_map] at h
      rcases h with h0 | ⟨⟨p', rest'⟩, hmem, hmk⟩
      · cases h0
        exact ⟨rfl, fun q => List.mem_cons⟩
      · cases hmk
        have ⟨hlen, hiff⟩ := pickEach_spec xs p' rest' hmem
        refine ⟨by simp [hlen], fun q => ?_⟩
        simp only [List.mem_cons, hiff q]
        exact ⟨fun h => by rcases h with h1 | (h2 | h3); exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | (h2 | h3); exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩

theorem pickEach_ex_max (exps : List (Nat × Nat)) (hne : exps ≠ []) (xs : Nat → Nat) :
    ∃ p rest, (p, rest) ∈ pickEach exps ∧ ∀ q ∈ rest, xs q.2 ≤ xs p.2 := by
  induction exps with
  | nil => exact absurd rfl hne
  | cons x ps ih =>
      cases ps with
      | nil => exact ⟨x, [], List.mem_cons_self .., fun _ h => absurd h List.not_mem_nil⟩
      | cons y ps' =>
          rcases ih (by simp) with ⟨p, rest, hmem, hmax⟩
          by_cases hle : xs p.2 ≤ xs x.2
          · refine ⟨x, y :: ps', List.mem_cons_self .., fun q hq => ?_⟩
            have hiff := (pickEach_spec (y :: ps') p rest hmem).2 q
            rcases hiff.mp hq with rfl | hq'
            · exact hle
            · exact Nat.le_trans (hmax q hq') hle
          · refine ⟨p, x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(p, rest), hmem, rfl⟩), fun q hq => ?_⟩
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · omega
            · exact hmax q hq'

theorem pickEach_not_in_rest : ∀ (exps : List (Nat × Nat)),
    findDupBase exps = none →
    ∀ (bMax aMax : Nat) (rest : List (Nat × Nat)),
      ((bMax, aMax), rest) ∈ pickEach exps →
      ∀ p ∈ rest, p.1 ≠ bMax
  | [], _, _, _, _, hpick => absurd hpick List.not_mem_nil
  | (b, a) :: ps, hdb, bMax, aMax, rest, hpick => by
      unfold findDupBase at hdb
      cases hfind : ps.find? (fun p => p.1 == b) with
      | some _ => rw [hfind] at hdb; cases hdb
      | none =>
          rw [hfind] at hdb
          cases hrec : findDupBase ps with
          | some _ => rw [hrec] at hdb; cases hdb
          | none =>
              have hno : ∀ r ∈ ps, r.1 ≠ b := by
                intro r hr hrb
                have := List.find?_eq_none.mp hfind r hr
                simp [hrb] at this
              simp only [pickEach, List.mem_cons, List.mem_map] at hpick
              rcases hpick with h0 | ⟨⟨⟨b', a'⟩, rest'⟩, hmem, hmk⟩
              · cases h0; exact hno
              · cases hmk
                intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | hp'
                · have hbm : (bMax, aMax) ∈ ps := (pickEach_spec ps (bMax, aMax) rest' hmem).2 (bMax, aMax) |>.mpr (Or.inl rfl)
                  exact Ne.symm (hno (bMax, aMax) hbm)
                · exact pickEach_not_in_rest ps hrec bMax aMax rest' hmem p hp'

/-! ## Exponential Dominance Inequality -/

theorem evalCoeffs_bound (xs : Nat → Nat) (bMax C aMax : Nat) :
    ∀ (cs : List Int) (start : Nat),
      (∀ i, start + i ≠ bMax → coeffAt cs i ≠ 0 → 2 ^ (C + 1) * xs (start + i) ≤ 2 ^ xs aMax) →
      (∀ i, start + i = bMax → coeffAt cs i = 0) →
      2 ^ (C + 1) * (evalCoeffs xs cs start).natAbs ≤
        sumAbsExcept bMax cs start * 2 ^ xs aMax := by
  intro cs
  induction cs with
  | nil => intro _ _ _; simp [evalCoeffs, sumAbsExcept]
  | cons c cs ih =>
      intro start hbound hzero
      simp only [evalCoeffs, sumAbsExcept]
      have ih' := ih (start + 1)
        (fun i hi hc => by
          have h := hbound (i + 1) (by omega) hc
          rwa [show start + (i + 1) = start + 1 + i by omega] at h)
        (fun i hi => hzero (i + 1) (by omega))
      by_cases hhit : start = bMax
      · subst hhit
        have hc0 : c = 0 := hzero 0 (by omega)
        simp only [hc0, Int.zero_mul, Int.zero_add, ↓reduceIte, Nat.zero_add]
        exact ih'
      · simp only [hhit, ↓reduceIte]
        have htri : (c * (xs start : Int) + evalCoeffs xs cs (start + 1)).natAbs ≤
            c.natAbs * xs start + (evalCoeffs xs cs (start + 1)).natAbs := by
          have h1 := Int.natAbs_add_le (c * (xs start : Int)) (evalCoeffs xs cs (start + 1))
          rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
          exact h1
        have hterm : 2 ^ (C + 1) * (c.natAbs * xs start) ≤ c.natAbs * 2 ^ xs aMax := by
          by_cases hc0 : c = 0
          · simp [hc0]
          · have hb := hbound 0 (by omega) hc0
            calc 2 ^ (C + 1) * (c.natAbs * xs start)
                = c.natAbs * (2 ^ (C + 1) * xs start) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (C + 1)) c.natAbs, Nat.mul_assoc]
              _ ≤ c.natAbs * 2 ^ xs aMax := Nat.mul_le_mul_left _ hb
        calc 2 ^ (C + 1) * (c * (xs start : Int) + evalCoeffs xs cs (start + 1)).natAbs
            ≤ 2 ^ (C + 1) * (c.natAbs * xs start + (evalCoeffs xs cs (start + 1)).natAbs) :=
                Nat.mul_le_mul_left _ htri
          _ = 2 ^ (C + 1) * (c.natAbs * xs start) + 2 ^ (C + 1) * (evalCoeffs xs cs (start + 1)).natAbs :=
                Nat.mul_add _ _ _
          _ ≤ c.natAbs * 2 ^ xs aMax + sumAbsExcept bMax cs (start + 1) * 2 ^ xs aMax :=
                Nat.add_le_add hterm ih'
          _ = (c.natAbs + sumAbsExcept bMax cs (start + 1)) * 2 ^ xs aMax :=
                (Nat.add_mul _ _ _).symm

theorem sumAbsExcept_zeroCoeff (bMax : Nat) :
    ∀ (cs : List Int) (start : Nat),
      start ≤ bMax →
      sumAbsExcept bMax (zeroCoeff cs (bMax - start)) start = sumAbsExcept bMax cs start
  | [], _, _ => rfl
  | c :: cs, start, hle => by
      by_cases heq : start = bMax
      · have hsub : bMax - start = 0 := by omega
        rw [hsub]
        simp only [zeroCoeff, sumAbsExcept, heq, ↓reduceIte]
      · have hsub : bMax - start = (bMax - (start + 1)) + 1 := by omega
        rw [hsub]
        simp only [zeroCoeff, sumAbsExcept, heq, ↓reduceIte]
        rw [sumAbsExcept_zeroCoeff bMax cs (start + 1) (by omega)]

/-- Core exponential dominance bound: when `X_{aMax} ≥ 2 * C + 4` and `X_{aMax} ≥ X_{a_i} + C + 1`
for all other exponents, and every active variable in `e` (other than `bMax`) appears in
`(bMax, aMax) :: restExps`, the non-`bMax` variable sum in `e` has absolute value `< 2 ^ X_{aMax} / 4`. -/
theorem dom_bound (xs : Nat → Nat) (ρ : Nat → Int)
    (bMax aMax maxS : Nat) (restExps : List (Nat × Nat)) (e : LinExpr)
    (hrest : ∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2)
    (hno_b : ∀ p ∈ restExps, p.1 ≠ bMax)
    (hact : ∀ i, i ≠ bMax → e.coeff i ≠ 0 → inExps i ((bMax, aMax) :: restExps) = true)
    (hS : sumAbsExcept bMax e.coeffs 0 ≤ maxS)
    (hdom : 2 * (natLog2 (4 * maxS + 1) + 3) + 4 ≤ xs aMax)
    (hsep : ∀ p ∈ restExps, xs p.2 + (natLog2 (4 * maxS + 1) + 3) + 1 ≤ xs aMax) :
    4 * ((e.clearVar bMax).eval xs ρ - e.param.eval ρ).natAbs < 2 ^ xs aMax := by
  let C := natLog2 (4 * maxS + 1) + 3
  have hCeq : C = Nat.log2 (4 * maxS + 1) + 3 := by simp [C, natLog2_eq]
  have hsub_eq : (e.clearVar bMax).eval xs ρ - e.param.eval ρ =
      evalCoeffs xs (zeroCoeff e.coeffs bMax) 0 := by
    simp only [LinExpr.eval, LinExpr.clearVar]; omega
  rw [hsub_eq]
  have hbound : ∀ i, 0 + i ≠ bMax → coeffAt (zeroCoeff e.coeffs bMax) i ≠ 0 →
      2 ^ (C + 1) * xs (0 + i) ≤ 2 ^ xs aMax := by
    intro i hne hc
    simp only [Nat.zero_add] at hne ⊢
    rw [coeffAt_zeroCoeff_ne e.coeffs bMax i hne] at hc
    have hin := hact i hne hc
    unfold inExps at hin
    simp only [List.any_cons, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
    rcases hin with (rfl | rfl) | ⟨p, hp, rfl | rfl⟩
    · exact absurd rfl hne
    · exact two_pow_dom_linear C (xs aMax) hdom
    · have hpeq := hrest p hp
      have hple := hsep p hp
      rw [hpeq, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
    · have hple := hsep p hp
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : xs p.2 ≤ xs aMax))
        (two_pow_dom_linear C (xs aMax) hdom)
  have hzero : ∀ i, 0 + i = bMax → coeffAt (zeroCoeff e.coeffs bMax) i = 0 := by
    intro i hi
    simp only [Nat.zero_add] at hi
    subst hi
    exact e.coeff_clearVar i
  have hmul := evalCoeffs_bound xs bMax C aMax (zeroCoeff e.coeffs bMax) 0 hbound hzero
  have hsum : sumAbsExcept bMax (zeroCoeff e.coeffs bMax) 0 = sumAbsExcept bMax e.coeffs 0 := by
    have := sumAbsExcept_zeroCoeff bMax e.coeffs 0 (Nat.zero_le _)
    simpa using this
  rw [hsum] at hmul
  have hpowC : 4 * maxS + 1 < 2 ^ (Nat.log2 (4 * maxS + 1) + 1) :=
    lt_two_pow_log2_succ (4 * maxS + 1)
  have hpowC1 : 4 * (4 * maxS + 1) < 2 ^ (C + 1) := by
    have h1 : 2 ^ (C + 1) = 8 * 2 ^ (Nat.log2 (4 * maxS + 1) + 1) := by
      have : C + 1 = (Nat.log2 (4 * maxS + 1) + 1) + 3 := by omega
      rw [this, Nat.pow_add]; omega
    omega
  have hpos : 0 < 2 ^ xs aMax := Nat.one_le_pow _ _ (by omega)
  by_cases h0 : (evalCoeffs xs (zeroCoeff e.coeffs bMax) 0).natAbs = 0
  · rw [h0]; omega
  · have hlt1 : 4 * (2 ^ (C + 1) * (evalCoeffs xs (zeroCoeff e.coeffs bMax) 0).natAbs) ≤
        4 * (maxS * 2 ^ xs aMax) := by
      exact Nat.mul_le_mul_left 4 (Nat.le_trans hmul (Nat.mul_le_mul_right _ hS))
    have hlt2 : 4 * maxS < 2 ^ (C + 1) := by omega
    have hlt3 : 4 * (maxS * 2 ^ xs aMax) < 2 ^ (C + 1) * 2 ^ xs aMax := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hlt2 hpos
    have hlt4 : 2 ^ (C + 1) * (4 * (evalCoeffs xs (zeroCoeff e.coeffs bMax) 0).natAbs) <
        2 ^ (C + 1) * 2 ^ xs aMax := by
      have : 2 ^ (C + 1) * (4 * (evalCoeffs xs (zeroCoeff e.coeffs bMax) 0).natAbs) =
          4 * (2 ^ (C + 1) * (evalCoeffs xs (zeroCoeff e.coeffs bMax) 0).natAbs) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (C + 1)) 4, Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt4

/-! ## Correctness of `elimActiveIneqs` -/

theorem elimActiveIneqs_isQF (bMax aMax : Nat) (k : LinSys → SemForm)
    (hk : ∀ s, (k s).isQF = true) :
    ∀ activeIneqs freeIneqs congs,
      (elimActiveIneqs bMax aMax k activeIneqs freeIneqs congs).isQF = true
  | [], freeIneqs, congs => hk ⟨freeIneqs, congs⟩
  | e :: more, freeIneqs, congs => by
      unfold elimActiveIneqs
      dsimp only
      apply SemForm.isQF_orList
      intro φ hφ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
      · split
        · exact elimActiveIneqs_isQF bMax aMax k hk more _ _
        · rfl
      · split
        · exact elimActiveIneqs_isQF bMax aMax k hk more _ _
        · rfl
      · exact elimActiveIneqs_isQF bMax aMax k hk more _ _
      · apply SemForm.isQF_orList
        intro ψ hψ
        simp only [List.mem_map] at hψ
        rcases hψ with ⟨_, _, rfl⟩
        exact hk _
      · split
        · exact elimActiveIneqs_isQF bMax aMax k hk more _ _
        · rfl
      · apply SemForm.isQF_orList
        intro ψ hψ
        simp only [List.mem_map] at hψ
        rcases hψ with ⟨_, _, rfl⟩
        exact hk _

theorem elimActiveIneqs_iff (bMax aMax maxS : Nat) (restExps : List (Nat × Nat))
    (k : LinSys → SemForm) (ρ : Nat → Int)
    (hk : ∀ s : LinSys, (k s).eval ρ ↔ ∃ xs : Nat → Nat, (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) ∧ s.eval xs ρ)
    (hne_ba : bMax ≠ aMax)
    (hno_b1 : ∀ p ∈ restExps, p.1 ≠ bMax)
    (hno_b2 : ∀ p ∈ restExps, p.2 ≠ bMax) :
    ∀ (activeIneqs freeIneqs : List LinExpr) (congs : List LinCong),
      (∀ e ∈ activeIneqs, e.coeff bMax ≠ 0) →
      (∀ e ∈ activeIneqs, sumAbsExcept bMax e.coeffs 0 ≤ maxS) →
      (∀ e ∈ activeIneqs, ∀ i, i ≠ bMax → e.coeff i ≠ 0 → inExps i ((bMax, aMax) :: restExps) = true) →
      (∀ e ∈ freeIneqs, e.coeff bMax = 0) →
      (∀ c ∈ congs, c.expr.coeff bMax = 0) →
      (∀ xs : Nat → Nat, (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) →
        (∀ e ∈ freeIneqs, 0 ≤ e.eval xs ρ) →
        2 * (natLog2 (4 * maxS + 1) + 3) + 4 ≤ xs aMax ∧
        ∀ p ∈ restExps, xs p.2 + (natLog2 (4 * maxS + 1) + 3) + 1 ≤ xs aMax) →
      ((elimActiveIneqs bMax aMax k activeIneqs freeIneqs congs).eval ρ ↔
       ∃ xs : Nat → Nat,
         xs bMax = 2 ^ xs aMax ∧
         (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) ∧
         (∀ e ∈ activeIneqs, 0 ≤ e.eval xs ρ) ∧
         (∀ e ∈ freeIneqs, 0 ≤ e.eval xs ρ) ∧
         (∀ c ∈ congs, c.eval xs ρ)) := by
  intro activeIneqs
  induction activeIneqs with
  | nil =>
      intro freeIneqs congs _ _ _ hfree0 hcong0 _
      simp only [elimActiveIneqs, hk]
      constructor
      · rintro ⟨xs, hrest, hfi, hco⟩
        let xs' := updNat xs bMax (2 ^ xs aMax)
        have hagree_exps : ∀ p ∈ restExps, xs' p.1 = 2 ^ xs' p.2 := by
          intro p hp
          simp only [xs', updNat, hno_b1 p hp, hno_b2 p hp, ↓reduceIte]
          exact hrest p hp
        have hagree_expr : ∀ e : LinExpr, e.coeff bMax = 0 → e.eval xs' ρ = e.eval xs ρ := by
          intro e he0
          rw [e.eval_split xs' ρ bMax, e.eval_split xs ρ bMax, he0, Int.zero_mul, Int.zero_add,
              Int.zero_mul, Int.zero_add]
          exact e.eval_clearVar_upd xs ρ bMax (2 ^ xs aMax)
        refine ⟨xs', by simp [xs', updNat, hne_ba.symm], hagree_exps,
          fun _ h => absurd h List.not_mem_nil,
          fun e he => by rw [hagree_expr e (hfree0 e he)]; exact hfi e he,
          fun c hc => by
            have := hco c hc
            simp only [LinCong.eval, hagree_expr c.expr (hcong0 c hc)] at this ⊢
            exact this⟩
      · rintro ⟨xs, _, hrest, _, hfi, hco⟩
        exact ⟨xs, hrest, hfi, hco⟩
  | cons e more ih =>
      intro freeIneqs congs hact_ne hact_S hact_in hfree0 hcong0 hdom_hyp
      unfold elimActiveIneqs
      dsimp only
      let a := e.coeff bMax
      let T := e.param
      let C' := natLog2 (4 * a.natAbs + 4) + 3
      have hC'eq : C' = Nat.log2 (4 * a.natAbs + 4) + 3 := by simp [C', natLog2_eq]
      have ha_ne : a ≠ 0 := hact_ne e (List.mem_cons_self ..)
      have hC'_pos : 3 ≤ C' := by omega
      have hpowC'_gt : 4 * a.natAbs + 4 < 2 ^ (Nat.log2 (4 * a.natAbs + 4) + 1) :=
        lt_two_pow_log2_succ (4 * a.natAbs + 4)
      have hpowC'_bound : 4 * (a.natAbs + 1) < 2 ^ C' := by
        have h1 : 2 ^ C' = 4 * 2 ^ (Nat.log2 (4 * a.natAbs + 4) + 1) := by
          have : C' = (Nat.log2 (4 * a.natAbs + 4) + 1) + 2 := by omega
          rw [this, Nat.pow_add]; omega
        omega
      -- Helper: for any `xs` satisfying `restExps`, `xs bMax = 2 ^ xs aMax`, and `freeIneqs`:
      -- `e.eval xs ρ = a * 2^(xs aMax) + R + T.eval ρ` with `4 * |R| < 2^(xs aMax)`.
      have hdom_e : ∀ xs : Nat → Nat,
          (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) →
          (∀ e' ∈ freeIneqs, 0 ≤ e'.eval xs ρ) →
          4 * ((e.clearVar bMax).eval xs ρ - T.eval ρ).natAbs < 2 ^ xs aMax := by
        intro xs hrest hfi
        have ⟨hdom1, hsep1⟩ := hdom_hyp xs hrest hfi
        exact dom_bound xs ρ bMax aMax maxS restExps e hrest hno_b1
          (hact_in e (List.mem_cons_self ..)) (hact_S e (List.mem_cons_self ..)) hdom1 hsep1
      -- Helper: `ih` applies when we prepend `bMax`-free inequalities to `freeIneqs`.
      have hih_ext : ∀ (extra : List LinExpr), (∀ x ∈ extra, x.coeff bMax = 0) →
          ((elimActiveIneqs bMax aMax k more (extra ++ freeIneqs) congs).eval ρ ↔
           ∃ xs : Nat → Nat,
             xs bMax = 2 ^ xs aMax ∧
             (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) ∧
             (∀ e' ∈ more, 0 ≤ e'.eval xs ρ) ∧
             (∀ e' ∈ extra, 0 ≤ e'.eval xs ρ) ∧
             (∀ e' ∈ freeIneqs, 0 ≤ e'.eval xs ρ) ∧
             (∀ c ∈ congs, c.eval xs ρ)) := by
        intro extra hextra0
        have h := ih (extra ++ freeIneqs) congs
          (fun x hx => hact_ne x (List.mem_cons_of_mem _ hx))
          (fun x hx => hact_S x (List.mem_cons_of_mem _ hx))
          (fun x hx => hact_in x (List.mem_cons_of_mem _ hx))
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hextra0 x h1
            · exact hfree0 x h2)
          hcong0
          (fun xs hrest hfi => hdom_hyp xs hrest (fun x hx => hfi x (List.mem_append_right _ hx)))
        rw [h]
        constructor
        · rintro ⟨xs, hb, hrest, hmore, hfi, hco⟩
          exact ⟨xs, hb, hrest, hmore,
            fun x hx => hfi x (List.mem_append_left _ hx),
            fun x hx => hfi x (List.mem_append_right _ hx), hco⟩
        · rintro ⟨xs, hb, hrest, hmore, hex, hfi, hco⟩
          exact ⟨xs, hb, hrest, hmore, fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hex x h1
            · exact hfi x h2, hco⟩
      have hparam0 : ∀ t : SemTerm, (LinExpr.ofParam t).coeff bMax = 0 := fun _ => rfl
      have hvar_a0 : (LinExpr.ofVar aMax).coeff bMax = 0 := LinExpr.coeff_ofVar_ne aMax bMax hne_ba
      -- Helper for mid-branch substitution: `k ⟨tGuard :: sExpr :: (aMax = s) :: substAll (e :: more) ++ freeIneqs, congs⟩`.
      have hmid_iff : ∀ (tGuard : LinExpr) (s : SemTerm),
          tGuard.coeff bMax = 0 →
          ((k ⟨tGuard :: LinExpr.ofParam s ::
              (LinExpr.ofVar aMax).sub (LinExpr.ofParam s) ::
              (LinExpr.ofParam s).sub (LinExpr.ofVar aMax) ::
              ((e :: more).map (fun x => x.substVar bMax (LinExpr.ofParam (.exp s))) ++ freeIneqs), congs⟩).eval ρ ↔
          ∃ xs : Nat → Nat,
            xs bMax = 2 ^ xs aMax ∧
            (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) ∧
            0 ≤ tGuard.eval xs ρ ∧
            (xs aMax : Int) = s.eval ρ ∧
            (∀ e' ∈ e :: more, 0 ≤ e'.eval xs ρ) ∧
            (∀ e' ∈ freeIneqs, 0 ≤ e'.eval xs ρ) ∧
            (∀ c ∈ congs, c.eval xs ρ)) := by
        intro tGuard s ht0
        rw [hk]
        constructor
        · rintro ⟨xs, hrest, hfi, hco⟩
          have ht := hfi tGuard (List.mem_cons_self ..)
          have hs0 := hfi (LinExpr.ofParam s) (by simp)
          have ha1 := hfi ((LinExpr.ofVar aMax).sub (LinExpr.ofParam s)) (by simp)
          have ha2 := hfi ((LinExpr.ofParam s).sub (LinExpr.ofVar aMax)) (by simp)
          rw [LinExpr.eval_ofParam] at hs0
          rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam] at ha1 ha2
          have haeq : (xs aMax : Int) = s.eval ρ := by omega
          let xs' := updNat xs bMax (2 ^ xs aMax)
          have hagree_exps : ∀ p ∈ restExps, xs' p.1 = 2 ^ xs' p.2 := by
            intro p hp
            simp only [xs', updNat, hno_b1 p hp, hno_b2 p hp, ↓reduceIte]
            exact hrest p hp
          have hagree_expr : ∀ x : LinExpr, x.coeff bMax = 0 → x.eval xs' ρ = x.eval xs ρ := by
            intro x hx0
            rw [x.eval_split xs' ρ bMax, x.eval_split xs ρ bMax, hx0, Int.zero_mul, Int.zero_add,
                Int.zero_mul, Int.zero_add]
            exact x.eval_clearVar_upd xs ρ bMax (2 ^ xs aMax)
          have hxb : (xs' bMax : Int) = (LinExpr.ofParam (.exp s)).eval xs' ρ := by
            rw [LinExpr.eval_ofParam]
            simp only [xs', updNat, ↓reduceIte, SemTerm.eval, hs0]
            have hnat : (s.eval ρ).toNat = xs aMax := by omega
            rw [hnat]; simp
          refine ⟨xs', by simp [xs', updNat, hne_ba.symm], hagree_exps,
            by rw [hagree_expr tGuard ht0]; exact ht,
            by simp only [xs', updNat, hne_ba.symm, ↓reduceIte]; exact haeq,
            ?_,
            fun x hx => by rw [hagree_expr x (hfree0 x hx)]; exact hfi x (by simp [hx]),
            fun c hc => by
              have := hco c hc
              simp only [LinCong.eval, hagree_expr c.expr (hcong0 c hc)] at this ⊢
              exact this⟩
          intro x hx
          have hsub := hfi (x.substVar bMax (LinExpr.ofParam (.exp s)))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
          have hsub0 : (x.substVar bMax (LinExpr.ofParam (.exp s))).coeff bMax = 0 :=
            LinExpr.coeff_substVar_self x (LinExpr.ofParam (.exp s)) bMax rfl
          rw [← hagree_expr _ hsub0, LinExpr.eval_substVar xs' ρ x _ bMax hxb] at hsub
          exact hsub
        · rintro ⟨xs, hb, hrest, ht, haeq, hactive, hfi, hco⟩
          have hs0 : 0 ≤ s.eval ρ := by omega
          have hxb : (xs bMax : Int) = (LinExpr.ofParam (.exp s)).eval xs ρ := by
            rw [LinExpr.eval_ofParam]
            simp only [SemTerm.eval, hs0, ↓reduceIte, hb]
            have hnat : (s.eval ρ).toNat = xs aMax := by omega
            rw [hnat]; simp
          refine ⟨xs, hrest, ?_, hco⟩
          intro x hx
          simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
          rcases hx with rfl | rfl | rfl | rfl | ⟨x0, hx0, rfl⟩ | hx
          · exact ht
          · rw [LinExpr.eval_ofParam]; exact hs0
          · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam]; omega
          · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam]; omega
          · rw [LinExpr.eval_substVar xs ρ x0 _ bMax hxb]
            exact hactive x0 (List.mem_cons.mpr hx0)
          · exact hfi x hx
      rw [SemForm.eval_orList]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · -- Soundness: each of the 6 branches implies the target existential!
        rintro ⟨φ, hφ, hφev⟩
        rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
        · -- Branch 1: `T = 0`
          have hbr0 := hφev
          by_cases hapos : 0 < a
          · dsimp only [a] at hapos
            simp only [hapos, ↓reduceIte] at hbr0
            have h := (hih_ext [LinExpr.ofParam T, LinExpr.ofParam T.neg] (by simp [hparam0])).mp hbr0
            rcases h with ⟨xs, hb, hrest, hmore, hex, hfi, hco⟩
            have ht1 := hex (LinExpr.ofParam T) (by simp)
            have ht2 := hex (LinExpr.ofParam T.neg) (by simp)
            rw [LinExpr.eval_ofParam] at ht1 ht2; rw [SemTerm.eval_neg] at ht2
            have hT0 : T.eval ρ = 0 := by omega
            have hdom := hdom_e xs hrest hfi
            have heval : e.eval xs ρ = a * ((2 ^ xs aMax : Nat) : Int) + ((e.clearVar bMax).eval xs ρ - T.eval ρ) + T.eval ρ := by
              have hs := e.eval_split xs ρ bMax
              rw [hb] at hs; dsimp only [a]; omega
            have hage : ((2 ^ xs aMax : Nat) : Int) ≤ a * ((2 ^ xs aMax : Nat) : Int) := by
              have h1 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) (Int.natCast_nonneg (2 ^ xs aMax))
              simpa using h1
            refine ⟨xs, hb, hrest, ?_, hfi, hco⟩
            intro e' he'
            rcases he' with rfl | hrest'
            · omega
            · exact hmore e' hrest'
          · dsimp only [a] at hapos
            simp only [hapos, ↓reduceIte, SemForm.eval] at hbr0
        · -- Branch 2a: `T > 0` and `X_{aMax} ≥ lam T + C'`
          have hbrPosHi := hφev
          by_cases hapos : 0 < a
          · dsimp only [a] at hapos
            simp only [hapos, ↓reduceIte] at hbrPosHi
            have h := (hih_ext [LinExpr.ofParam (.add T (.const (-1))),
              (LinExpr.ofVar aMax).sub (LinExpr.ofParam (.add (SemTerm.lam T) (.const (C' : Int))))]
              (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact hparam0 _
                  · rw [LinExpr.sub, LinExpr.coeff_add, hvar_a0, LinExpr.neg, LinExpr.coeff_smul, hparam0]; simp)).mp hbrPosHi
            rcases h with ⟨xs, hb, hrest, hmore, hex, hfi, hco⟩
            have htpos := hex _ (List.mem_cons_self ..)
            have hge := hex _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [LinExpr.eval_ofParam] at htpos; simp only [SemTerm.eval] at htpos
            rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam] at hge
            simp only [SemTerm.eval, show 1 ≤ T.eval ρ by omega, ↓reduceIte] at hge
            have hdom := hdom_e xs hrest hfi
            have heval : e.eval xs ρ = a * ((2 ^ xs aMax : Nat) : Int) + ((e.clearVar bMax).eval xs ρ - T.eval ρ) + T.eval ρ := by
              have hs := e.eval_split xs ρ bMax
              rw [hb] at hs; dsimp only [a]; omega
            have hage : ((2 ^ xs aMax : Nat) : Int) ≤ a * ((2 ^ xs aMax : Nat) : Int) := by
              have h1 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) (Int.natCast_nonneg (2 ^ xs aMax))
              simpa using h1
            refine ⟨xs, hb, hrest, ?_, hfi, hco⟩
            intro e' he'
            rcases he' with rfl | hrest'
            · omega
            · exact hmore e' hrest'
          · dsimp only [a] at hapos
            simp only [hapos, ↓reduceIte, SemForm.eval] at hbrPosHi
        · -- Branch 2b: `T > 0` and `X_{aMax} + C' ≤ lam T`
          have hbrPosLo := hφev
          have h := (hih_ext [LinExpr.ofParam (.add T (.const (-1))),
            (LinExpr.ofParam (SemTerm.lam T)).sub ((LinExpr.ofVar aMax).add (LinExpr.ofConst (C' : Int)))]
            (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hparam0 _
                · rw [LinExpr.sub, LinExpr.coeff_add, hparam0, LinExpr.neg, LinExpr.coeff_smul,
                      LinExpr.coeff_add, hvar_a0]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt])).mp hbrPosLo
          rcases h with ⟨xs, hb, hrest, hmore, hex, hfi, hco⟩
          have htpos := hex _ (List.mem_cons_self ..)
          have hle := hex _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rw [LinExpr.eval_ofParam] at htpos; simp only [SemTerm.eval] at htpos
          rw [LinExpr.eval_sub, LinExpr.eval_ofParam, LinExpr.eval_add, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hle
          simp only [SemTerm.eval, show 1 ≤ T.eval ρ by omega, ↓reduceIte, natLog2_eq] at hle
          have hdom := hdom_e xs hrest hfi
          have hTbig : (a.natAbs + 1) * 2 ^ xs aMax < (T.eval ρ).toNat := by
            have h1 : 2 ^ (xs aMax + C') ≤ 2 ^ Nat.log2 (T.eval ρ).toNat :=
              Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
            have h2 : 2 ^ Nat.log2 (T.eval ρ).toNat ≤ (T.eval ρ).toNat := two_pow_log2_le (by omega)
            have h3 : (a.natAbs + 1) * 2 ^ xs aMax < 2 ^ C' * 2 ^ xs aMax :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.one_le_pow _ _ (by omega))
            rw [Nat.mul_comm (2 ^ C'), ← Nat.pow_add] at h3
            omega
          have hTbig_int : ((a.natAbs : Int) + 1) * ((2 ^ xs aMax : Nat) : Int) < T.eval ρ := by
            have h1 : (((a.natAbs + 1) * 2 ^ xs aMax : Nat) : Int) < ((T.eval ρ).toNat : Int) :=
              Int.ofNat_lt.mpr hTbig
            rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h1
            omega
          have habs_a' : -((a.natAbs : Int) * ((2 ^ xs aMax : Nat) : Int)) ≤ a * ((2 ^ xs aMax : Nat) : Int) := by
            have h1 := Int.mul_le_mul_of_nonneg_right (by omega : -(a.natAbs : Int) ≤ a) (Int.natCast_nonneg (2 ^ xs aMax))
            rwa [Int.neg_mul] at h1
          have heval' : e.eval xs ρ = a * ((2 ^ xs aMax : Nat) : Int) + ((e.clearVar bMax).eval xs ρ - T.eval ρ) + T.eval ρ := by
            have hs := e.eval_split xs ρ bMax
            rw [hb] at hs; dsimp only [a]; omega
          rw [Int.add_mul, Int.one_mul] at hTbig_int
          have hdom_int : ((4 * ((e.clearVar bMax).eval xs ρ - T.eval ρ).natAbs : Nat) : Int) < ((2 ^ xs aMax : Nat) : Int) :=
            Int.ofNat_lt.mpr hdom
          rw [Int.natCast_mul] at hdom_int
          refine ⟨xs, hb, hrest, ?_, hfi, hco⟩
          intro e' he'
          rcases he' with rfl | hrest'
          · omega
          · exact hmore e' hrest'
        · -- Branch 2c: `T > 0` and `X_{aMax} = lam T + δ`
          have hbrPosMid := hφev
          rw [SemForm.eval_orList] at hbrPosMid
          rcases hbrPosMid with ⟨φ, hφ, hφev'⟩
          simp only [List.mem_map, List.mem_range] at hφ
          rcases hφ with ⟨idx, _, rfl⟩
          have h := (hmid_iff _ _ (hparam0 _)).mp hφev'
          rcases h with ⟨xs, hb, hrest, _, _, hactive, hfi, hco⟩
          exact ⟨xs, hb, hrest, fun e' he' => hactive e' (List.mem_cons.mpr he'), hfi, hco⟩
        · -- Branch 3a: `T < 0` and `X_{aMax} ≥ lam (-T) + C'`
          have hbrNegHi := hφev
          by_cases hapos : 0 < a
          · dsimp only [a] at hapos
            simp only [hapos, ↓reduceIte] at hbrNegHi
            have h := (hih_ext [LinExpr.ofParam (.add T.neg (.const (-1))),
              (LinExpr.ofVar aMax).sub (LinExpr.ofParam (.add (SemTerm.lam T.neg) (.const (C' : Int))))]
              (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact hparam0 _
                  · rw [LinExpr.sub, LinExpr.coeff_add, hvar_a0, LinExpr.neg, LinExpr.coeff_smul, hparam0]; simp)).mp hbrNegHi
            rcases h with ⟨xs, hb, hrest, hmore, hex, hfi, hco⟩
            have htneg := hex _ (List.mem_cons_self ..)
            have hge := hex _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [LinExpr.eval_ofParam] at htneg; simp only [SemTerm.eval, SemTerm.eval_neg] at htneg
            rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam] at hge
            simp only [SemTerm.eval, SemTerm.eval_neg, show 1 ≤ -T.eval ρ by omega, ↓reduceIte, natLog2_eq] at hge
            have hdom := hdom_e xs hrest hfi
            have hTsmall : 4 * (-T.eval ρ).toNat < 2 ^ xs aMax := by
              have hlt := lt_two_pow_log2_succ (-T.eval ρ).toNat
              have hpow : 4 * 2 ^ (Nat.log2 (-T.eval ρ).toNat + 1) ≤ 2 ^ xs aMax := by
                have h1 : 4 * 2 ^ (Nat.log2 (-T.eval ρ).toNat + 1) = 2 ^ (Nat.log2 (-T.eval ρ).toNat + 3) := by
                  have h2 : Nat.log2 (-T.eval ρ).toNat + 3 = (Nat.log2 (-T.eval ρ).toNat + 1) + 2 := by omega
                  have h4 : 2 ^ 2 = 4 := rfl
                  rw [h2, Nat.pow_add 2 (Nat.log2 (-T.eval ρ).toNat + 1) 2, h4, Nat.mul_comm]
                rw [h1]
                exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
              omega
            have heval : e.eval xs ρ = a * ((2 ^ xs aMax : Nat) : Int) + ((e.clearVar bMax).eval xs ρ - T.eval ρ) + T.eval ρ := by
              have hs := e.eval_split xs ρ bMax
              rw [hb] at hs; dsimp only [a]; omega
            have hage : ((2 ^ xs aMax : Nat) : Int) ≤ a * ((2 ^ xs aMax : Nat) : Int) := by
              have h1 := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ a) (Int.natCast_nonneg (2 ^ xs aMax))
              simpa using h1
            refine ⟨xs, hb, hrest, ?_, hfi, hco⟩
            intro e' he'
            rcases he' with rfl | hrest'
            · omega
            · exact hmore e' hrest'
          · dsimp only [a] at hapos
            simp only [hapos, ↓reduceIte, SemForm.eval] at hbrNegHi
        · -- Branch 3c: `T < 0` and `X_{aMax} = lam (-T) + δ`
          have hbrNegMid := hφev
          rw [SemForm.eval_orList] at hbrNegMid
          rcases hbrNegMid with ⟨φ, hφ, hφev'⟩
          simp only [List.mem_map, List.mem_range] at hφ
          rcases hφ with ⟨idx, _, rfl⟩
          have h := (hmid_iff _ _ (hparam0 _)).mp hφev'
          rcases h with ⟨xs, hb, hrest, _, _, hactive, hfi, hco⟩
          exact ⟨xs, hb, hrest, fun e' he' => hactive e' (List.mem_cons.mpr he'), hfi, hco⟩
      · -- Completeness: given a witness `xs`, one of the 6 branches holds!
        rintro ⟨xs, hb, hrest, hactive', hfi, hco⟩
        have hactive : ∀ e' ∈ e :: more, 0 ≤ e'.eval xs ρ := fun e' he' => hactive' e' (List.mem_cons.mp he')
        have he_ev : 0 ≤ e.eval xs ρ := hactive e (List.mem_cons_self ..)
        have hmore : ∀ e' ∈ more, 0 ≤ e'.eval xs ρ := fun e' he' => hactive e' (List.mem_cons_of_mem _ he')
        have hdom := hdom_e xs hrest hfi
        have heval : e.eval xs ρ = a * ((2 ^ xs aMax : Nat) : Int) + ((e.clearVar bMax).eval xs ρ - T.eval ρ) + T.eval ρ := by
          have hs := e.eval_split xs ρ bMax
          rw [hb] at hs; dsimp only [a]; omega
        by_cases hT0 : T.eval ρ = 0
        · -- Must have `0 < a`!
          have hapos : 0 < a := by
            by_cases hlt : a ≤ -1
            · have hle : a * ((2 ^ xs aMax : Nat) : Int) ≤ -((2 ^ xs aMax : Nat) : Int) := by
                have h1 := Int.mul_le_mul_of_nonneg_right hlt (Int.natCast_nonneg (2 ^ xs aMax))
                simpa using h1
              omega
            · omega
          refine ⟨_, Or.inl rfl, ?_⟩
          dsimp only [a] at hapos
          simp only [hapos, ↓reduceIte]
          apply (hih_ext [LinExpr.ofParam T, LinExpr.ofParam T.neg] (by simp [hparam0])).mpr
          refine ⟨xs, hb, hrest, hmore, ?_, hfi, hco⟩
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [LinExpr.eval_ofParam]; omega
          · rw [LinExpr.eval_ofParam, SemTerm.eval_neg]; omega
        · by_cases hTpos : 1 ≤ T.eval ρ
          · -- `T > 0`: split on `xs aMax` vs `Nat.log2 (T.eval ρ).toNat ± C'`.
            let L := Nat.log2 (T.eval ρ).toNat
            by_cases hhi : L + C' ≤ xs aMax
            · -- `2^(xs aMax)` dominates `T`: must have `0 < a`!
              have hTsmall : 4 * (T.eval ρ).toNat < 2 ^ xs aMax := by
                have hlt := lt_two_pow_log2_succ (T.eval ρ).toNat
                have hpow : 4 * 2 ^ (L + 1) ≤ 2 ^ xs aMax := by
                  have h1 : 4 * 2 ^ (L + 1) = 2 ^ (L + 3) := by
                    have h2 : L + 3 = (L + 1) + 2 := by omega
                    have h4 : 2 ^ 2 = 4 := rfl
                    rw [h2, Nat.pow_add 2 (L + 1) 2, h4, Nat.mul_comm]
                  rw [h1]; exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
                dsimp only [L] at hpow; omega
              have hapos : 0 < a := by
                by_cases hlt : a ≤ -1
                · have hle : a * ((2 ^ xs aMax : Nat) : Int) ≤ -((2 ^ xs aMax : Nat) : Int) := by
                    have h1 := Int.mul_le_mul_of_nonneg_right hlt (Int.natCast_nonneg (2 ^ xs aMax))
                    simpa using h1
                  omega
                · omega
              refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
              dsimp only [a] at hapos
              simp only [hapos, ↓reduceIte]
              apply (hih_ext [LinExpr.ofParam (.add T (.const (-1))),
                (LinExpr.ofVar aMax).sub (LinExpr.ofParam (.add (SemTerm.lam T) (.const (C' : Int))))] (by
                intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hparam0 _
                · rw [LinExpr.sub, LinExpr.coeff_add, hvar_a0, LinExpr.neg, LinExpr.coeff_smul, hparam0]; simp)).mpr
              refine ⟨xs, hb, hrest, hmore, ?_, hfi, hco⟩
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · rw [LinExpr.eval_ofParam]; simp only [SemTerm.eval]; omega
              · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam]
                simp only [SemTerm.eval, hTpos, ↓reduceIte, natLog2_eq]; omega
            · by_cases hlo : xs aMax + C' ≤ L
              · refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
                apply (hih_ext [LinExpr.ofParam (.add T (.const (-1))),
                  (LinExpr.ofParam (SemTerm.lam T)).sub ((LinExpr.ofVar aMax).add (LinExpr.ofConst (C' : Int)))] (by
                  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact hparam0 _
                  · rw [LinExpr.sub, LinExpr.coeff_add, hparam0, LinExpr.neg, LinExpr.coeff_smul,
                        LinExpr.coeff_add, hvar_a0]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt])).mpr
                refine ⟨xs, hb, hrest, hmore, ?_, hfi, hco⟩
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · rw [LinExpr.eval_ofParam]; simp only [SemTerm.eval]; omega
                · rw [LinExpr.eval_sub, LinExpr.eval_ofParam, LinExpr.eval_add, LinExpr.eval_ofVar, LinExpr.eval_ofConst]
                  simp only [SemTerm.eval, hTpos, ↓reduceIte, natLog2_eq]; omega
              · -- Mid case: `L - (C' - 1) ≤ xs aMax ≤ L + (C' - 1)`
                refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
                rw [SemForm.eval_orList]
                let idx : Nat := xs aMax + (C' - 1) - L
                have hidx_lt : idx < 2 * C' - 1 := by dsimp only [idx, C']; omega
                refine ⟨_, List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, rfl⟩, ?_⟩
                apply (hmid_iff _ _ (hparam0 _)).mpr
                refine ⟨xs, hb, hrest, ?_, ?_, hactive, hfi, hco⟩
                · rw [LinExpr.eval_ofParam]; simp only [SemTerm.eval]; dsimp only [T] at hTpos; omega
                · simp only [SemTerm.eval]
                  have hLle : L ≤ xs aMax + (C' - 1) := by dsimp only [C'] at hlo ⊢; omega
                  dsimp only [a, T, L, C', idx] at hTpos hLle ⊢
                  simp only [hTpos, ↓reduceIte, natLog2_eq] at hLle ⊢; omega
          · -- `T < 0`: split on `xs aMax` vs `Nat.log2 (-T.eval ρ).toNat ± C'`.
            have hTneg : 1 ≤ -T.eval ρ := by omega
            let L := Nat.log2 (-T.eval ρ).toNat
            by_cases hhi : L + C' ≤ xs aMax
            · have hTsmall : 4 * (-T.eval ρ).toNat < 2 ^ xs aMax := by
                have hlt := lt_two_pow_log2_succ (-T.eval ρ).toNat
                have hpow : 4 * 2 ^ (L + 1) ≤ 2 ^ xs aMax := by
                  have h1 : 4 * 2 ^ (L + 1) = 2 ^ (L + 3) := by
                    have h2 : L + 3 = (L + 1) + 2 := by omega
                    have h4 : 2 ^ 2 = 4 := rfl
                    rw [h2, Nat.pow_add 2 (L + 1) 2, h4, Nat.mul_comm]
                  rw [h1]; exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
                dsimp only [L] at hpow; omega
              have hapos : 0 < a := by
                by_cases hlt : a ≤ -1
                · have hle : a * ((2 ^ xs aMax : Nat) : Int) ≤ -((2 ^ xs aMax : Nat) : Int) := by
                    have h1 := Int.mul_le_mul_of_nonneg_right hlt (Int.natCast_nonneg (2 ^ xs aMax))
                    simpa using h1
                  omega
                · omega
              refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
              dsimp only [a] at hapos
              simp only [hapos, ↓reduceIte]
              apply (hih_ext [LinExpr.ofParam (.add T.neg (.const (-1))),
                (LinExpr.ofVar aMax).sub (LinExpr.ofParam (.add (SemTerm.lam T.neg) (.const (C' : Int))))] (by
                intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hparam0 _
                · rw [LinExpr.sub, LinExpr.coeff_add, hvar_a0, LinExpr.neg, LinExpr.coeff_smul, hparam0]; simp)).mpr
              refine ⟨xs, hb, hrest, hmore, ?_, hfi, hco⟩
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · rw [LinExpr.eval_ofParam]; simp only [SemTerm.eval, SemTerm.eval_neg]; omega
              · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofParam]
                simp only [SemTerm.eval, SemTerm.eval_neg, hTneg, ↓reduceIte, natLog2_eq]; omega
            · by_cases hlo : xs aMax + C' ≤ L
              · -- Impossible! `T < 0` dominates and makes `e.eval xs ρ < 0`.
                have hTbig : (a.natAbs + 1) * 2 ^ xs aMax < (-T.eval ρ).toNat := by
                  have h1 : 2 ^ (xs aMax + C') ≤ 2 ^ L := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
                  have h2 : 2 ^ L ≤ (-T.eval ρ).toNat := two_pow_log2_le (by omega)
                  have h3 : (a.natAbs + 1) * 2 ^ xs aMax < 2 ^ C' * 2 ^ xs aMax :=
                    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.one_le_pow _ _ (by omega))
                  rw [Nat.mul_comm (2 ^ C'), ← Nat.pow_add] at h3
                  omega
                have habs_a : a * ((2 ^ xs aMax : Nat) : Int) ≤ (a.natAbs : Int) * ((2 ^ xs aMax : Nat) : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega : a ≤ (a.natAbs : Int)) (Int.natCast_nonneg (2 ^ xs aMax))
                have hTbig_int : ((a.natAbs : Int) + 1) * ((2 ^ xs aMax : Nat) : Int) < -T.eval ρ := by
                  have h1 : (((a.natAbs + 1) * 2 ^ xs aMax : Nat) : Int) < ((-T.eval ρ).toNat : Int) :=
                    Int.ofNat_lt.mpr hTbig
                  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h1
                  omega
                rw [Int.add_mul, Int.one_mul] at hTbig_int
                omega
              · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
                rw [SemForm.eval_orList]
                let idx : Nat := xs aMax + (C' - 1) - L
                have hidx_lt : idx < 2 * C' - 1 := by dsimp only [idx, C']; omega
                refine ⟨_, List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, rfl⟩, ?_⟩
                apply (hmid_iff _ _ (hparam0 _)).mpr
                refine ⟨xs, hb, hrest, ?_, ?_, hactive, hfi, hco⟩
                · rw [LinExpr.eval_ofParam]; simp only [SemTerm.eval, SemTerm.eval_neg]; dsimp only [T] at hTneg; omega
                · simp only [SemTerm.eval, SemTerm.eval_neg]
                  have hLle : L ≤ xs aMax + (C' - 1) := by dsimp only [C'] at hlo ⊢; omega
                  dsimp only [a, T, L, C', idx] at hTneg hLle ⊢
                  simp only [hTneg, ↓reduceIte, natLog2_eq] at hLle ⊢; omega

/-! ## Correctness of `elimBlock`, `elimEx`, `qe`, and `decideSem` -/

theorem elimBlock_isQF : ∀ (fuel : Nat) (exps : List (Nat × Nat)) (s : LinSys),
    (elimBlock fuel exps s).isQF = true
  | 0, _, s => by
      unfold elimBlock
      apply SemForm.isQF_orList
      intro φ hφ
      simp only [List.mem_map] at hφ
      rcases hφ with ⟨s1, _, rfl⟩
      exact s1.toSemForm_isQF
  | fuel + 1, exps, s => by
      unfold elimBlock
      dsimp only
      apply SemForm.isQF_orList
      intro φ hφ
      simp only [List.mem_map] at hφ
      rcases hφ with ⟨s1, _, rfl⟩
      cases exps with
      | nil => exact s1.toSemForm_isQF
      | cons hd tl =>
          dsimp only
          split
          · rfl
          · split
            · exact elimBlock_isQF fuel _ _
            · split
              · exact elimBlock_isQF fuel _ _
              · apply SemForm.isQF_orList
                intro ψ hψ
                simp only [List.mem_map] at hψ
                rcases hψ with ⟨⟨⟨bMax, aMax⟩, restExps⟩, _, rfl⟩
                dsimp only
                split
                · rfl
                · apply SemForm.isQF_orList
                  intro χ hχ
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
                  rcases hχ with rfl | rfl | rfl
                  · apply SemForm.isQF_orList
                    intro ζ hζ; simp only [List.mem_map] at hζ
                    rcases hζ with ⟨_, _, rfl⟩; exact elimBlock_isQF fuel _ _
                  · apply SemForm.isQF_orList
                    intro ζ hζ; simp only [List.mem_flatMap, List.mem_map] at hζ
                    rcases hζ with ⟨_, _, _, _, rfl⟩; exact elimBlock_isQF fuel _ _
                  · apply SemForm.isQF_orList
                    intro ζ hζ; simp only [List.mem_map] at hζ
                    rcases hζ with ⟨_, _, rfl⟩
                    exact elimActiveIneqs_isQF _ _ _ (fun _ => elimBlock_isQF fuel _ _) _ _ _

theorem elimBlock_iff (ρ : Nat → Int) :
    ∀ (fuel : Nat) (exps : List (Nat × Nat)) (s : LinSys),
      exps.length ≤ fuel →
      ((elimBlock fuel exps s).eval ρ ↔
       ∃ xs : Nat → Nat, (∀ p ∈ exps, xs p.1 = 2 ^ xs p.2) ∧ s.eval xs ρ)
  | 0, exps, s, hlen => by
      have hnil : exps = [] := by cases exps <;> simp_all
      subst hnil
      unfold elimBlock
      rw [SemForm.eval_orList, elimAllLinOnly_iff [] s ρ]
      constructor
      · rintro ⟨_, hmem, hev⟩
        rcases List.mem_map.mp hmem with ⟨s1, hs1, rfl⟩
        have h0 := elimAllLinOnly_coeff_zero [] s s1 hs1
        have ⟨xs, hxs⟩ := (s1.toSemForm_iff ρ (fun e he w => (h0 w rfl).1 e he) (fun c hc w => (h0 w rfl).2 c hc)).mp hev
        exact ⟨s1, hs1, xs, fun _ h => absurd h List.not_mem_nil, hxs⟩
      · rintro ⟨s1, hs1, xs, _, hxs⟩
        have h0 := elimAllLinOnly_coeff_zero [] s s1 hs1
        exact ⟨s1.toSemForm, List.mem_map.mpr ⟨s1, hs1, rfl⟩,
          (s1.toSemForm_iff ρ (fun e he w => (h0 w rfl).1 e he) (fun c hc w => (h0 w rfl).2 c hc)).mpr ⟨xs, hxs⟩⟩
  | fuel + 1, exps, s, hlen => by
      unfold elimBlock
      dsimp only
      rw [SemForm.eval_orList, elimAllLinOnly_iff exps s ρ]
      have hmap : ∀ (f : LinSys → SemForm),
          (∃ φ ∈ (elimAllLinOnly exps s).map f, φ.eval ρ) ↔
          (∃ s1 ∈ elimAllLinOnly exps s, (f s1).eval ρ) := fun f =>
        ⟨fun ⟨_, h, hev⟩ => by rcases List.mem_map.mp h with ⟨s1, hs1, rfl⟩; exact ⟨s1, hs1, hev⟩,
         fun ⟨s1, hs1, hev⟩ => ⟨f s1, List.mem_map.mpr ⟨s1, hs1, rfl⟩, hev⟩⟩
      rw [hmap]
      apply exists_congr
      intro s1
      constructor
      · -- Soundness for a fixed `s1 ∈ elimAllLinOnly exps s`
        rintro ⟨hs1, hev⟩
        refine ⟨hs1, ?_⟩
        have hzero_lin := elimAllLinOnly_coeff_zero exps s s1 hs1
        cases exps with
        | nil =>
            have ⟨xs, hxs⟩ := (s1.toSemForm_iff ρ (fun e he w => (hzero_lin w rfl).1 e he)
              (fun c hc w => (hzero_lin w rfl).2 c hc)).mp hev
            exact ⟨xs, fun _ h => absurd h List.not_mem_nil, hxs⟩
        | cons hd tl =>
            dsimp only at hev
            by_cases hself : hasSelfExp (hd :: tl) = true
            · simp only [hself, ↓reduceIte, SemForm.eval] at hev
            · simp only [hself, Bool.false_eq_true, ↓reduceIte] at hev
              let exps' := hd :: tl
              cases hdb : findDupBase exps' with
              | some res =>
                  rcases res with ⟨a1, a2, restExps⟩
                  rw [hdb] at hev
                  dsimp only at hev
                  have ⟨hrlen, hriff⟩ := findDupBase_spec exps' a1 a2 restExps hdb
                  have hrle : restExps.length ≤ fuel := by dsimp only [exps'] at hrlen; omega
                  have ⟨xs, hrest, hse⟩ := (elimBlock_iff ρ fuel restExps _ hrle).mp hev
                  have ha1 := hse.1 _ (List.mem_cons_self ..)
                  have ha2 := hse.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar] at ha1 ha2
                  have haeq : xs a1 = xs a2 := by omega
                  exact ⟨xs, (hriff xs).mpr ⟨hrest, haeq⟩,
                    ⟨fun e he => hse.1 e (by simp [he]), hse.2⟩⟩
              | none =>
                  rw [hdb] at hev
                  dsimp only at hev
                  cases hde : findDupExp exps' with
                  | some res =>
                      rcases res with ⟨b1, b2, restExps⟩
                      rw [hde] at hev
                      dsimp only at hev
                      have ⟨hrlen, hriff⟩ := findDupExp_spec exps' b1 b2 restExps hde
                      have hrle : restExps.length ≤ fuel := by dsimp only [exps'] at hrlen; omega
                      have ⟨xs, hrest, hse⟩ := (elimBlock_iff ρ fuel restExps _ hrle).mp hev
                      have hb1 := hse.1 _ (List.mem_cons_self ..)
                      have hb2 := hse.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                      rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar] at hb1 hb2
                      have hbeq : xs b1 = xs b2 := by omega
                      exact ⟨xs, (hriff xs).mpr ⟨hrest, hbeq⟩,
                        ⟨fun e he => hse.1 e (by simp [he]), hse.2⟩⟩
                  | none =>
                      rw [hde] at hev
                      dsimp only at hev
                      rw [SemForm.eval_orList] at hev
                      rcases hev with ⟨φ, hφ, hφev⟩
                      simp only [List.mem_map] at hφ
                      rcases hφ with ⟨⟨⟨bMax, aMax⟩, restExps⟩, hpick, rfl⟩
                      dsimp only at hφev
                      by_cases hb2 : restExps.any (fun p => p.2 == bMax) = true
                      · simp only [hb2, ↓reduceIte, SemForm.eval] at hφev
                      · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hφev
                        have ⟨hrlen, hriff⟩ := pickEach_spec exps' (bMax, aMax) restExps hpick
                        have hrle : restExps.length ≤ fuel := by dsimp only [exps'] at hrlen; omega
                        have hne_ba : bMax ≠ aMax := by
                          intro heq
                          have hmem : (bMax, aMax) ∈ exps' := (hriff (bMax, aMax)).mpr (Or.inl rfl)
                          have : hasSelfExp exps' = true :=
                            List.any_eq_true.mpr ⟨(bMax, aMax), hmem, by simp [heq]⟩
                          exact hself this
                        have hno_b1 : ∀ p ∈ restExps, p.1 ≠ bMax :=
                          pickEach_not_in_rest exps' hdb bMax aMax restExps hpick
                        have hno_b2 : ∀ p ∈ restExps, p.2 ≠ bMax := by
                          intro p hp heq
                          have : restExps.any (fun p => p.2 == bMax) = true :=
                            List.any_eq_true.mpr ⟨p, hp, by simp [heq]⟩
                          exact hb2 this
                        let s2 := s1.normalizeZeroMod
                        let maxIneqs := restExps.map fun (_, a) => (LinExpr.ofVar aMax).sub (LinExpr.ofVar a)
                        let s3 : LinSys := ⟨maxIneqs ++ s2.ineqs, s2.congs⟩
                        let maxS := maxList (s3.ineqs.map fun e => sumAbsExcept bMax e.coeffs 0)
                        let C := natLog2 (4 * maxS + 1) + 3
                        let maxV2 := maxList (s3.congs.map fun c => (splitTwo c.mod).1)
                        let x0 := Nat.max (2 * C + 4) maxV2
                        rw [SemForm.eval_orList] at hφev
                        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hφev
                        rcases hφev with hSmall | hClose | hSep
                        · -- Branch A: `X_{aMax} = c < x0`
                          rw [SemForm.eval_orList] at hSmall
                          rcases hSmall with ⟨ψ, hψ, hψev⟩
                          simp only [List.mem_map, List.mem_range] at hψ
                          rcases hψ with ⟨c, _, rfl⟩
                          have ⟨xs, hrest, hse⟩ := (elimBlock_iff ρ fuel restExps _ hrle).mp hψev
                          have hc1 := hse.1 _ (List.mem_cons_self ..)
                          have hc2 := hse.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                          rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hc1 hc2
                          have haeq : xs aMax = c := by omega
                          let xs' := updNat xs bMax (2 ^ c)
                          have hxs'_rest : ∀ p ∈ restExps, xs' p.1 = 2 ^ xs' p.2 := by
                            intro p hp
                            simp only [xs', updNat, hno_b1 p hp, hno_b2 p hp, ↓reduceIte]
                            exact hrest p hp
                          have hxs'_b : xs' bMax = 2 ^ xs' aMax := by
                            simp only [xs', updNat, ↓reduceIte, hne_ba.symm, haeq]
                          have hs3_sub : (s3.substVar bMax (LinExpr.ofConst ((2 ^ c : Nat) : Int))).eval xs ρ :=
                            ⟨fun e he => hse.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)), hse.2⟩
                          have hagree_sub : ∀ e : LinExpr,
                              (e.substVar bMax (LinExpr.ofConst ((2 ^ c : Nat) : Int))).eval xs' ρ =
                              (e.substVar bMax (LinExpr.ofConst ((2 ^ c : Nat) : Int))).eval xs ρ := by
                            intro e
                            have h0 : (e.substVar bMax (LinExpr.ofConst ((2 ^ c : Nat) : Int))).coeff bMax = 0 :=
                              LinExpr.coeff_substVar_self e _ bMax rfl
                            rw [LinExpr.eval_split xs' ρ _ bMax, LinExpr.eval_split xs ρ _ bMax, h0,
                                Int.zero_mul, Int.zero_add, Int.zero_mul, Int.zero_add]
                            exact LinExpr.eval_clearVar_upd xs ρ _ bMax (2 ^ c)
                          have hs3_sub' : (s3.substVar bMax (LinExpr.ofConst ((2 ^ c : Nat) : Int))).eval xs' ρ := by
                            refine ⟨?_, ?_⟩
                            · intro e he
                              simp only [LinSys.substVar, List.mem_map] at he
                              rcases he with ⟨e0, he0, rfl⟩
                              rw [hagree_sub e0]
                              exact hs3_sub.1 _ (List.mem_map.mpr ⟨e0, he0, rfl⟩)
                            · intro cg hcg
                              simp only [LinSys.substVar, List.mem_map] at hcg
                              rcases hcg with ⟨cg0, hcg0, rfl⟩
                              have h := hs3_sub.2 _ (List.mem_map.mpr ⟨cg0, hcg0, rfl⟩)
                              simp only [LinCong.eval, hagree_sub cg0.expr] at h ⊢
                              exact h
                          have hs3' : s3.eval xs' ρ := (LinSys.eval_substVar xs' ρ s3 bMax
                            (LinExpr.ofConst ((2 ^ c : Nat) : Int)) (by
                              rw [LinExpr.eval_ofConst]; simp [xs', updNat])).mp hs3_sub'
                          have hs1' : s1.eval xs' ρ := (LinSys.eval_normalizeZeroMod xs' ρ s1).mp
                            ⟨fun e he => hs3'.1 e (List.mem_append_right _ he), hs3'.2⟩
                          exact ⟨xs', fun q hq => by
                            rcases (hriff q).mp hq with rfl | hq'
                            · exact hxs'_b
                            · exact hxs'_rest q hq', hs1'⟩
                        · -- Branch B: `X_{aMax} - X_{a_i} = δ ≤ C`
                          rw [SemForm.eval_orList] at hClose
                          rcases hClose with ⟨ψ, hψ, hψev⟩
                          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hψ
                          rcases hψ with ⟨⟨bi, ai⟩, hbi, δ, _, rfl⟩
                          have ⟨xs, hrest, hse⟩ := (elimBlock_iff ρ fuel restExps _ hrle).mp hψev
                          have hd1 := hse.1 _ (List.mem_cons_self ..)
                          have hd2 := hse.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                          dsimp only at hd1 hd2
                          rw [LinExpr.eval_sub, LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hd1 hd2
                          have hdeq : xs aMax = xs ai + δ := by omega
                          have hbieq : xs bi = 2 ^ xs ai := hrest (bi, ai) hbi
                          let xs' := updNat xs bMax (2 ^ δ * xs bi)
                          have hxs'_rest : ∀ p ∈ restExps, xs' p.1 = 2 ^ xs' p.2 := by
                            intro p hp
                            simp only [xs', updNat, hno_b1 p hp, hno_b2 p hp, ↓reduceIte]
                            exact hrest p hp
                          have hxs'_b : xs' bMax = 2 ^ xs' aMax := by
                            simp only [xs', updNat, ↓reduceIte, hne_ba.symm, hdeq, hbieq, Nat.pow_add, Nat.mul_comm]
                          let repl := (LinExpr.ofVar bi).smul ((2 ^ δ : Nat) : Int)
                          have hrepl0 : repl.coeff bMax = 0 := by
                            rw [LinExpr.coeff_smul, LinExpr.coeff_ofVar_ne bi bMax (hno_b1 (bi, ai) hbi).symm]; simp
                          have hs3_sub : (s3.substVar bMax repl).eval xs ρ :=
                            ⟨fun e he => hse.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)), hse.2⟩
                          have hagree_sub : ∀ e : LinExpr,
                              (e.substVar bMax repl).eval xs' ρ = (e.substVar bMax repl).eval xs ρ := by
                            intro e
                            have h0 : (e.substVar bMax repl).coeff bMax = 0 :=
                              LinExpr.coeff_substVar_self e repl bMax hrepl0
                            rw [LinExpr.eval_split xs' ρ _ bMax, LinExpr.eval_split xs ρ _ bMax, h0,
                                Int.zero_mul, Int.zero_add, Int.zero_mul, Int.zero_add]
                            exact LinExpr.eval_clearVar_upd xs ρ _ bMax (2 ^ δ * xs bi)
                          have hs3_sub' : (s3.substVar bMax repl).eval xs' ρ := by
                            refine ⟨?_, ?_⟩
                            · intro e he
                              simp only [LinSys.substVar, List.mem_map] at he
                              rcases he with ⟨e0, he0, rfl⟩
                              rw [hagree_sub e0]
                              exact hs3_sub.1 _ (List.mem_map.mpr ⟨e0, he0, rfl⟩)
                            · intro cg hcg
                              simp only [LinSys.substVar, List.mem_map] at hcg
                              rcases hcg with ⟨cg0, hcg0, rfl⟩
                              have h := hs3_sub.2 _ (List.mem_map.mpr ⟨cg0, hcg0, rfl⟩)
                              simp only [LinCong.eval, hagree_sub cg0.expr] at h ⊢
                              exact h
                          have hs3' : s3.eval xs' ρ := (LinSys.eval_substVar xs' ρ s3 bMax repl (by
                            rw [LinExpr.eval_smul, LinExpr.eval_ofVar]
                            simp only [xs', updNat, ↓reduceIte, hno_b1 (bi, ai) hbi, Int.natCast_mul])).mp hs3_sub'
                          have hs1' : s1.eval xs' ρ := (LinSys.eval_normalizeZeroMod xs' ρ s1).mp
                            ⟨fun e he => hs3'.1 e (List.mem_append_right _ he), hs3'.2⟩
                          exact ⟨xs', fun q hq => by
                            rcases (hriff q).mp hq with rfl | hq'
                            · exact hxs'_b
                            · exact hxs'_rest q hq', hs1'⟩
                        · -- Branch C: separated (`X_{aMax} ≥ x0` and `X_{aMax} ≥ X_{a_i} + C + 1`)
                          let sepIneqs :=
                            (LinExpr.ofVar aMax).sub (LinExpr.ofConst (x0 : Int)) ::
                            restExps.map fun (_, ai) =>
                              ((LinExpr.ofVar aMax).sub (LinExpr.ofVar ai)).sub (LinExpr.ofConst ((C + 1 : Nat) : Int))
                          let s4 : LinSys := ⟨sepIneqs ++ s3.ineqs, s3.congs⟩
                          let activeCongs := s4.congs.filter fun c => c.expr.coeff bMax ≠ 0
                          let P := lcmList (activeCongs.map fun c => ord2Mod (splitTwo c.mod).2)
                          let freeIneqs := s4.ineqs.filter fun e => e.coeff bMax = 0
                          let activeIneqs := s4.ineqs.filter fun e => e.coeff bMax ≠ 0
                          rw [SemForm.eval_orList] at hSep
                          rcases hSep with ⟨ψ, hψ, hψev⟩
                          simp only [List.mem_map, List.mem_range] at hψ
                          rcases hψ with ⟨r, hrP, rfl⟩
                          have hsep_in_free : ∀ e ∈ sepIneqs, e ∈ freeIneqs := by
                            intro e he
                            apply List.mem_filter.mpr
                            refine ⟨List.mem_append_left _ he, ?_⟩
                            simp only [decide_eq_true_eq]
                            simp only [sepIneqs, List.mem_cons, List.mem_map] at he
                            rcases he with rfl | ⟨⟨_, ai⟩, hai, rfl⟩
                            · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.coeff_ofVar_ne aMax bMax hne_ba,
                                  LinExpr.neg, LinExpr.coeff_smul]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
                            · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.sub, LinExpr.coeff_add,
                                  LinExpr.coeff_ofVar_ne aMax bMax hne_ba, LinExpr.neg, LinExpr.coeff_smul,
                                  LinExpr.coeff_ofVar_ne ai bMax (hno_b2 _ hai).symm,
                                  LinExpr.neg, LinExpr.coeff_smul]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
                          have hact_in_s3 : ∀ e ∈ activeIneqs, e ∈ s3.ineqs := by
                            intro e he
                            have h1 := List.mem_filter.mp he
                            rcases List.mem_append.mp h1.1 with hsep | hs3m
                            · have h0 := (List.mem_filter.mp (hsep_in_free e hsep)).2
                              simp only [decide_eq_true_eq] at h0
                              have hne := h1.2; simp only [ne_eq, decide_eq_true_eq] at hne
                              exact absurd h0 hne
                            · exact hs3m
                          have hs3_in_exps : ∀ e ∈ s3.ineqs, ∀ i, i ≠ bMax → e.coeff i ≠ 0 →
                              inExps i ((bMax, aMax) :: restExps) = true := by
                            intro e he i hi hne
                            have hin_exps : inExps i exps' = true := by
                              cases h : inExps i exps'
                              · exfalso
                                simp only [s3, List.mem_append, maxIneqs, List.mem_map] at he
                                rcases he with ⟨⟨bi, ai⟩, hai, rfl⟩ | hs2m
                                · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.neg, LinExpr.coeff_smul] at hne
                                  by_cases hia : i = aMax
                                  · subst hia
                                    have : inExps i exps' = true := List.any_eq_true.mpr
                                      ⟨(bMax, i), (hriff (bMax, i)).mpr (Or.inl rfl), by simp⟩
                                    rw [this] at h; cases h
                                  · by_cases hiai : i = ai
                                    · subst hiai
                                      have : inExps i exps' = true := List.any_eq_true.mpr
                                        ⟨(bi, i), (hriff (bi, i)).mpr (Or.inr hai), by simp⟩
                                      rw [this] at h; cases h
                                    · rw [LinExpr.coeff_ofVar_ne aMax i hia,
                                          LinExpr.coeff_ofVar_ne ai i hiai] at hne
                                      simp at hne
                                · simp only [s2, LinSys.normalizeZeroMod, List.mem_append, List.mem_map, List.mem_filterMap] at hs2m
                                  rcases hs2m with (hs1m | ⟨c, hcm, hce⟩) | ⟨e0, ⟨c, hcm, hce⟩, rfl⟩
                                  · exact hne ((hzero_lin i h).1 e hs1m)
                                  · split at hce
                                    · cases hce; exact hne ((hzero_lin i h).2 c hcm)
                                    · cases hce
                                  · split at hce
                                    · cases hce
                                      rw [LinExpr.neg, LinExpr.coeff_smul, (hzero_lin i h).2 c hcm] at hne
                                      simp at hne
                                    · cases hce
                              · rfl
                            unfold inExps at hin_exps ⊢
                            rw [List.any_eq_true] at hin_exps ⊢
                            rcases hin_exps with ⟨q, hq, hqb⟩
                            exact ⟨q, by simp only [List.mem_cons]; exact (hriff q).mp hq, hqb⟩
                          have hdom_hyp : ∀ xs : Nat → Nat, (∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2) →
                              (∀ e ∈ freeIneqs, 0 ≤ e.eval xs ρ) →
                              2 * C + 4 ≤ xs aMax ∧ ∀ p ∈ restExps, xs p.2 + C + 1 ≤ xs aMax := by
                            intro xs _ hfi
                            have hx0 := hfi _ (hsep_in_free _ (List.mem_cons_self ..))
                            rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hx0
                            have hle_x0 : 2 * C + 4 ≤ x0 := Nat.le_max_left _ _
                            refine ⟨by omega, fun p hp => ?_⟩
                            have hpi := hfi _ (hsep_in_free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
                            rw [LinExpr.eval_sub, LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hpi
                            omega
                          have hcleared0 : ∀ c ∈ (⟨P, (LinExpr.ofVar aMax).sub (LinExpr.ofConst (r : Int))⟩ : LinCong) ::
                              s4.congs.map (fun c => if c.expr.coeff bMax = 0 then c else
                                ⟨c.mod, c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % ord2Mod (splitTwo c.mod).2) : Int))⟩),
                              c.expr.coeff bMax = 0 := by
                            intro c hc
                            simp only [List.mem_cons, List.mem_map] at hc
                            rcases hc with rfl | ⟨c0, _, rfl⟩
                            · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.coeff_ofVar_ne aMax bMax hne_ba,
                                  LinExpr.neg, LinExpr.coeff_smul]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
                            · split
                              · assumption
                              · exact LinExpr.coeff_substVar_self c0.expr _ bMax rfl
                          have hiff_act := elimActiveIneqs_iff bMax aMax maxS restExps (elimBlock fuel restExps) ρ
                            (fun s' => elimBlock_iff ρ fuel restExps s' hrle)
                            hne_ba hno_b1 hno_b2 activeIneqs freeIneqs _
                            (fun e he => by have := (List.mem_filter.mp he).2; simpa using this)
                            (fun e he => le_maxList _ _ (List.mem_map.mpr ⟨e, hact_in_s3 e he, rfl⟩))
                            (fun e he => hs3_in_exps e (hact_in_s3 e he))
                            (fun e he => by have := (List.mem_filter.mp he).2; simpa using this)
                            hcleared0 hdom_hyp
                          have ⟨xs, hb, hrest, hact, hfi, hco⟩ := hiff_act.mp hψev
                          have hPpos : 1 ≤ P := lcmList_pos _
                          have hmodP : (P : Int) ∣ ((xs aMax : Int) - (r : Int)) := by
                            have h := hco _ (List.mem_cons_self ..)
                            simp only [LinCong.eval, show P ≠ 0 by omega, ↓reduceIte,
                              LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at h
                            exact h
                          have hs4_ineqs : ∀ e ∈ s4.ineqs, 0 ≤ e.eval xs ρ := by
                            intro e he
                            by_cases h0 : e.coeff bMax = 0
                            · exact hfi e (List.mem_filter.mpr ⟨he, by simp [h0]⟩)
                            · exact hact e (List.mem_filter.mpr ⟨he, by simp [h0]⟩)
                          have hs4_congs : ∀ c ∈ s4.congs, c.eval xs ρ := by
                            intro c hc
                            have hmodne : c.mod ≠ 0 := by
                              have := (List.mem_filter.mp hc).2; simpa using this
                            have hcl := hco _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
                            by_cases h0 : c.expr.coeff bMax = 0
                            · simp only [h0, ↓reduceIte] at hcl; exact hcl
                            · simp only [h0, ↓reduceIte, LinCong.eval, hmodne] at hcl ⊢
                              have hv2 : (splitTwo c.mod).1 ≤ xs aMax := by
                                have hx0 := hs4_ineqs _ (List.mem_append_left _ (List.mem_cons_self ..))
                                rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hx0
                                have hle : (splitTwo c.mod).1 ≤ maxV2 :=
                                  le_maxList _ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
                                have hle2 : maxV2 ≤ x0 := Nat.le_max_right _ _
                                omega
                              let p := ord2Mod (splitTwo c.mod).2
                              have hp_pos : 1 ≤ p := ord2Mod_pos _
                              have hp_dvd_P : p ∣ P :=
                                dvd_lcmList _ p (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [h0]⟩, rfl⟩) (by omega)
                              have hmodp : (p : Int) ∣ ((xs aMax : Int) - (r : Int)) :=
                                Int.dvd_trans (Int.ofNat_dvd.mpr hp_dvd_P) hmodP
                              have hmodp_nat : xs aMax % p = r % p := by
                                have h1 : (xs aMax : Int) % (p : Int) = (r : Int) % (p : Int) := by
                                  rcases hmodp with ⟨q, hq⟩
                                  have heq : (xs aMax : Int) = (r : Int) + (p : Int) * q := by omega
                                  rw [heq, Int.add_mul_emod_self_left]
                                rw [← Int.natCast_emod, ← Int.natCast_emod] at h1
                                exact Int.ofNat.inj h1
                              have hpow_cls : 2 ^ xs aMax % c.mod = twoPowModClass c.mod (r % p) := by
                                rw [← hmodp_nat]
                                exact two_pow_mod_eq_class c.mod (by omega) (xs aMax) hv2
                              have hdiff : (c.mod : Int) ∣ ((xs bMax : Int) - (twoPowModClass c.mod (r % p) : Int)) := by
                                rw [hb, ← hpow_cls]
                                have hdiv := Int.emod_add_mul_ediv ((2 ^ xs aMax : Nat) : Int) (c.mod : Int)
                                refine ⟨((2 ^ xs aMax : Nat) : Int) / (c.mod : Int), ?_⟩
                                rw [Int.natCast_emod]; omega
                              have hsub_eq : c.expr.eval xs ρ - (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ =
                                  c.expr.coeff bMax * ((xs bMax : Int) - (twoPowModClass c.mod (r % p) : Int)) := by
                                unfold LinExpr.substVar
                                simp only [h0, ↓reduceIte, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_ofConst]
                                rw [c.expr.eval_split xs ρ bMax, Int.mul_sub]; omega
                              have hdvd_diff : (c.mod : Int) ∣ (c.expr.eval xs ρ - (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ) := by
                                rw [hsub_eq]; exact Int.dvd_mul_of_dvd_right hdiff
                              have hadd := Int.dvd_add hcl hdvd_diff
                              have heq : (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ +
                                  (c.expr.eval xs ρ - (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ) =
                                  c.expr.eval xs ρ := by omega
                              rwa [heq] at hadd
                          have hs1' : s1.eval xs ρ := (LinSys.eval_normalizeZeroMod xs ρ s1).mp
                            ⟨fun e he => hs4_ineqs e (List.mem_append_right _ (List.mem_append_right _ he)), hs4_congs⟩
                          exact ⟨xs, fun q hq => by
                            rcases (hriff q).mp hq with rfl | hq'
                            · exact hb
                            · exact hrest q hq', hs1'⟩
      · -- Completeness for a fixed `s1 ∈ elimAllLinOnly exps s`
        rintro ⟨hs1, xs, hexp, hs1_ev⟩
        refine ⟨hs1, ?_⟩
        have hzero_lin := elimAllLinOnly_coeff_zero exps s s1 hs1
        cases exps with
        | nil =>
            exact (s1.toSemForm_iff ρ (fun e he w => (hzero_lin w rfl).1 e he)
              (fun c hc w => (hzero_lin w rfl).2 c hc)).mpr ⟨xs, hs1_ev⟩
        | cons hd tl =>
            dsimp only
            have hself : hasSelfExp (hd :: tl) = false := by
              cases h : hasSelfExp (hd :: tl)
              · rfl
              · exfalso
                rcases List.any_eq_true.mp h with ⟨p, hp, hpeq⟩
                simp only [beq_iff_eq] at hpeq
                have h1 := hexp p hp
                rw [hpeq] at h1
                have hlt : xs p.2 < 2 ^ xs p.2 := Nat.lt_two_pow_self
                omega
            simp only [hself, Bool.false_eq_true, ↓reduceIte]
            let exps' := hd :: tl
            cases hdb : findDupBase exps' with
            | some res =>
                rcases res with ⟨a1, a2, restExps⟩
                dsimp only
                have ⟨hrlen, hriff⟩ := findDupBase_spec exps' a1 a2 restExps hdb
                have hrle : restExps.length ≤ fuel := by dsimp only [exps'] at hrlen; omega
                have ⟨hrest, haeq⟩ := (hriff xs).mp hexp
                apply (elimBlock_iff ρ fuel restExps _ hrle).mpr
                refine ⟨xs, hrest, ?_, hs1_ev.2⟩
                intro e he
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with (rfl | rfl) | he'
                · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar]; omega
                · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar]; omega
                · exact hs1_ev.1 e he'
            | none =>
                dsimp only
                cases hde : findDupExp exps' with
                | some res =>
                    rcases res with ⟨b1, b2, restExps⟩
                    dsimp only
                    have ⟨hrlen, hriff⟩ := findDupExp_spec exps' b1 b2 restExps hde
                    have hrle : restExps.length ≤ fuel := by dsimp only [exps'] at hrlen; omega
                    have ⟨hrest, hbeq⟩ := (hriff xs).mp hexp
                    apply (elimBlock_iff ρ fuel restExps _ hrle).mpr
                    refine ⟨xs, hrest, ?_, hs1_ev.2⟩
                    intro e he
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with (rfl | rfl) | he'
                    · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar]; omega
                    · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar]; omega
                    · exact hs1_ev.1 e he'
                | none =>
                    dsimp only
                    rw [SemForm.eval_orList]
                    rcases pickEach_ex_max exps' (by simp [exps']) xs with ⟨⟨bMax, aMax⟩, restExps, hpick, hmax⟩
                    dsimp only at hmax
                    have ⟨hrlen, hriff⟩ := pickEach_spec exps' (bMax, aMax) restExps hpick
                    have hrle : restExps.length ≤ fuel := by dsimp only [exps'] at hrlen; omega
                    have hb : xs bMax = 2 ^ xs aMax := hexp (bMax, aMax) ((hriff _).mpr (Or.inl rfl))
                    have hrest : ∀ p ∈ restExps, xs p.1 = 2 ^ xs p.2 :=
                      fun p hp => hexp p ((hriff p).mpr (Or.inr hp))
                    have hb2 : restExps.any (fun p => p.2 == bMax) = false := by
                      cases h : restExps.any (fun p => p.2 == bMax)
                      · rfl
                      · exfalso
                        rcases List.any_eq_true.mp h with ⟨p, hp, hpeq⟩
                        simp only [beq_iff_eq] at hpeq
                        have hle := hmax p hp
                        rw [hpeq, hb] at hle
                        have hlt : xs aMax < 2 ^ xs aMax := Nat.lt_two_pow_self
                        omega
                    refine ⟨_, List.mem_map.mpr ⟨((bMax, aMax), restExps), hpick, rfl⟩, ?_⟩
                    dsimp only
                    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
                    let s2 := s1.normalizeZeroMod
                    let maxIneqs := restExps.map fun (_, a) => (LinExpr.ofVar aMax).sub (LinExpr.ofVar a)
                    let s3 : LinSys := ⟨maxIneqs ++ s2.ineqs, s2.congs⟩
                    let maxS := maxList (s3.ineqs.map fun e => sumAbsExcept bMax e.coeffs 0)
                    let C := natLog2 (4 * maxS + 1) + 3
                    let maxV2 := maxList (s3.congs.map fun c => (splitTwo c.mod).1)
                    let x0 := Nat.max (2 * C + 4) maxV2
                    have hs2_ev : s2.eval xs ρ := (LinSys.eval_normalizeZeroMod xs ρ s1).mpr hs1_ev
                    have hs3_ev : s3.eval xs ρ := by
                      refine ⟨?_, hs2_ev.2⟩
                      intro e he
                      rcases List.mem_append.mp he with hm | hs2m
                      · simp only [maxIneqs, List.mem_map] at hm
                        rcases hm with ⟨p, hp, rfl⟩
                        rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar]
                        have := hmax p hp; omega
                      · exact hs2_ev.1 e hs2m
                    rw [SemForm.eval_orList]
                    simp only [List.mem_cons, List.not_mem_nil, or_false]
                    by_cases hsmall : xs aMax < x0
                    · -- Branch A
                      refine ⟨_, Or.inl rfl, ?_⟩
                      rw [SemForm.eval_orList]
                      refine ⟨_, List.mem_map.mpr ⟨xs aMax, List.mem_range.mpr hsmall, rfl⟩, ?_⟩
                      apply (elimBlock_iff ρ fuel restExps _ hrle).mpr
                      have hs3_sub : (s3.substVar bMax (LinExpr.ofConst ((2 ^ xs aMax : Nat) : Int))).eval xs ρ :=
                        (LinSys.eval_substVar xs ρ s3 bMax _ (by rw [LinExpr.eval_ofConst, hb])).mpr hs3_ev
                      refine ⟨xs, hrest, ?_, hs3_sub.2⟩
                      intro e he
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with (rfl | rfl) | he'
                      · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst]; omega
                      · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst]; omega
                      · exact hs3_sub.1 e he'
                    · by_cases hclose : ∃ p ∈ restExps, xs aMax - xs p.2 ≤ C
                      · -- Branch B
                        refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
                        rcases hclose with ⟨⟨bi, ai⟩, hbi, hδle⟩
                        dsimp only at hδle
                        let δ := xs aMax - xs ai
                        have hδlt : δ < C + 1 := by dsimp only [δ, C, maxS, s3, maxIneqs, s2] at hδle ⊢; omega
                        rw [SemForm.eval_orList]
                        refine ⟨_, List.mem_flatMap.mpr ⟨(bi, ai), hbi,
                          List.mem_map.mpr ⟨δ, List.mem_range.mpr hδlt, rfl⟩⟩, ?_⟩
                        apply (elimBlock_iff ρ fuel restExps _ hrle).mpr
                        have hle_ai : xs ai ≤ xs aMax := hmax (bi, ai) hbi
                        have hbieq : xs bi = 2 ^ xs ai := hrest (bi, ai) hbi
                        have hrepl : (xs bMax : Int) = ((LinExpr.ofVar bi).smul ((2 ^ δ : Nat) : Int)).eval xs ρ := by
                          rw [LinExpr.eval_smul, LinExpr.eval_ofVar, hb, hbieq, ← Int.natCast_mul, ← Nat.pow_add]
                          congr 1; congr 1; omega
                        have hs3_sub := (LinSys.eval_substVar xs ρ s3 bMax _ hrepl).mpr hs3_ev
                        refine ⟨xs, hrest, ?_, hs3_sub.2⟩
                        intro e he
                        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with (rfl | rfl) | he'
                        · rw [LinExpr.eval_sub, LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar, LinExpr.eval_ofConst]; omega
                        · rw [LinExpr.eval_sub, LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar, LinExpr.eval_ofConst]; omega
                        · exact hs3_sub.1 e he'
                      · -- Branch C
                        refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
                        have hsep_all : ∀ p ∈ restExps, xs p.2 + C + 1 ≤ xs aMax := by
                          intro p hp
                          have hle := hmax p hp
                          have hnot : ¬ (xs aMax - xs p.2 ≤ C) := fun h => hclose ⟨p, hp, h⟩
                          omega
                        let sepIneqs :=
                          (LinExpr.ofVar aMax).sub (LinExpr.ofConst (x0 : Int)) ::
                          restExps.map fun (_, ai) =>
                            ((LinExpr.ofVar aMax).sub (LinExpr.ofVar ai)).sub (LinExpr.ofConst ((C + 1 : Nat) : Int))
                        let s4 : LinSys := ⟨sepIneqs ++ s3.ineqs, s3.congs⟩
                        let activeCongs := s4.congs.filter fun c => c.expr.coeff bMax ≠ 0
                        let P := lcmList (activeCongs.map fun c => ord2Mod (splitTwo c.mod).2)
                        let freeIneqs := s4.ineqs.filter fun e => e.coeff bMax = 0
                        let activeIneqs := s4.ineqs.filter fun e => e.coeff bMax ≠ 0
                        have hPpos : 1 ≤ P := lcmList_pos _
                        let r := xs aMax % P
                        have hrP : r < P := Nat.mod_lt (xs aMax) hPpos
                        have hne_ba : bMax ≠ aMax := by
                          intro heq
                          have hmem : (bMax, aMax) ∈ exps' := (hriff (bMax, aMax)).mpr (Or.inl rfl)
                          have : hasSelfExp exps' = true :=
                            List.any_eq_true.mpr ⟨(bMax, aMax), hmem, by simp [heq]⟩
                          rw [this] at hself; cases hself
                        have hno_b1 : ∀ p ∈ restExps, p.1 ≠ bMax :=
                          pickEach_not_in_rest exps' hdb bMax aMax restExps hpick
                        have hno_b2 : ∀ p ∈ restExps, p.2 ≠ bMax := by
                          intro p hp heq
                          have : restExps.any (fun p => p.2 == bMax) = true :=
                            List.any_eq_true.mpr ⟨p, hp, by simp [heq]⟩
                          rw [this] at hb2; cases hb2
                        rw [SemForm.eval_orList]
                        refine ⟨_, List.mem_map.mpr ⟨r, List.mem_range.mpr hrP, rfl⟩, ?_⟩
                        have hsep_in_free : ∀ e ∈ sepIneqs, e ∈ freeIneqs := by
                          intro e he
                          apply List.mem_filter.mpr
                          refine ⟨List.mem_append_left _ he, ?_⟩
                          simp only [decide_eq_true_eq]
                          simp only [sepIneqs, List.mem_cons, List.mem_map] at he
                          rcases he with rfl | ⟨⟨_, ai⟩, hai, rfl⟩
                          · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.coeff_ofVar_ne aMax bMax hne_ba,
                                LinExpr.neg, LinExpr.coeff_smul]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
                          · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.sub, LinExpr.coeff_add,
                                LinExpr.coeff_ofVar_ne aMax bMax hne_ba, LinExpr.neg, LinExpr.coeff_smul,
                                LinExpr.coeff_ofVar_ne ai bMax (hno_b2 _ hai).symm,
                                LinExpr.neg, LinExpr.coeff_smul]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
                        have hact_in_s3 : ∀ e ∈ activeIneqs, e ∈ s3.ineqs := by
                          intro e he
                          have h1 := List.mem_filter.mp he
                          rcases List.mem_append.mp h1.1 with hsep | hs3m
                          · have h0 := (List.mem_filter.mp (hsep_in_free e hsep)).2
                            simp only [decide_eq_true_eq] at h0
                            have hne := h1.2; simp only [ne_eq, decide_eq_true_eq] at hne
                            exact absurd h0 hne
                          · exact hs3m
                        have hs3_in_exps : ∀ e ∈ s3.ineqs, ∀ i, i ≠ bMax → e.coeff i ≠ 0 →
                            inExps i ((bMax, aMax) :: restExps) = true := by
                          intro e he i hi hne
                          have hin_exps : inExps i exps' = true := by
                            cases h : inExps i exps'
                            · exfalso
                              simp only [s3, List.mem_append, maxIneqs, List.mem_map] at he
                              rcases he with ⟨⟨bi, ai⟩, hai, rfl⟩ | hs2m
                              · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.neg, LinExpr.coeff_smul] at hne
                                by_cases hia : i = aMax
                                · subst hia
                                  have : inExps i exps' = true := List.any_eq_true.mpr
                                    ⟨(bMax, i), (hriff (bMax, i)).mpr (Or.inl rfl), by simp⟩
                                  rw [this] at h; cases h
                                · by_cases hiai : i = ai
                                  · subst hiai
                                    have : inExps i exps' = true := List.any_eq_true.mpr
                                      ⟨(bi, i), (hriff (bi, i)).mpr (Or.inr hai), by simp⟩
                                    rw [this] at h; cases h
                                  · rw [LinExpr.coeff_ofVar_ne aMax i hia,
                                        LinExpr.coeff_ofVar_ne ai i hiai] at hne
                                    simp at hne
                              · simp only [s2, LinSys.normalizeZeroMod, List.mem_append, List.mem_map, List.mem_filterMap] at hs2m
                                rcases hs2m with (hs1m | ⟨c, hcm, hce⟩) | ⟨e0, ⟨c, hcm, hce⟩, rfl⟩
                                · exact hne ((hzero_lin i h).1 e hs1m)
                                · split at hce
                                  · cases hce; exact hne ((hzero_lin i h).2 c hcm)
                                  · cases hce
                                · split at hce
                                  · cases hce
                                    rw [LinExpr.neg, LinExpr.coeff_smul, (hzero_lin i h).2 c hcm] at hne
                                    simp at hne
                                  · cases hce
                            · rfl
                          unfold inExps at hin_exps ⊢
                          rw [List.any_eq_true] at hin_exps ⊢
                          rcases hin_exps with ⟨q, hq, hqb⟩
                          exact ⟨q, by simp only [List.mem_cons]; exact (hriff q).mp hq, hqb⟩
                        have hdom_hyp : ∀ xs' : Nat → Nat, (∀ p ∈ restExps, xs' p.1 = 2 ^ xs' p.2) →
                            (∀ e ∈ freeIneqs, 0 ≤ e.eval xs' ρ) →
                            2 * C + 4 ≤ xs' aMax ∧ ∀ p ∈ restExps, xs' p.2 + C + 1 ≤ xs' aMax := by
                          intro xs' _ hfi
                          have hx0 := hfi _ (hsep_in_free _ (List.mem_cons_self ..))
                          rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hx0
                          have hle_x0 : 2 * C + 4 ≤ x0 := Nat.le_max_left _ _
                          refine ⟨by omega, fun p hp => ?_⟩
                          have hpi := hfi _ (hsep_in_free _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
                          rw [LinExpr.eval_sub, LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hpi
                          omega
                        have hcleared0 : ∀ c ∈ (⟨P, (LinExpr.ofVar aMax).sub (LinExpr.ofConst (r : Int))⟩ : LinCong) ::
                            s4.congs.map (fun c => if c.expr.coeff bMax = 0 then c else
                              ⟨c.mod, c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % ord2Mod (splitTwo c.mod).2) : Int))⟩),
                            c.expr.coeff bMax = 0 := by
                          intro c hc
                          simp only [List.mem_cons, List.mem_map] at hc
                          rcases hc with rfl | ⟨c0, _, rfl⟩
                          · rw [LinExpr.sub, LinExpr.coeff_add, LinExpr.coeff_ofVar_ne aMax bMax hne_ba,
                                LinExpr.neg, LinExpr.coeff_smul]; simp [LinExpr.ofConst, LinExpr.coeff, coeffAt]
                          · split
                            · assumption
                            · exact LinExpr.coeff_substVar_self c0.expr _ bMax rfl
                        have hiff_act := elimActiveIneqs_iff bMax aMax maxS restExps (elimBlock fuel restExps) ρ
                          (fun s' => elimBlock_iff ρ fuel restExps s' hrle)
                          hne_ba hno_b1 hno_b2 activeIneqs freeIneqs _
                          (fun e he => by have := (List.mem_filter.mp he).2; simpa using this)
                          (fun e he => le_maxList _ _ (List.mem_map.mpr ⟨e, hact_in_s3 e he, rfl⟩))
                          (fun e he => hs3_in_exps e (hact_in_s3 e he))
                          (fun e he => by have := (List.mem_filter.mp he).2; simpa using this)
                          hcleared0 hdom_hyp
                        apply hiff_act.mpr
                        have hs4_ineqs : ∀ e ∈ s4.ineqs, 0 ≤ e.eval xs ρ := by
                          intro e he
                          rcases List.mem_append.mp he with hsep | hs3m
                          · simp only [sepIneqs, List.mem_cons, List.mem_map] at hsep
                            rcases hsep with rfl | ⟨p, hp, rfl⟩
                            · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst]; omega
                            · rw [LinExpr.eval_sub, LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofVar, LinExpr.eval_ofConst]
                              have := hsep_all p hp; omega
                          · exact hs3_ev.1 e hs3m
                        refine ⟨xs, hb, hrest,
                          fun e he => hs4_ineqs e (List.mem_filter.mp he).1,
                          fun e he => hs4_ineqs e (List.mem_filter.mp he).1, ?_⟩
                        intro cg hcg
                        simp only [List.mem_cons, List.mem_map] at hcg
                        rcases hcg with rfl | ⟨c, hc, rfl⟩
                        · simp only [LinCong.eval, show P ≠ 0 by omega, ↓reduceIte,
                            LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_ofConst]
                          refine ⟨((xs aMax / P : Nat) : Int), ?_⟩
                          have hdiv := Nat.div_add_mod (xs aMax) P
                          dsimp only [r]; omega
                        · by_cases h0 : c.expr.coeff bMax = 0
                          · simp only [h0, ↓reduceIte]; exact hs3_ev.2 c hc
                          · have hmodne : c.mod ≠ 0 := by have := (List.mem_filter.mp hc).2; simpa using this
                            simp only [h0, ↓reduceIte, LinCong.eval, hmodne]
                            have hcev := hs3_ev.2 c hc
                            simp only [LinCong.eval, hmodne, ↓reduceIte] at hcev
                            have hv2 : (splitTwo c.mod).1 ≤ xs aMax := by
                              have hle : (splitTwo c.mod).1 ≤ maxV2 :=
                                le_maxList _ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
                              have hle2 : maxV2 ≤ x0 := Nat.le_max_right _ _
                              omega
                            let p := ord2Mod (splitTwo c.mod).2
                            have hp_pos : 1 ≤ p := ord2Mod_pos _
                            have hp_dvd_P : p ∣ P :=
                              dvd_lcmList _ p (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [h0]⟩, rfl⟩) (by omega)
                            have hmodp_nat : xs aMax % p = r % p := by
                              dsimp only [r]
                              exact (Nat.mod_mod_of_dvd (xs aMax) hp_dvd_P).symm
                            have hpow_cls : 2 ^ xs aMax % c.mod = twoPowModClass c.mod (r % p) := by
                              rw [← hmodp_nat]
                              exact two_pow_mod_eq_class c.mod (by omega) (xs aMax) hv2
                            have hdiff : (c.mod : Int) ∣ ((xs bMax : Int) - (twoPowModClass c.mod (r % p) : Int)) := by
                              rw [hb, ← hpow_cls]
                              have hdiv := Int.emod_add_mul_ediv ((2 ^ xs aMax : Nat) : Int) (c.mod : Int)
                              refine ⟨((2 ^ xs aMax : Nat) : Int) / (c.mod : Int), ?_⟩
                              rw [Int.natCast_emod]; omega
                            have hsub_eq : c.expr.eval xs ρ - (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ =
                                c.expr.coeff bMax * ((xs bMax : Int) - (twoPowModClass c.mod (r % p) : Int)) := by
                              unfold LinExpr.substVar
                              simp only [h0, ↓reduceIte, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_ofConst]
                              rw [c.expr.eval_split xs ρ bMax, Int.mul_sub]; omega
                            have hdvd_diff : (c.mod : Int) ∣ (c.expr.eval xs ρ - (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ) := by
                              rw [hsub_eq]; exact Int.dvd_mul_of_dvd_right hdiff
                            have hsub := Int.dvd_sub hcev hdvd_diff
                            have heq : c.expr.eval xs ρ -
                                (c.expr.eval xs ρ - (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ) =
                                (c.expr.substVar bMax (LinExpr.ofConst (twoPowModClass c.mod (r % p) : Int))).eval xs ρ := by omega
                            rwa [heq] at hsub

theorem elimEx_isQF (φ : SemForm) : (elimEx φ).isQF = true := by
  unfold elimEx
  apply SemForm.isQF_orList
  intro ψ hψ
  simp only [List.mem_map] at hψ
  rcases hψ with ⟨blk, _, rfl⟩
  exact elimBlock_isQF blk.exps.length blk.exps blk.sys

theorem elimEx_iff (ρ : Nat → Int) (φ : SemForm) (hqf : φ.isQF = true) :
    (elimEx φ).eval ρ ↔ ∃ x : Nat, φ.eval (envCons x ρ) := by
  rw [flattenForm_iff ρ φ hqf]
  unfold elimEx
  rw [SemForm.eval_orList]
  constructor
  · rintro ⟨_, hmem, hev⟩
    rcases List.mem_map.mp hmem with ⟨blk, hblk, rfl⟩
    exact ⟨blk, hblk, (elimBlock_iff ρ blk.exps.length blk.exps blk.sys (Nat.le_refl _)).mp hev⟩
  · rintro ⟨blk, hblk, hsat⟩
    exact ⟨_, List.mem_map.mpr ⟨blk, hblk, rfl⟩,
      (elimBlock_iff ρ blk.exps.length blk.exps blk.sys (Nat.le_refl _)).mpr hsat⟩

theorem qe_isQF : ∀ φ : SemForm, (qe φ).isQF = true
  | .tt => rfl
  | .ff => rfl
  | .le0 _ => rfl
  | .dvd _ _ => rfl
  | .not φ => qe_isQF φ
  | .and φ ψ => by simp [qe, SemForm.isQF, qe_isQF φ, qe_isQF ψ]
  | .or φ ψ => by simp [qe, SemForm.isQF, qe_isQF φ, qe_isQF ψ]
  | .ex φ => elimEx_isQF (qe φ)

theorem qe_iff : ∀ (φ : SemForm) (ρ : Nat → Int), (qe φ).eval ρ ↔ φ.eval ρ
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .le0 _, _ => Iff.rfl
  | .dvd _ _, _ => Iff.rfl
  | .not φ, ρ => not_congr (qe_iff φ ρ)
  | .and φ ψ, ρ => and_congr (qe_iff φ ρ) (qe_iff ψ ρ)
  | .or φ ψ, ρ => or_congr (qe_iff φ ρ) (qe_iff ψ ρ)
  | .ex φ, ρ => by
      simp only [qe, SemForm.eval]
      rw [elimEx_iff ρ (qe φ) (qe_isQF φ)]
      exact exists_congr fun x => qe_iff φ (envCons x ρ)

theorem decideSem_iff (φ : SemForm) :
    decideSem φ = true ↔ φ.eval (fun _ => 0) := by
  unfold decideSem
  rw [SemForm.evalBool_iff _ _ (qe_isQF φ), qe_iff]

end FODecide.Semenov
