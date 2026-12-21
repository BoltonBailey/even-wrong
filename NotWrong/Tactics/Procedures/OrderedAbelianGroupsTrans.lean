/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.OrderedAbelianGroupsSpine

/-!
# Ordered Abelian Groups — Translation Correctness & `orderedAddGroupLang` Embedding

1. `OAGForm.quotDimValid`: verifies that every `hasQuotDim p s k1 k2 r` produced by `elimAllG`
   satisfies `1 ≤ k1`.
2. `realize_transOAG`: for any nontrivial OAG `G` and group-QF `φ : OAGForm 0 m`,
   `(transOAG P E D φ).Realize (oagSpineCol P E D) xs ↔ φ.Realize Fin.elim0 Hs`.
3. `ofOAGSentence`: computable translation from `orderedAddGroupLang.Sentence` to `OAGForm 0 0`
   with `ofOAGSentence_iff`.
-/

@[expose] public section

namespace FODecide.OrderedAbelianGroups

open FODecide.ColoredOrders

/-! ### `quotDimValid` preservation through `elimAllG` -/

def OAGAtom.quotDimValid {n m : ℕ} : OAGAtom n m → Prop
  | .hasQuotDim _ _ k1 _ _ => 1 ≤ k1
  | _ => True

def OAGForm.quotDimValid : ∀ {n m : ℕ}, OAGForm n m → Prop
  | _, _, .atom a => a.quotDimValid
  | _, _, .falsum => True
  | _, _, .imp φ ψ => φ.quotDimValid ∧ ψ.quotDimValid
  | _, _, .exG φ => φ.quotDimValid
  | _, _, .exS _ φ => φ.quotDimValid
  | _, _, .exJ φ => φ.quotDimValid

theorem quotDimValid_bigAnd {n m : ℕ} :
    ∀ (l : List (OAGForm n m)), (∀ φ ∈ l, φ.quotDimValid) → (OAGForm.bigAnd l).quotDimValid
  | [], _ => by simp [OAGForm.bigAnd, OAGForm.tru, OAGForm.quotDimValid]
  | φ :: tl, h => by
    simp only [OAGForm.bigAnd, OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨h φ List.mem_cons_self, ⟨quotDimValid_bigAnd tl (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)), trivial⟩⟩, trivial⟩

theorem quotDimValid_bigOr {n m : ℕ} :
    ∀ (l : List (OAGForm n m)), (∀ φ ∈ l, φ.quotDimValid) → (OAGForm.bigOr l).quotDimValid
  | [], _ => trivial
  | φ :: tl, h => by
    simp only [OAGForm.bigOr, OAGForm.or, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨h φ List.mem_cons_self, trivial⟩,
      quotDimValid_bigOr tl (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

theorem quotDimValid_oagStepDimForm {n m t : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p E : ℕ)
    (i : Fin (t * (E + 1))) (d : ℕ) :
    (oagStepDimForm (n := n) Hs p E i d).quotDimValid := by
  unfold oagStepDimForm
  have hr_lt : i.val % (E + 1) < E + 1 := Nat.mod_lt _ (Nat.succ_pos E)
  dsimp only
  split_ifs with h1 h2 h3
  · trivial
  · simp only [OAGForm.quotDimValid, OAGAtom.quotDimValid]; omega
  · unfold strictDimForm; split_ifs <;>
      simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.tru, OAGForm.and, OAGForm.not]
  · simp only [OAGForm.quotDimValid, OAGAtom.quotDimValid]; omega

theorem quotDimValid_oagTwoChainPairForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (x z : TwoChainItem n t E) :
    (oagTwoChainPairForm Hs p x z).quotDimValid := by
  unfold oagTwoChainPairForm; dsimp only
  split_ifs <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.tru]

theorem quotDimValid_crtConsistentForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (L : List (TwoChainItem n t E)) :
    (crtConsistentForm Hs p L).quotDimValid := by
  unfold crtConsistentForm
  refine quotDimValid_bigAnd _ fun φ hφ => ?_
  obtain ⟨x, _, hmap⟩ := List.mem_flatMap.1 hφ
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hmap
  exact quotDimValid_oagTwoChainPairForm Hs p x z

theorem quotDimValid_dimTupleForm {n m t E D_cap : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (d : Fin (t * (E + 1)) → Fin (D_cap + 2)) :
    (dimTupleForm (n := n) Hs p d).quotDimValid := by
  unfold dimTupleForm
  refine quotDimValid_bigAnd _ fun φ hφ => ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hφ
  split_ifs
  · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨quotDimValid_oagStepDimForm Hs p E u _,
      ⟨⟨quotDimValid_oagStepDimForm Hs p E u _, trivial⟩, trivial⟩⟩, trivial⟩
  · exact quotDimValid_oagStepDimForm Hs p E u _

theorem quotDimValid_twoChainCongrBranch {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E))
    (d : Fin (t * (E + 1)) → Fin (forb.length * 2 ^ forb.length + 2)) :
    (twoChainCongrBranch Hs p pos forb d).quotDimValid := by
  unfold twoChainCongrBranch; dsimp only
  refine quotDimValid_bigOr _ fun ψ hψ => ?_
  obtain ⟨bs, _, hbs⟩ := List.mem_filterMap.1 hψ
  split_ifs at hbs with hpos
  injection hbs with hψ_eq; subst hψ_eq
  refine quotDimValid_bigAnd _ fun χ hχ => ?_
  obtain ⟨Sb, _, rfl⟩ := List.mem_map.1 hχ
  split_ifs
  · exact quotDimValid_crtConsistentForm Hs p _
  · simp [OAGForm.not, OAGForm.quotDimValid, quotDimValid_crtConsistentForm]

theorem quotDimValid_twoChainCongrForm {n m t E : ℕ} (Hs : Fin (t + 1) → SubTerm m) (p : ℕ)
    (pos forb : List (TwoChainItem n t E)) :
    (twoChainCongrForm Hs p pos forb).quotDimValid := by
  unfold twoChainCongrForm
  split_ifs
  · exact quotDimValid_crtConsistentForm Hs p pos
  · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    refine ⟨⟨quotDimValid_crtConsistentForm Hs p pos, ⟨?_, trivial⟩⟩, trivial⟩
    refine quotDimValid_bigOr _ fun φ hφ => ?_
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hφ
    simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨quotDimValid_dimTupleForm Hs p d, ⟨quotDimValid_twoChainCongrBranch Hs p pos forb d, trivial⟩⟩, trivial⟩

theorem quotDimValid_twoChainCongrUnsorted {n m : ℕ} (p E : ℕ)
    (pos forb : List (RawCongrItem n m)) :
    (twoChainCongrUnsorted p E pos forb).quotDimValid := by
  unfold twoChainCongrUnsorted; dsimp only
  refine quotDimValid_bigOr _ fun φ hφ => ?_
  obtain ⟨t, _, hmem⟩ := List.mem_flatMap.1 hφ
  split_ifs at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem
    exact quotDimValid_twoChainCongrForm _ p [] []
  · simp at hmem
  · obtain ⟨pick, _, hmem2⟩ := List.mem_flatMap.1 hmem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hmem2
    simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    refine ⟨⟨?_, ⟨⟨⟨?_, ⟨quotDimValid_twoChainCongrForm _ p _ _, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩
    · refine quotDimValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hχ; trivial
    · refine quotDimValid_bigAnd _ fun χ hχ => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hχ; trivial

theorem quotDimValid_shiftSAt : ∀ {n m : ℕ} (k : ℕ) (φ : OAGForm n m),
    (φ.shiftSAt k).quotDimValid ↔ φ.quotDimValid
  | _, _, _, .atom a => by cases a <;> simp [OAGForm.shiftSAt, OAGForm.shiftAtomAt, OAGForm.quotDimValid, OAGAtom.quotDimValid]
  | _, _, _, .falsum => by simp [OAGForm.shiftSAt, OAGForm.quotDimValid]
  | _, _, k, .imp φ ψ => by simp [OAGForm.shiftSAt, OAGForm.quotDimValid, quotDimValid_shiftSAt k φ, quotDimValid_shiftSAt k ψ]
  | _, _, k, .exG φ => by simp [OAGForm.shiftSAt, OAGForm.quotDimValid, quotDimValid_shiftSAt k φ]
  | _, _, k, .exS _ φ => by simp [OAGForm.shiftSAt, OAGForm.quotDimValid, quotDimValid_shiftSAt (k + 1) φ]
  | _, _, k, .exJ φ => by simp [OAGForm.shiftSAt, OAGForm.quotDimValid, quotDimValid_shiftSAt (k + 1) φ]

theorem quotDimValid_substG0 {n : ℕ} (u : LinTerm n) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.isGroupQF = true →
      ((φ.substG0 u).quotDimValid ↔ φ.quotDimValid)
  | _, .atom a, _ => by cases a <;> simp [OAGForm.substG0, OAGAtom.substG0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
  | _, .falsum, _ => by simp [OAGForm.substG0, OAGForm.quotDimValid]
  | _, .imp φ ψ, hqf => by
    simp only [OAGForm.isGroupQF, Bool.and_eq_true] at hqf
    simp [OAGForm.substG0, OAGForm.quotDimValid, quotDimValid_substG0 u φ hqf.1, quotDimValid_substG0 u ψ hqf.2]
  | _, .exG _, hqf => by simp [OAGForm.isGroupQF] at hqf
  | _, .exS _ φ, hqf => by simp [OAGForm.substG0, OAGForm.quotDimValid, quotDimValid_substG0 u φ hqf]
  | _, .exJ φ, hqf => by simp [OAGForm.substG0, OAGForm.quotDimValid, quotDimValid_substG0 u φ hqf]

theorem quotDimValid_scale0 {n : ℕ} (M : ℕ) :
    ∀ {m : ℕ} (φ : OAGForm (n + 1) m), φ.quotDimValid → (φ.scale0 M).quotDimValid
  | _, .atom a, h => by
    cases a <;> simp only [OAGForm.scale0, OAGAtom.scale0] at h ⊢ <;> (try split_ifs) <;>
      simp_all [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.and, OAGForm.not]
  | _, .falsum, _ => by simp [OAGForm.scale0, OAGForm.quotDimValid]
  | _, .imp φ ψ, h => by simp [OAGForm.scale0, OAGForm.quotDimValid, quotDimValid_scale0 M φ h.1, quotDimValid_scale0 M ψ h.2]
  | _, .exG φ, h => by simp [OAGForm.scale0, OAGForm.quotDimValid, h]
  | _, .exS _ φ, h => by simp [OAGForm.scale0, OAGForm.quotDimValid, quotDimValid_scale0 M φ h]
  | _, .exJ φ, h => by simp [OAGForm.scale0, OAGForm.quotDimValid, quotDimValid_scale0 M φ h]

theorem quotDimValid_rewriteAtomY {n m : ℕ} (cfg : RewriteCfg n m) (a : OAGAtom (n + 1) m)
    (h : a.quotDimValid) : (rewriteAtomY cfg a).quotDimValid := by
  cases a with
  | eq0 t =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode _ <;> trivial
  | lt0 t =>
    simp only [rewriteAtomY]; split_ifs
    · trivial
    · cases cfg.zeroMode _ <;>
        simp only [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.tru] <;>
        (try split_ifs) <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.tru]
  | congr t s k p e =>
    simp only [rewriteAtomY]
    by_cases ht0 : t 0 = 0
    · simp [ht0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · simp only [ht0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp only [he0, ↓reduceIte]
        cases cfg.zeroMode t.centerOfHead1 with
        | equivFree _ => simp [OAGForm.quotDimValid, OAGAtom.quotDimValid]
        | atJumpExact _ j =>
          by_cases hk0 : k = 0
          · simp [hk0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
          · simp only [hk0, ↓reduceIte]
            by_cases hkj : k = j <;> simp [hkj, OAGForm.quotDimValid, OAGAtom.quotDimValid]
        | atJumpWide _ _ _ =>
          by_cases hk0 : k = 0 <;> simp [hk0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
      · simp only [he0, ↓reduceIte]
        cases cfg.congrChoice t.centerOfHead1 p e with
        | div =>
          repeat split_ifs <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.tru]
        | nonDiv _ _ _ =>
          repeat split_ifs <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.and, OAGForm.not]
  | congrPlus t s p e =>
    simp only [rewriteAtomY]
    by_cases ht0 : t 0 = 0
    · simp [ht0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · simp only [ht0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp only [he0, ↓reduceIte]
        cases cfg.zeroMode t.centerOfHead1 <;>
          simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.or, OAGForm.not]
      · simp only [he0, ↓reduceIte]
        cases cfg.congrChoice t.centerOfHead1 p e <;>
          simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.tru, OAGForm.or, OAGForm.not]
  | congrPlusMod t s p k e =>
    simp only [rewriteAtomY]
    by_cases ht0 : t 0 = 0
    · simp [ht0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · simp only [ht0, ↓reduceIte]
      by_cases he0 : e = 0
      · simp [he0, OAGForm.quotDimValid, OAGForm.tru]
      · simp only [he0, ↓reduceIte]
        cases cfg.congrChoice t.centerOfHead1 p e with
        | div => simp [OAGForm.quotDimValid, OAGForm.tru]
        | nonDiv _ _ pbs =>
          dsimp only; split <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.or, OAGForm.not]
  | discPos t s k =>
    simp only [rewriteAtomY]
    by_cases ht0 : t 0 = 0
    · simp [ht0, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · simp only [ht0, ↓reduceIte]
      cases cfg.zeroMode t.centerOfHead1 with
      | equivFree _ => simp [OAGForm.quotDimValid, OAGAtom.quotDimValid]
      | atJumpExact _ _ =>
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]
          split_ifs <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.or, OAGForm.not]
        · simp only [hk0, ↓reduceIte, OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
          repeat (first | constructor | trivial | split_ifs)
      | atJumpWide _ _ _ =>
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]
          split_ifs <;> simp [OAGForm.quotDimValid, OAGAtom.quotDimValid, OAGForm.or, OAGForm.not]
        · simp only [hk0, ↓reduceIte, OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
          repeat (first | constructor | trivial | split_ifs)
  | subLt _ _ => trivial
  | subEq _ _ => trivial
  | isDisc _ => trivial
  | hasDim _ _ _ _ => trivial
  | hasJumpDim _ _ _ => trivial
  | hasQuotDim _ _ _ _ _ => exact h

theorem quotDimValid_rewriteY {n : ℕ} :
    ∀ {m : ℕ} (cfg : RewriteCfg n m) (φ : OAGForm (n + 1) m),
      φ.quotDimValid → (rewriteY cfg φ).quotDimValid
  | _, cfg, .atom a, h => by simpa [rewriteY] using quotDimValid_rewriteAtomY cfg a h
  | _, _, .falsum, _ => by simp [rewriteY, OAGForm.quotDimValid]
  | _, cfg, .imp φ ψ, h => by simp [rewriteY, OAGForm.quotDimValid, quotDimValid_rewriteY cfg φ h.1, quotDimValid_rewriteY cfg ψ h.2]
  | _, _, .exG _, _ => by simp [rewriteY, OAGForm.quotDimValid]
  | _, cfg, .exS _ φ, h => by simp [rewriteY, OAGForm.quotDimValid, quotDimValid_rewriteY cfg.shiftS φ h]
  | _, cfg, .exJ φ, h => by simp [rewriteY, OAGForm.quotDimValid, quotDimValid_rewriteY cfg.shiftS φ h]

theorem quotDimValid_solveCongrSys {n : ℕ} (primeExps : List (ℕ × ℕ))
    (pQueries : List (LinTerm n × ℕ × ℕ × ℕ)) :
    ∀ {m : ℕ} (rem : List (LinTerm n × ℕ × ℕ)) (ψ : OAGForm (n + 1) m)
      (cfg : RewriteCfg n m) (pos forb : ℕ → ℕ → List (RawCongrItem n m)),
      ψ.quotDimValid →
      (solveCongrSys primeExps pQueries rem ψ cfg pos forb).quotDimValid
  | _, [], ψ, cfg, pos, forb, hψ => by
    simp only [solveCongrSys, OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    refine ⟨⟨quotDimValid_rewriteY cfg ψ hψ, ⟨quotDimValid_bigAnd _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩
    obtain ⟨pe, _, rfl⟩ := List.mem_map.1 hχ
    exact quotDimValid_twoChainCongrUnsorted _ _ _ _
  | _, (a, p, e) :: tl, ψ, cfg, pos, forb, hψ => by
    have hψ' : ψ.shiftS.quotDimValid := (quotDimValid_shiftSAt 0 ψ).2 hψ
    simp only [solveCongrSys, OAGForm.or, OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    refine ⟨⟨quotDimValid_solveCongrSys primeExps pQueries tl ψ _ _ _ hψ, trivial⟩,
      ⟨⟨⟨⟨trivial, trivial⟩, ⟨quotDimValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩, trivial⟩,
      ⟨⟨trivial, ⟨quotDimValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hχ
      exact quotDimValid_solveCongrSys primeExps pQueries tl ψ.shiftS _ _ _ hψ'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hχ
      refine quotDimValid_bigOr _ fun η hη => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hη
      exact quotDimValid_solveCongrSys primeExps pQueries tl ψ.shiftS _ _ _ hψ'

theorem quotDimValid_branchZeroModes {n m : ℕ}
    (modesOf : LinTerm n → List (OAGForm n m × ZeroMode n m))
    (hgm : ∀ c, ∀ gm ∈ modesOf c, gm.1.quotDimValid) :
    ∀ (cs : List (LinTerm n)) (zm : LinTerm n → ZeroMode n m)
      (cont : (LinTerm n → ZeroMode n m) → OAGForm n m),
      (∀ zm', (cont zm').quotDimValid) →
      (branchZeroModes modesOf cs zm cont).quotDimValid
  | [], _, _, hcont => hcont _
  | c :: tl, zm, cont, hcont => by
    apply quotDimValid_bigOr; intro χ hχ
    obtain ⟨gm, hgm_mem, rfl⟩ := List.mem_map.1 hχ
    simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨hgm c gm hgm_mem, ⟨quotDimValid_branchZeroModes modesOf hgm tl _ cont hcont, trivial⟩⟩, trivial⟩

theorem quotDimValid_elimOneG {n m : ℕ} (φ : OAGForm (n + 1) m)
    (hqf : φ.isGroupQF = true) (hq : φ.quotDimValid) :
    (elimOneG φ).quotDimValid := by
  have hψqf : (φ.scale0 φ.lcmCoeff0).isGroupQF = true := φ.isGroupQF_scale0 _ hqf
  have hψq : (φ.scale0 φ.lcmCoeff0).quotDimValid := quotDimValid_scale0 _ φ hq
  have hψ1q : (φ.scale0 φ.lcmCoeff0).shiftS.quotDimValid := (quotDimValid_shiftSAt 0 _).2 hψq
  have hme : ∀ (K : ℕ) (a : LinTerm n) (j : ℤ) (c : LinTerm n),
      ∀ gm ∈ modesOf_exact (n := n) (m := m) K a j c, gm.1.quotDimValid := by
    intro K a j c gm hgm
    simp only [modesOf_exact, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with (rfl | rfl | rfl | rfl) | hm
    · simp [OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · trivial
    · simp [OAGForm.and, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · simp [OAGForm.and, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    · obtain ⟨_, _, heq⟩ := List.mem_filterMap.1 hm
      split_ifs at heq; injection heq with h'; subst h'; trivial
  have hmw : ∀ (K : ℕ) (a : LinTerm n) (pos : Bool) (c : LinTerm n),
      ∀ gm ∈ modesOf_wideRay (n := n) (m := m) K a pos c, gm.1.quotDimValid := by
    intro K a pos c gm hgm
    simp only [modesOf_wideRay, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with rfl | rfl <;> simp [OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
  have hwm_m : ∀ (K : ℕ) (a b c : LinTerm n),
      ∀ gm ∈ modesOf_wideMid (n := n) (m := m) K a b c, gm.1.quotDimValid := by
    intro K a b c gm hgm
    simp only [modesOf_wideMid, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with rfl | rfl | rfl | rfl <;>
      simp [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
  have hec : ∀ M K cs pe cQ pQ a j,
      (exactCosetForm M K cs pe cQ pQ (φ.scale0 φ.lcmCoeff0).shiftS a j).quotDimValid :=
    fun M K cs pe cQ pQ a j => quotDimValid_branchZeroModes _ (hme K a j) cs _ _
      fun _ => quotDimValid_solveCongrSys _ _ _ _ _ _ _ hψ1q
  have hwr : ∀ M K cs pe cQ pQ a pos,
      (wideRayForm M K cs pe cQ pQ (φ.scale0 φ.lcmCoeff0).shiftS a pos).quotDimValid :=
    fun M K cs pe cQ pQ a pos => quotDimValid_branchZeroModes _ (hmw K a pos) cs _ _
      fun _ => quotDimValid_solveCongrSys _ _ _ _ _ _ _ hψ1q
  have hrb : ∀ M K cs pe cQ pQ a pos,
      (rayBodyForm M K cs pe cQ pQ (φ.scale0 φ.lcmCoeff0).shiftS a pos).quotDimValid := by
    intro M K cs pe cQ pQ a pos
    simp only [rayBodyForm, OAGForm.or, OAGForm.and, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid]
    refine ⟨⟨hwr _ _ _ _ _ _ _ _, trivial⟩, ⟨⟨trivial, ⟨quotDimValid_bigOr _ fun χ hχ => ?_, trivial⟩⟩, trivial⟩⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hχ; exact hec _ _ _ _ _ _ _ _
  have hwm : ∀ M K cs pe cQ pQ a b,
      (wideMidForm M K cs pe cQ pQ (φ.scale0 φ.lcmCoeff0).shiftS a b).quotDimValid :=
    fun M K cs pe cQ pQ a b => quotDimValid_branchZeroModes _ (hwm_m K a b) cs _ _
      fun _ => quotDimValid_solveCongrSys _ _ _ _ _ _ _ hψ1q
  unfold elimOneG
  apply quotDimValid_bigOr; intro χ hχ
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hχ
  rcases hχ with (((⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a_lo, _, a_hi, _, rfl⟩)
  · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨quotDimValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; trivial,
      ⟨(quotDimValid_substG0 a _ hψqf).2 hψq, trivial⟩⟩, trivial⟩
  · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨quotDimValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; simp [OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid],
      ⟨hrb _ _ _ _ _ _ _ _, trivial⟩⟩, trivial⟩
  · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid]
    exact ⟨⟨quotDimValid_bigAnd _ fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; simp [OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid],
      ⟨hrb _ _ _ _ _ _ _ _, trivial⟩⟩, trivial⟩
  · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid, and_true, true_and]
    refine ⟨quotDimValid_bigAnd _ fun _ h => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
        simp [OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid],
      hrb _ _ _ _ _ _ _ _, hrb _ _ _ _ _ _ _ _,
      quotDimValid_bigOr _ fun η hη => ?_⟩
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hη
    rcases hη with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp only [OAGForm.and, OAGForm.or, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid, and_true, true_and]
      exact hwm _ _ _ _ _ _ _ _
    · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid, and_true, true_and]
      exact hec _ _ _ _ _ _ _ _
    · simp only [OAGForm.and, OAGForm.not, OAGForm.quotDimValid, OAGAtom.quotDimValid, and_true, true_and]
      exact hec _ _ _ _ _ _ _ _

theorem quotDimValid_elimAllG :
    ∀ {n m : ℕ} (φ : OAGForm n m), φ.primesValid → φ.congrPlusModValid → φ.quotDimValid →
      (elimAllG φ).quotDimValid
  | _, _, .atom _, _, _, hq => hq
  | _, _, .falsum, _, _, _ => trivial
  | _, _, .imp φ ψ, hp, hc, hq =>
    ⟨quotDimValid_elimAllG φ hp.1 hc.1 hq.1, quotDimValid_elimAllG ψ hp.2 hc.2 hq.2⟩
  | _, _, .exG φ, hp, hc, hq =>
    quotDimValid_elimOneG (elimAllG φ) (elimAllG_valid φ hp hc).1 (quotDimValid_elimAllG φ hp hc hq)
  | _, _, .exS _ φ, hp, hc, hq => quotDimValid_elimAllG φ hp.2 hc hq
  | _, _, .exJ φ, hp, hc, hq => quotDimValid_elimAllG φ hp hc hq

/-! ### Semantic equivalence `realize_transOAG` -/

section TransCorrect

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]

/-- Every element of `OAGSpine G P` is strictly below `⊤`. -/
theorem spine_lt_top {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) (x : OAGSpine G P) : x.val < ⊤ := by
  rcases x.property with ⟨d, hd, heq⟩ | ⟨p, hp_mem, u, hu, _⟩
  · exact lt_of_le_of_ne le_top (fun htop => not_mem_archLower hd (heq ▸ htop.symm ▸ (trivial : d ∈ (⊤ : CSub G))))
  · exact lt_of_le_of_ne le_top (fun htop => by
      have hlt : H_n p (u 0) < (⊤ : CSub G) :=
        (mem_add_nsmul_iff_H_n_lt (hP p hp_mem).two_le (hu 0).1 ⊤).1 ⟨u 0, trivial, 0, by simp⟩
      rw [(hu 0).2, htop] at hlt
      exact lt_irrefl _ hlt)

/-- `⊥ < H` iff `∃ z ∈ OAGSpine G P, z.val < H`. -/
theorem bot_lt_iff_exists_spine_lt {P : List ℕ} (H : CSub G) :
    (⊥ : CSub G) < H ↔ ∃ z : OAGSpine G P, z.val < H := by
  constructor
  · intro hlt
    have hex : ∃ d ∈ H, d ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_le_of_gt hlt (fun d hd => hall d hd)
    obtain ⟨d, hdH, hd0⟩ := hex
    exact ⟨⟨archLower d, Or.inl ⟨d, hd0, rfl⟩⟩, (mem_csub_iff_archLower_lt hd0 H).1 hdH⟩
  · rintro ⟨z, hz⟩
    exact lt_of_le_of_lt bot_le hz

theorem bot_lt_top_of_nontrivial : (⊥ : CSub G) < (⊤ : CSub G) := by
  obtain ⟨d, hd⟩ := exists_ne (0 : G)
  exact lt_of_le_of_ne bot_le (fun h => hd (by
    have : d ∈ (⊥ : CSub G) := h.symm ▸ (trivial : d ∈ (⊤ : CSub G))
    exact this))

theorem realize_transSubLt {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {E D m : ℕ}
    (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G)
    (henv : ∀ i : Fin m, (xs i.rev).val = Hs i) (s1 s2 : SubTerm m) :
    (transSubLt (c := numColors P.length E D) s1 s2).Realize (oagSpineCol P E D) xs ↔
      s1.eval Hs < s2.eval Hs := by
  cases s1 <;> cases s2 <;> simp only [transSubLt, SubTerm.eval, COForm.Realize, COFormExt.realize_tru]
  · simp
  · simp [bot_lt_top_of_nontrivial]
  · rw [← henv, bot_lt_iff_exists_spine_lt]
    exact exists_congr fun z => by simp [Fin.snoc_last, Fin.snoc_castSucc]; rfl
  · simp [not_lt_of_ge le_top]
  · simp
  · simp [not_lt_of_ge le_top]
  · simp [not_lt_of_ge bot_le]
  · rw [← henv]; simp [spine_lt_top hP]
  · rw [← henv, ← henv]; rfl

theorem realize_transSubEq {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {E D m : ℕ}
    (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G)
    (henv : ∀ i : Fin m, (xs i.rev).val = Hs i) (s1 s2 : SubTerm m) :
    (transSubEq (c := numColors P.length E D) s1 s2).Realize (oagSpineCol P E D) xs ↔
      s1.eval Hs = s2.eval Hs := by
  cases s1 with
  | bot =>
    cases s2 with
    | bot => simp [transSubEq, SubTerm.eval, COFormExt.realize_tru]
    | top => simp [transSubEq, SubTerm.eval, COForm.Realize, ne_of_lt (bot_lt_top_of_nontrivial (G := G))]
    | var i =>
      simp only [transSubEq, SubTerm.eval, COForm.Realize, COFormExt.realize_not]
      rw [← henv i]
      have h1 : (∃ a : OAGSpine G P, Fin.snoc (α := fun _ => OAGSpine G P) xs a (Fin.last m) <
          Fin.snoc (α := fun _ => OAGSpine G P) xs a (Fin.castSucc i.rev)) ↔
          (⊥ : CSub G) < (xs i.rev).val := by
        rw [bot_lt_iff_exists_spine_lt]
        exact exists_congr fun z => by simp [Fin.snoc_last, Fin.snoc_castSucc]; rfl
      rw [h1]
      exact ⟨fun h => (eq_or_lt_of_le bot_le).resolve_right h, fun h => by rw [← h]; exact lt_irrefl _⟩
  | top =>
    cases s2 with
    | bot => simp [transSubEq, SubTerm.eval, COForm.Realize, ne_of_gt (bot_lt_top_of_nontrivial (G := G))]
    | top => simp [transSubEq, SubTerm.eval, COFormExt.realize_tru]
    | var i =>
      simp only [transSubEq, SubTerm.eval, COForm.Realize]
      rw [← henv i]; simp [ne_of_gt (spine_lt_top hP _)]
  | var i =>
    cases s2 with
    | bot =>
      simp only [transSubEq, SubTerm.eval, COForm.Realize, COFormExt.realize_not]
      rw [← henv i]
      have h1 : (∃ a : OAGSpine G P, Fin.snoc (α := fun _ => OAGSpine G P) xs a (Fin.last m) <
          Fin.snoc (α := fun _ => OAGSpine G P) xs a (Fin.castSucc i.rev)) ↔
          (⊥ : CSub G) < (xs i.rev).val := by
        rw [bot_lt_iff_exists_spine_lt]
        exact exists_congr fun z => by simp [Fin.snoc_last, Fin.snoc_castSucc]; rfl
      rw [h1]
      exact ⟨fun h => ((eq_or_lt_of_le bot_le).resolve_right h).symm, fun h => by rw [h]; exact lt_irrefl _⟩
    | top =>
      simp only [transSubEq, SubTerm.eval, COForm.Realize]
      rw [← henv i]; simp [ne_of_lt (spine_lt_top hP _)]
    | var j =>
      simp only [transSubEq, SubTerm.eval, COForm.Realize]
      rw [← henv i, ← henv j]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem realize_transSubPred {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D m : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D)
    (Pred : OAGColorSpec → Bool) (Sem : CSub G → Prop)
    (hSem_top : ¬ Sem ⊤)
    (hSem_bot : Sem ⊥ → IsJump (⊥ : CSub G) ∨ ∃ p ∈ P, HasJumpDimAtLeast p (⊥ : CSub G) 1)
    (hSem_spine : ∀ x : OAGSpine G P, Pred (oagSpineColorSpec P E D x) = true ↔ Sem x.val)
    (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G)
    (henv : ∀ i : Fin m, (xs i.rev).val = Hs i) (s : SubTerm m) :
    (transSubPred (kP := P.length) (E := E) (D := D) Pred s).Realize (oagSpineCol P E D) xs ↔
      Sem (s.eval Hs) := by
  have hcol := fun x : OAGSpine G P => colorSpecAt_oagSpineCol (G := G) hP hE hD x
  cases s with
  | top => simp [transSubPred, SubTerm.eval, COForm.Realize, hSem_top]
  | var i =>
    simp only [transSubPred, SubTerm.eval, COFormExt.realize_colIn, mem_colorsWhere_iff, hcol, hSem_spine, henv]
  | bot =>
    simp only [transSubPred, SubTerm.eval, COForm.Realize, COFormExt.realize_and,
      COFormExt.realize_not, COFormExt.realize_colIn, mem_colorsWhere_iff]
    constructor
    · rintro ⟨a, hmin, hpred⟩
      rw [Fin.snoc_last, hcol, hSem_spine] at hpred
      have habot : a.val = ⊥ := by
        by_contra hne
        have hlt : (⊥ : CSub G) < a.val := lt_of_le_of_ne bot_le (Ne.symm hne)
        obtain ⟨z, hz⟩ := (bot_lt_iff_exists_spine_lt (P := P) a.val).1 hlt
        exact hmin ⟨z, by simp [Fin.snoc_last, Fin.snoc_castSucc]; exact hz⟩
      rwa [← habot]
    · intro hbot
      let a : OAGSpine G P := ⟨⊥, hSem_bot hbot⟩
      refine ⟨a, ?_, ?_⟩
      · rintro ⟨z, hz⟩
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hz
        exact not_lt_of_ge (bot_le : (⊥ : CSub G) ≤ z.val) hz
      · rw [Fin.snoc_last, hcol, hSem_spine]; exact hbot

/-- `sumDelta pIdx k1 k2` on `oagSpineColorSpec` agrees with `hasQuotDimAtLeast_iff_sum`. -/
theorem sumDelta_oagSpineColorSpec {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} (hE : 1 ≤ E) {pIdx : ℕ} (hpIdx : pIdx < P.length)
    (H : OAGSpine G P) (k1 k2 : ℕ) (hk2 : k2 ≤ E) :
    (oagSpineColorSpec P E D H).sumDelta pIdx k1 k2 =
    ((List.range (k2 - k1)).map fun i =>
      if k1 + i + 1 < E then quotDimCap (G := G) P[pIdx] H.val (k1 + i + 1) (k1 + i + 2) D
      else quotDimCap (G := G) P[pIdx] H.val E 0 D).sum := by
  unfold OAGColorSpec.sumDelta OAGColorSpec.getDelta oagSpineColorSpec
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < k2 - k1 := List.mem_range.1 hi
  simp [hpIdx, show k1 + i < E by omega]

theorem realize_transDimChainStrict {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D)
    {pIdx : ℕ} (hpIdx : pIdx < P.length) :
    ∀ {m : ℕ} (ds : List ℕ) (hds1 : ∀ d ∈ ds, 1 ≤ d) (hdsD : ∀ d ∈ ds, d ≤ D)
      (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G)
      (henv : ∀ i : Fin m, (xs i.rev).val = Hs i) (s1 s2 : SubTerm m),
      (transDimChainStrict (kP := P.length) (E := E) (D := D) pIdx ds s1 s2).Realize (oagSpineCol P E D) xs ↔
      ∃ (H : Fin ds.length → CSub G),
        StrictMono H ∧ (∀ i, s1.eval Hs < H i) ∧ (∀ i, H i < s2.eval Hs) ∧
        (∀ i, HasJumpDimAtLeast P[pIdx] (H i) (ds[i.val]'i.isLt))
  | _, [], _, _, xs, Hs, _, s1, s2 => by
    simp only [transDimChainStrict, COFormExt.realize_tru, List.length_nil, true_iff]
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | m, d :: tl, hds1, hdsD, xs, Hs, henv, s1, s2 => by
    have hp : P[pIdx].Prime := hP _ (List.getElem_mem hpIdx)
    have hcol := fun x : OAGSpine G P => colorSpecAt_oagSpineCol (G := G) hP hE hD x
    simp only [transDimChainStrict, COForm.Realize, COFormExt.realize_and,
      COFormExt.realize_colIn, mem_colorsWhere_iff]
    have henv' : ∀ (a : OAGSpine G P) (i : Fin (m + 1)),
        (Fin.snoc (α := fun _ => OAGSpine G P) xs a i.rev).val =
          Fin.cons (α := fun _ => CSub G) a.val Hs i := by
      intro a i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.rev_zero, Fin.snoc_last]
      · simp [Fin.rev_succ, Fin.snoc_castSucc, henv j]
    constructor
    · rintro ⟨a, ⟨hlt1, hlt2, hda⟩, htl⟩
      rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)] at hlt1 hlt2
      rw [SubTerm.eval_shift] at hlt1 hlt2
      simp only [SubTerm.eval, Fin.cons_zero] at hlt1 hlt2
      rw [Fin.snoc_last, hcol, decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx a 0 E (le_refl E)] at hda
      have hda_dim : HasJumpDimAtLeast P[pIdx] a.val d := by
        rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp]
        exact (hasQuotDimAtLeast_iff_sum hp a.val hE 1 0 (le_refl 1) hE (Or.inl rfl) d
          (hdsD d List.mem_cons_self)).2 (by simpa using hda)
      rw [realize_transDimChainStrict hP hE hD hpIdx tl
        (fun x hx => hds1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdsD x (List.mem_cons_of_mem _ hx))
        (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)] at htl
      obtain ⟨Htl, hmono, hlo, hhi, hdim⟩ := htl
      have hlo' : ∀ i, a.val < Htl i := fun i => by simpa [SubTerm.eval, Fin.cons_zero] using hlo i
      have hhi' : ∀ i, Htl i < s2.eval Hs := fun i => by simpa [SubTerm.eval_shift] using hhi i
      refine ⟨Fin.cons a.val Htl, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i
        · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => hlo' j') j hij
        · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _)))
            (fun j' h => hmono (Fin.succ_lt_succ_iff.1 h)) j hij
      · intro i; refine Fin.cases hlt1 (fun j => lt_trans hlt1 (hlo' j)) i
      · intro i; refine Fin.cases hlt2 hhi' i
      · intro i; refine Fin.cases hda_dim hdim i
    · rintro ⟨H, hmono, hlo, hhi, hdim⟩
      have hd1 : 1 ≤ d := hds1 d List.mem_cons_self
      have hdim0 : HasJumpDimAtLeast P[pIdx] (H 0) d := hdim 0
      have hdim0_1 : HasJumpDimAtLeast P[pIdx] (H 0) 1 := by
        rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp] at hdim0 ⊢
        exact hasQuotDimAtLeast_mono hd1 hdim0
      let a : OAGSpine G P := ⟨H 0, Or.inr ⟨P[pIdx], List.getElem_mem hpIdx, hdim0_1⟩⟩
      refine ⟨a, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a), SubTerm.eval_shift]
        simp only [SubTerm.eval, Fin.cons_zero]; exact hlo 0
      · rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a), SubTerm.eval_shift]
        simp only [SubTerm.eval, Fin.cons_zero]; exact hhi 0
      · rw [Fin.snoc_last, hcol, decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx a 0 E (le_refl E)]
        have hq := (hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp a.val d).1 hdim0
        simpa using (hasQuotDimAtLeast_iff_sum hp a.val hE 1 0 (le_refl 1) hE (Or.inl rfl) d
          (hdsD d List.mem_cons_self)).1 hq
      · rw [realize_transDimChainStrict hP hE hD hpIdx tl
          (fun x hx => hds1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdsD x (List.mem_cons_of_mem _ hx))
          (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)]
        refine ⟨fun i => H i.succ, fun i j hij => hmono (Fin.succ_lt_succ_iff.2 hij),
          fun i => by simp only [SubTerm.eval, Fin.cons_zero]; exact hmono (Fin.succ_pos i),
          fun i => by simp only [SubTerm.eval_shift]; exact hhi i.succ,
          fun i => hdim i.succ⟩

theorem realize_transDimChainInit {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D m : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D)
    {pIdx : ℕ} (hpIdx : pIdx < P.length)
    (ds : List ℕ) (hds1 : ∀ d ∈ ds, 1 ≤ d) (hdsD : ∀ d ∈ ds, d ≤ D)
    (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G)
    (henv : ∀ i : Fin m, (xs i.rev).val = Hs i) (s1 s2 : SubTerm m) :
    (transDimChainInit (kP := P.length) (E := E) (D := D) pIdx ds s1 s2).Realize (oagSpineCol P E D) xs ↔
    ∃ (H : Fin ds.length → CSub G),
      StrictMono H ∧ (∀ i, s1.eval Hs ≤ H i) ∧ (∀ i, H i < s2.eval Hs) ∧
      (∀ i, HasJumpDimAtLeast P[pIdx] (H i) (ds[i.val]'i.isLt)) := by
  cases ds with
  | nil =>
    simp only [transDimChainInit, COFormExt.realize_tru, List.length_nil, true_iff]
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | cons d tl =>
    have hp : P[pIdx].Prime := hP _ (List.getElem_mem hpIdx)
    have hcol := fun x : OAGSpine G P => colorSpecAt_oagSpineCol (G := G) hP hE hD x
    simp only [transDimChainInit, COForm.Realize, COFormExt.realize_and, COFormExt.realize_or,
      COFormExt.realize_colIn, mem_colorsWhere_iff]
    have henv' : ∀ (a : OAGSpine G P) (i : Fin (m + 1)),
        (Fin.snoc (α := fun _ => OAGSpine G P) xs a i.rev).val =
          Fin.cons (α := fun _ => CSub G) a.val Hs i := by
      intro a i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.rev_zero, Fin.snoc_last]
      · simp [Fin.rev_succ, Fin.snoc_castSucc, henv j]
    constructor
    · rintro ⟨a, ⟨hle1, hlt2, hda⟩, htl⟩
      rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a),
          realize_transSubEq hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)] at hle1
      rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)] at hlt2
      rw [SubTerm.eval_shift] at hle1 hlt2
      simp only [SubTerm.eval, Fin.cons_zero] at hle1 hlt2
      have hle1' : s1.eval Hs ≤ a.val := hle1.elim le_of_lt le_of_eq
      rw [Fin.snoc_last, hcol, decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx a 0 E (le_refl E)] at hda
      have hda_dim : HasJumpDimAtLeast P[pIdx] a.val d := by
        rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp]
        exact (hasQuotDimAtLeast_iff_sum hp a.val hE 1 0 (le_refl 1) hE (Or.inl rfl) d
          (hdsD d List.mem_cons_self)).2 (by simpa using hda)
      rw [realize_transDimChainStrict hP hE hD hpIdx tl
        (fun x hx => hds1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdsD x (List.mem_cons_of_mem _ hx))
        (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)] at htl
      obtain ⟨Htl, hmono, hlo, hhi, hdim⟩ := htl
      have hlo' : ∀ i, a.val < Htl i := fun i => by simpa [SubTerm.eval, Fin.cons_zero] using hlo i
      have hhi' : ∀ i, Htl i < s2.eval Hs := fun i => by simpa [SubTerm.eval_shift] using hhi i
      refine ⟨Fin.cons a.val Htl, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i
        · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => hlo' j') j hij
        · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _)))
            (fun j' h => hmono (Fin.succ_lt_succ_iff.1 h)) j hij
      · intro i; refine Fin.cases hle1' (fun j => le_trans hle1' (le_of_lt (hlo' j))) i
      · intro i; refine Fin.cases hlt2 hhi' i
      · intro i; refine Fin.cases hda_dim hdim i
    · rintro ⟨H, hmono, hlo, hhi, hdim⟩
      have hd1 : 1 ≤ d := hds1 d List.mem_cons_self
      have hdim0 : HasJumpDimAtLeast P[pIdx] (H 0) d := hdim 0
      have hdim0_1 : HasJumpDimAtLeast P[pIdx] (H 0) 1 := by
        rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp] at hdim0 ⊢
        exact hasQuotDimAtLeast_mono hd1 hdim0
      let a : OAGSpine G P := ⟨H 0, Or.inr ⟨P[pIdx], List.getElem_mem hpIdx, hdim0_1⟩⟩
      refine ⟨a, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a),
            realize_transSubEq hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a), SubTerm.eval_shift]
        simp only [SubTerm.eval, Fin.cons_zero]
        exact (lt_or_eq_of_le (hlo 0))
      · rw [realize_transSubLt hP (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a), SubTerm.eval_shift]
        simp only [SubTerm.eval, Fin.cons_zero]; exact hhi 0
      · rw [Fin.snoc_last, hcol, decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx a 0 E (le_refl E)]
        have hq := (hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp a.val d).1 hdim0
        simpa using (hasQuotDimAtLeast_iff_sum hp a.val hE 1 0 (le_refl 1) hE (Or.inl rfl) d
          (hdsD d List.mem_cons_self)).1 hq
      · rw [realize_transDimChainStrict hP hE hD hpIdx tl
          (fun x hx => hds1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdsD x (List.mem_cons_of_mem _ hx))
          (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)]
        refine ⟨fun i => H i.succ, fun i j hij => hmono (Fin.succ_lt_succ_iff.2 hij),
          fun i => by simp only [SubTerm.eval, Fin.cons_zero]; exact hmono (Fin.succ_pos i),
          fun i => by simp only [SubTerm.eval_shift]; exact hhi i.succ,
          fun i => hdim i.succ⟩

/-- Helper: `0 - k • step ∈ H + p^e • G` (for `IsStep H step`, `e ≥ 1`) iff `(p^e : ℤ) ∣ k`. -/
theorem neg_zsmul_step_mem_add_pPow_iff {H : CSub G} {step : G} (hstep : IsStep H step)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (k : ℤ) :
    (∃ h ∈ H, ∃ g : G, 0 - k • step = h + (p ^ e) • g) ↔ (p ^ e : ℤ) ∣ k := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  constructor
  · rintro ⟨h, hh, g, heq⟩
    have hH_le : H ≤ archUpper step := le_of_lt (archLower_eq_of_isStep hstep ▸ archLower_lt_archUpper (ne_of_gt hstep.1))
    have hpg : (p ^ e) • g ∈ archUpper step := by
      have h1 : (p ^ e) • g = (-k) • step - h := by
        rw [neg_zsmul]
        have h2 : -(k • step) = h + (p ^ e) • g := by simpa using heq
        exact (eq_sub_of_add_eq' h2.symm)
      rw [h1]; exact (archUpper step).sub_mem ((archUpper step).zsmul_mem (mem_archUpper step) (-k)) (hH_le _ hh)
    have hgU : g ∈ archUpper step := (archUpper step).mem_of_nsmul_mem' hpe_pos hpg
    have hg_plus : ∀ H' : CSub G, H < H' → g ∈ H' := fun H' hH' =>
      archUpper_le_of_mem ((mem_csub_iff_archLower_lt (ne_of_gt hstep.1) H').2
        (archLower_eq_of_isStep hstep ▸ hH')) _ hgU
    obtain ⟨m, hm⟩ := exists_zsmul_step_sub_mem hstep hg_plus
    have hdiff : (-k - (p ^ e : ℤ) * m) • step ∈ H := by
      have h1 : (-k - (p ^ e : ℤ) * m) • step = h + (p ^ e) • (g - m • step) := by
        rw [sub_zsmul, neg_zsmul, mul_zsmul, ← Nat.cast_pow, natCast_zsmul, smul_sub]
        have h2 : -(k • step) = h + (p ^ e) • g := by simpa using heq
        rw [h2]; abel
      rw [h1]; exact H.add_mem hh (H.nsmul_mem hm _)
    have h0 := (zsmul_step_mem_iff hstep _).1 hdiff
    exact ⟨-m, by linarith⟩
  · rintro ⟨m, rfl⟩
    refine ⟨0, H.zero_mem, (-m) • step, ?_⟩
    rw [zero_sub, zero_add, ← Nat.cast_pow, mul_zsmul, natCast_zsmul, neg_zsmul, smul_neg]

theorem realize_transAtom {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D m : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D)
    (a : OAGAtom 0 m) (hp : a.primesValid) (hq : a.quotDimValid)
    (hsub : ∀ p ∈ a.spinePrimes, p ∈ P)
    (hEa : a.spineMaxE ≤ E) (hDa : a.spineMaxD ≤ D)
    (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G)
    (henv : ∀ i : Fin m, (xs i.rev).val = Hs i) :
    (transAtom P E D a).Realize (oagSpineCol P E D) xs ↔ a.Realize Fin.elim0 Hs := by
  have hzero : ∀ t : LinTerm 0, t.eval (Fin.elim0 : Fin 0 → G) = 0 := fun t => by
    simp [LinTerm.eval]
  have hdisc_pred : ∀ s : SubTerm m,
      (transSubPred (kP := P.length) (E := E) (D := D) (fun cs => cs.isDisc) s).Realize (oagSpineCol P E D) xs ↔
      IsDiscreteAt (s.eval Hs) := fun s =>
    realize_transSubPred hP hE hD _ IsDiscreteAt
      (fun ⟨st, hst⟩ => hst.2.1 trivial)
      (fun ⟨st, hst⟩ => Or.inl ⟨st, ne_of_gt hst.1, (archLower_eq_of_isStep hst).symm⟩)
      (fun x => by simp [oagSpineColorSpec]) xs Hs henv s
  cases a with
  | eq0 t => simp [transAtom, OAGAtom.Realize, hzero]
  | lt0 t => simp [transAtom, OAGAtom.Realize, COForm.Realize, hzero]
  | congr t s k p e =>
    simp only [transAtom, OAGAtom.Realize, hzero]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, COFormExt.realize_tru, true_iff]
      split_ifs
      · exact (s.eval Hs).zero_mem
      · exact ⟨0, (s.eval Hs).zero_mem, 0, by simp⟩
    · simp only [hk0, ↓reduceIte]
      by_cases he0 : e = 0
      · subst he0
        simp only [↓reduceIte, COForm.Realize, false_iff, not_exists, not_and]
        intro st hst hmem
        have : (-k) • st ∈ s.eval Hs := by simpa [neg_zsmul] using hmem
        exact hk0 (by have := (zsmul_step_mem_iff hst _).1 this; omega)
      · simp only [he0, ↓reduceIte]
        by_cases hdvd : (p ^ e : ℤ) ∣ k
        · simp only [hdvd, ↓reduceIte]
          rw [hdisc_pred s]
          have hpp : p.Prime := hp he0
          exact ⟨fun ⟨st, hst⟩ => ⟨st, hst, (neg_zsmul_step_mem_add_pPow_iff hst hpp (by omega) k).2 hdvd⟩,
            fun ⟨st, hst, _⟩ => ⟨st, hst⟩⟩
        · simp only [hdvd, ↓reduceIte, COForm.Realize, false_iff]
          rintro ⟨st, hst, hmem⟩
          exact hdvd ((neg_zsmul_step_mem_add_pPow_iff hst (hp he0) (by omega) k).1 hmem)
  | congrPlus t s p e =>
    simp only [transAtom, OAGAtom.Realize, COFormExt.realize_tru, hzero, true_iff]
    intro H' _; split_ifs
    · exact H'.zero_mem
    · exact ⟨0, H'.zero_mem, 0, by simp⟩
  | congrPlusMod t s p k e =>
    simp only [transAtom, OAGAtom.Realize, COFormExt.realize_tru, hzero, true_iff]
    by_cases he0 : e = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; exact ⟨0, (s.eval Hs).zero_mem, 0, by simp⟩
      · simp only [hk0, ↓reduceIte]
        exact ⟨0, fun H' _ => ⟨0, H'.zero_mem, 0, by simp⟩, 0, by simp⟩
  | discPos t s k =>
    simp only [transAtom, OAGAtom.Realize, hzero]
    split_ifs with hklt hk0
    · omega
    · rw [hdisc_pred s]
      refine ⟨fun ⟨st, hst⟩ => ⟨st, hst, ?_, ?_⟩, fun ⟨st, hst, _⟩ => ⟨st, hst⟩⟩
      · rw [zero_sub, ← neg_zsmul]; exact zsmul_pos hst.1 (by omega)
      · rw [zero_sub, ← neg_zsmul]; intro hm; have := (zsmul_step_mem_iff hst _).1 hm; omega
    · simp [COForm.Realize]
    · simp only [COForm.Realize, false_iff, not_exists, not_and]
      intro st hst hpos _
      rw [zero_sub, ← neg_zsmul, zsmul_pos_iff_of_pos hst.1] at hpos
      omega
  | subLt s1 s2 => exact realize_transSubLt hP xs Hs henv s1 s2
  | subEq s1 s2 => exact realize_transSubEq hP xs Hs henv s1 s2
  | isDisc s => exact hdisc_pred s
  | hasDim p s1 s2 r =>
    simp only [transAtom, OAGAtom.Realize]
    by_cases hr0 : r = 0
    · subst hr0; simp [HasDimAtLeast]
    · simp only [hr0, ↓reduceIte]
      have hp_mem : p ∈ P := hsub p (by simp [OAGAtom.spinePrimes])
      have hp_prime : p.Prime := hP p hp_mem
      cases hidx : P.idxOf? p with
      | none => exact absurd (List.idxOf?_eq_none_iff.1 hidx hp_mem) id
      | some pIdx =>
        have hpIdx_lt : pIdx < P.length := (List.idxOf?_eq_some_iff.1 hidx).1
        have hPeq : P[pIdx] = p := (List.idxOf?_eq_some_iff.1 hidx).2.1
        rw [COFormExt.realize_bigOr]
        constructor
        · rintro ⟨χ, hχ, hχ_real⟩
          obtain ⟨ds, hds_mem, rfl⟩ := List.mem_map.1 hχ
          obtain ⟨hsum, hpos⟩ := (mem_posPartitions_iff r ds).1 hds_mem
          have hdsD : ∀ d ∈ ds, d ≤ D := fun d hd => by
            have hle_sum : d ≤ ds.sum := List.le_sum_of_mem hd
            simp [OAGAtom.spineMaxD] at hDa; omega
          rw [realize_transDimChainInit hP hE hD hpIdx_lt ds hpos hdsD xs Hs henv s1 s2] at hχ_real
          obtain ⟨H, hmono, hlo, hhi, hdim⟩ := hχ_real
          have hbridge := hasDimAtLeast_of_spine_chain hp_prime H hmono hlo hhi
            (fun i => ds[i.val]'i.isLt) (fun i => by rw [← hPeq]; exact hdim i)
          have hsum_eq : (Finset.univ.sum fun i : Fin ds.length => ds[i.val]'i.isLt) = r := by
            rw [Fin.sum_univ_getElem]; exact hsum
          rwa [hsum_eq] at hbridge
        · intro hdim
          have hs12 : s1.eval Hs ≤ s2.eval Hs := by
            by_contra hgt; push Not at hgt
            obtain ⟨u, hu, hind⟩ := hdim
            let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
            let c : Fin r → ℕ := fun j => if j = i0 then 1 else 0
            have hnot := hind c (fun j => by dsimp [c]; split_ifs; exact hp_prime.one_lt; exact hp_prime.pos)
              ⟨i0, by simp [c]⟩
            simp only [c, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ] at hnot
            exact hnot ⟨u i0, le_of_lt hgt _ (hu i0), 0, by simp⟩
          obtain ⟨t, H, d, hmono, hlo, hhi, hd1, hjd, hsum⟩ :=
            spine_chain_of_hasDimAtLeast hp_prime r hs12 hdim
          let ds : List ℕ := List.ofFn d
          have hds_mem : ds ∈ posPartitions r := (mem_posPartitions_iff r ds).2
            ⟨by simp [ds, List.sum_ofFn, hsum], fun x hx => by
              obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hd1 i⟩
          have hdsD : ∀ x ∈ ds, x ≤ D := fun x hx => by
            have hle_sum : x ≤ ds.sum := List.le_sum_of_mem hx
            have hds_sum : ds.sum = r := by simp [ds, List.sum_ofFn, hsum]
            simp [OAGAtom.spineMaxD] at hDa; omega
          refine ⟨_, List.mem_map.2 ⟨ds, hds_mem, rfl⟩, ?_⟩
          rw [realize_transDimChainInit hP hE hD hpIdx_lt ds
            (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hd1 i) hdsD xs Hs henv s1 s2]
          refine ⟨fun i => H (i.cast (List.length_ofFn)), fun i j hij => hmono hij,
            fun i => hlo _, fun i => hhi _, fun i => ?_⟩
          rw [hPeq]
          have hget : ds[i.val]'i.isLt = d (i.cast (List.length_ofFn)) := by
            simp [ds]; rfl
          rw [hget]; exact hjd (i.cast (List.length_ofFn))
  | hasJumpDim p s r =>
    simp only [transAtom, OAGAtom.Realize]
    by_cases hr0 : r = 0
    · subst hr0; simp [HasJumpDimAtLeast]
    · simp only [hr0, ↓reduceIte]
      have hp_mem : p ∈ P := hsub p (by simp [OAGAtom.spinePrimes])
      have hp_prime : p.Prime := hP p hp_mem
      cases hidx : P.idxOf? p with
      | none => exact absurd (List.idxOf?_eq_none_iff.1 hidx hp_mem) id
      | some pIdx =>
        have hpIdx_lt : pIdx < P.length := (List.idxOf?_eq_some_iff.1 hidx).1
        have hPeq : P[pIdx] = p := (List.idxOf?_eq_some_iff.1 hidx).2.1
        have hrD : r ≤ D := hDa
        refine realize_transSubPred hP hE hD _ (fun H => HasJumpDimAtLeast p H r) ?_ ?_ ?_ xs Hs henv s
        · intro ⟨u, hu, _⟩
          have hlt := (mem_add_nsmul_iff_H_n_lt hp_prime.two_le (hu ⟨0, Nat.pos_of_ne_zero hr0⟩).1 ⊤).1
            ⟨u ⟨0, Nat.pos_of_ne_zero hr0⟩, trivial, 0, by simp⟩
          rw [(hu ⟨0, Nat.pos_of_ne_zero hr0⟩).2] at hlt; exact lt_irrefl _ hlt
        · intro hbot
          right; refine ⟨p, hp_mem, ?_⟩
          rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp_prime] at hbot ⊢
          exact hasQuotDimAtLeast_mono (Nat.pos_of_ne_zero hr0) hbot
        · intro x
          rw [decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx_lt x 0 E (le_refl E), hPeq,
            hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp_prime]
          simpa using (hasQuotDimAtLeast_iff_sum hp_prime x.val hE 1 0 (le_refl 1) hE (Or.inl rfl) r hrD).symm
  | hasQuotDim p s k1 k2 r =>
    simp only [transAtom, OAGAtom.Realize]
    by_cases hr0 : r = 0
    · subst hr0; simp [hasQuotDimAtLeast_zero]
    · rw [if_neg hr0]
      have hk1_pos : 1 ≤ k1 := hq
      have hp_mem : p ∈ P := hsub p (by simp [OAGAtom.spinePrimes])
      have hp_prime : p.Prime := hP p hp_mem
      have hrD : r ≤ D := hDa
      have hk1E : k1 ≤ E := le_trans (le_max_left k1 k2) hEa
      have hk2E : k2 ≤ E := le_trans (le_max_right k1 k2) hEa
      by_cases hbad : k2 ≠ 0 ∧ k2 ≤ k1
      · rw [if_pos hbad]
        simp only [COForm.Realize, false_iff]
        rintro ⟨u, hu, hind⟩
        let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
        let c : Fin r → ℕ := fun j => if j = i0 then 1 else 0
        have hnot := hind c (fun j => by dsimp [c]; split_ifs; exact hp_prime.one_lt; exact hp_prime.pos)
          ⟨i0, by simp [c]⟩
        simp only [hbad.1, ↓reduceIte, c, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ] at hnot
        apply hnot
        refine ⟨u i0, fun H' hH' => ?_, 0, by simp⟩
        obtain ⟨h, hh, g, heq⟩ := hu i0 H' hH'
        exact ⟨h, hh, (p ^ (k1 - k2)) • g, by rw [heq, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hbad.2]⟩
      · rw [if_neg hbad]
        cases hidx : P.idxOf? p with
        | none => exact absurd (List.idxOf?_eq_none_iff.1 hidx hp_mem) id
        | some pIdx =>
          have hpIdx_lt : pIdx < P.length := (List.idxOf?_eq_some_iff.1 hidx).1
          have hPeq : P[pIdx] = p := (List.idxOf?_eq_some_iff.1 hidx).2.1
          have hk2_cases : k2 = 0 ∨ (k1 < k2 ∧ k2 ≤ E) := by
            by_cases h0 : k2 = 0
            · exact Or.inl h0
            · exact Or.inr ⟨by omega, hk2E⟩
          refine realize_transSubPred hP hE hD _ (fun H => HasQuotDimAtLeast p H k1 k2 r) ?_ ?_ ?_ xs Hs henv s
          · intro ⟨u, _, hind⟩
            let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
            let c : Fin r → ℕ := fun j => if j = i0 then 1 else 0
            have hnot := hind c (fun j => by dsimp [c]; split_ifs; exact hp_prime.one_lt; exact hp_prime.pos)
              ⟨i0, by simp [c]⟩
            simp only [c, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ] at hnot
            split_ifs at hnot
            · exact hnot ⟨u i0, trivial, 0, by simp⟩
            · exact hnot ⟨u i0, fun H' hH' => absurd hH' (not_lt_of_ge le_top), 0, by simp⟩
          · intro hbot
            right; refine ⟨p, hp_mem, ?_⟩
            rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp_prime]
            obtain ⟨u, hu, hind⟩ := hbot
            let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
            refine ⟨fun _ => u i0, fun _ H' hH' => ?_, fun c hcp ⟨j, hj⟩ => ?_⟩
            · obtain ⟨h, hh, g, heq⟩ := hu i0 H' hH'
              exact ⟨h, hh, (p ^ (k1 - 1)) • g, by rw [heq, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hk1_pos]⟩
            · simp only [↓reduceIte, Fin.sum_univ_one]
              let c' : Fin r → ℕ := fun i => if i = i0 then c 0 else 0
              have hc0_ne : c 0 ≠ 0 := by rw [show (0 : Fin 1) = j from Subsingleton.elim _ _]; exact hj
              have hnot := hind c' (fun i => by dsimp [c']; split_ifs; exact hcp 0; exact hp_prime.pos)
                ⟨i0, by simp [c', hc0_ne]⟩
              simp only [c', ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ] at hnot
              rintro ⟨h, hh, g, heq⟩
              split_ifs at hnot
              · exact hnot ⟨h, hh, g, heq⟩
              · exact hnot ⟨h, fun H' hH' => ⟨h, le_of_lt hH' _ hh, 0, by simp⟩, g, heq⟩
          · intro x
            rw [decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx_lt x (k1 - 1)
              (if k2 = 0 then E else k2 - 1) (by split_ifs <;> omega), hPeq]
            exact (hasQuotDimAtLeast_iff_sum hp_prime x.val hE k1 k2 hk1_pos hk1E hk2_cases r hrD).symm

/-- **Main Spine Translation Theorem**: for any nontrivial OAG `G` and group-QF `φ : OAGForm 0 m`,
    `(transOAG P E D φ).Realize (oagSpineCol P E D) xs ↔ φ.Realize Fin.elim0 Hs`! -/
theorem realize_transOAG {P : List ℕ} (hP : ∀ p ∈ P, p.Prime)
    {E D : ℕ} (hE : 1 ≤ E) (hD : 1 ≤ D) :
    ∀ {m : ℕ} (φ : OAGForm 0 m),
      φ.isGroupQF = true → φ.primesValid → φ.quotDimValid →
      (∀ p ∈ φ.spinePrimes, p ∈ P) → φ.spineMaxE ≤ E → φ.spineMaxD ≤ D →
      ∀ (xs : Fin m → OAGSpine G P) (Hs : Fin m → CSub G),
        (∀ i : Fin m, (xs i.rev).val = Hs i) →
        ((transOAG P E D φ).Realize (oagSpineCol P E D) xs ↔ φ.Realize Fin.elim0 Hs)
  | _, .atom a, _, hp, hq, hsub, hEa, hDa, xs, Hs, henv =>
    by simpa [transOAG, OAGForm.Realize] using realize_transAtom hP hE hD a hp hq hsub hEa hDa xs Hs henv
  | _, .falsum, _, _, _, _, _, _, _, _, _ => by simp [transOAG, COForm.Realize, OAGForm.Realize]
  | _, .imp φ ψ, hqf, hp, hq, hsub, hEa, hDa, xs, Hs, henv => by
    simp only [OAGForm.isGroupQF, Bool.and_eq_true] at hqf
    simp only [OAGForm.spineMaxE, OAGForm.spineMaxD, max_le_iff] at hEa hDa
    simp only [transOAG, COForm.Realize, OAGForm.Realize]
    rw [realize_transOAG hP hE hD φ hqf.1 hp.1 hq.1 (fun p h => hsub p (by simp [OAGForm.spinePrimes, h])) hEa.1 hDa.1 xs Hs henv,
        realize_transOAG hP hE hD ψ hqf.2 hp.2 hq.2 (fun p h => hsub p (by simp [OAGForm.spinePrimes, h])) hEa.2 hDa.2 xs Hs henv]
  | _, .exG _, hqf, _, _, _, _, _, _, _, _ => by simp [OAGForm.isGroupQF] at hqf
  | m, .exS p φ, hqf, hp, hq, hsub, hEa, hDa, xs, Hs, henv => by
    have hp_mem : p ∈ P := hsub p (by simp [OAGForm.spinePrimes])
    have hp_prime : p.Prime := hP p hp_mem
    have hcol := fun x : OAGSpine G P => colorSpecAt_oagSpineCol (G := G) hP hE hD x
    simp only [transOAG, OAGForm.Realize]
    cases hidx : P.idxOf? p with
    | none => exact absurd (List.idxOf?_eq_none_iff.1 hidx hp_mem) id
    | some pIdx =>
      have hpIdx_lt : pIdx < P.length := (List.idxOf?_eq_some_iff.1 hidx).1
      have hPeq : P[pIdx] = p := (List.idxOf?_eq_some_iff.1 hidx).2.1
      simp only [COForm.Realize, COFormExt.realize_and, COFormExt.realize_colIn, mem_colorsWhere_iff]
      have henv' : ∀ (a : OAGSpine G P) (i : Fin (m + 1)),
          (Fin.snoc (α := fun _ => OAGSpine G P) xs a i.rev).val =
            Fin.cons (α := fun _ => CSub G) a.val Hs i := fun a i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Fin.rev_zero, Fin.snoc_last]
        · simp [Fin.rev_succ, Fin.snoc_castSucc, henv j]
      constructor
      · rintro ⟨a, ha_dim, hφ⟩
        rw [Fin.snoc_last, hcol, decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx_lt a 0 E (le_refl E), hPeq] at ha_dim
        have hdim1 : HasJumpDimAtLeast p a.val 1 := by
          rw [hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp_prime]
          exact (hasQuotDimAtLeast_iff_sum hp_prime a.val hE 1 0 (le_refl 1) hE (Or.inl rfl) 1 hD).2
            (by simpa using ha_dim)
        exact ⟨a.val, hdim1, (realize_transOAG hP hE hD φ hqf hp.2 hq
          (fun q h => hsub q (by simp [OAGForm.spinePrimes, h])) hEa hDa
          (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)).1 hφ⟩
      · rintro ⟨H, hdim1, hφ⟩
        let a : OAGSpine G P := ⟨H, Or.inr ⟨p, hp_mem, hdim1⟩⟩
        refine ⟨a, ?_, (realize_transOAG hP hE hD φ hqf hp.2 hq
          (fun q h => hsub q (by simp [OAGForm.spinePrimes, h])) hEa hDa
          (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)).2 hφ⟩
        rw [Fin.snoc_last, hcol, decide_eq_true_eq, sumDelta_oagSpineColorSpec hP hE hpIdx_lt a 0 E (le_refl E), hPeq]
        have hq1 := (hasJumpDimAtLeast_iff_hasQuotDimAtLeast hp_prime a.val 1).1 hdim1
        simpa using (hasQuotDimAtLeast_iff_sum hp_prime a.val hE 1 0 (le_refl 1) hE (Or.inl rfl) 1 hD).1 hq1
  | m, .exJ φ, hqf, hp, hq, hsub, hEa, hDa, xs, Hs, henv => by
    have hcol := fun x : OAGSpine G P => colorSpecAt_oagSpineCol (G := G) hP hE hD x
    simp only [transOAG, COForm.Realize, COFormExt.realize_and, COFormExt.realize_colIn,
      mem_colorsWhere_iff, OAGForm.Realize]
    have henv' : ∀ (a : OAGSpine G P) (i : Fin (m + 1)),
        (Fin.snoc (α := fun _ => OAGSpine G P) xs a i.rev).val =
          Fin.cons (α := fun _ => CSub G) a.val Hs i := fun a i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.rev_zero, Fin.snoc_last]
      · simp [Fin.rev_succ, Fin.snoc_castSucc, henv j]
    constructor
    · rintro ⟨a, ha_J, hφ⟩
      rw [Fin.snoc_last, hcol] at ha_J
      have hJ : IsJump a.val := by simpa [oagSpineColorSpec] using ha_J
      exact ⟨a.val, hJ, (realize_transOAG hP hE hD φ hqf hp hq hsub hEa hDa
        (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)).1 hφ⟩
    · rintro ⟨H, hJ, hφ⟩
      let a : OAGSpine G P := ⟨H, Or.inl hJ⟩
      refine ⟨a, ?_, (realize_transOAG hP hE hD φ hqf hp hq hsub hEa hDa
        (Fin.snoc xs a) (Fin.cons a.val Hs) (henv' a)).2 hφ⟩
      rw [Fin.snoc_last, hcol]; simp [oagSpineColorSpec]; exact hJ

end TransCorrect

/-- Direct computable evaluation of a closed `OAGForm n m` (group-QF) in the trivial group `{0}`! -/
def evalTrivialOAGAtom {n m : ℕ} : OAGAtom n m → Bool
  | .eq0 _ => true
  | .lt0 _ => false
  | .congr _ _ k _ _ => k == 0
  | .congrPlus _ _ _ _ => true
  | .congrPlusMod _ _ _ _ _ => true
  | .discPos _ _ _ => false
  | .subLt _ _ => false
  | .subEq _ _ => true
  | .isDisc _ => false
  | .hasDim _ _ _ r => r == 0
  | .hasJumpDim _ _ r => r == 0
  | .hasQuotDim _ _ _ _ r => r == 0

def evalTrivialOAG : ∀ {n m : ℕ}, OAGForm n m → Bool
  | _, _, .atom a => evalTrivialOAGAtom a
  | _, _, .falsum => false
  | _, _, .imp φ ψ => !evalTrivialOAG φ || evalTrivialOAG ψ
  | _, _, .exG _ => false
  | _, _, .exS _ _ => false
  | _, _, .exJ _ => false

theorem evalTrivialOAG_iff {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [Subsingleton G] (φ : OAGForm 0 0) (hqf : φ.isGroupQF = true) (hp : φ.primesValid) :
    evalTrivialOAG φ = true ↔ φ.Realize (G := G) Fin.elim0 Fin.elim0 := by
  have hbot_eq_top : ∀ H : CSub G, H = ⊥ := fun H => by
    ext x; simp [Subsingleton.elim x 0, H.zero_mem, CSub.zero_mem]
  have hno_jump : ∀ H : CSub G, ¬ IsJump H := fun H ⟨d, hd, _⟩ => hd (Subsingleton.elim d 0)
  have hno_step : ∀ H : CSub G, ¬ IsDiscreteAt H := fun H ⟨st, hst⟩ =>
    ne_of_gt hst.1 (Subsingleton.elim st 0)
  have hno_jdim : ∀ p (H : CSub G), ¬ HasJumpDimAtLeast p H 1 := fun p H ⟨u, hu, _⟩ =>
    (hu 0).1 ⟨0, by simp [Subsingleton.elim (u 0) 0]⟩
  match φ with
  | .atom a =>
    cases a with
    | eq0 t => simp [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, Subsingleton.elim _ (0 : G)]
    | lt0 t => simp [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, Subsingleton.elim _ (0 : G)]
    | congr t s k p e =>
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, beq_iff_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte, true_iff]
        split_ifs
        · rw [Subsingleton.elim (t.eval Fin.elim0) (0 : G)]; exact CSub.zero_mem _
        · exact ⟨0, CSub.zero_mem _, 0, Subsingleton.elim _ _⟩
      · simp only [hk0, ↓reduceIte, false_iff]
        split_ifs
        · rintro ⟨st, hst, _⟩; exact hno_step _ ⟨st, hst⟩
        · rintro ⟨st, hst, _⟩; exact hno_step _ ⟨st, hst⟩
    | congrPlus t s p e =>
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, true_iff]
      intro H' hH'; rw [hbot_eq_top H', hbot_eq_top (s.eval _)] at hH'; exact absurd hH' (lt_irrefl _)
    | congrPlusMod t s p k e =>
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, true_iff]
      by_cases he0 : e = 0
      · simp [he0]
      · simp only [he0, ↓reduceIte]
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; exact ⟨0, CSub.zero_mem _, 0, Subsingleton.elim _ _⟩
        · simp only [hk0, ↓reduceIte]
          exact ⟨0, fun H' hH' => by rw [hbot_eq_top H', hbot_eq_top (s.eval _)] at hH'; exact absurd hH' (lt_irrefl _),
            0, Subsingleton.elim _ _⟩
    | discPos t s k =>
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, Bool.false_eq_true, false_iff]
      split_ifs
      · intro ⟨hpos, _⟩
        rw [Subsingleton.elim (t.eval Fin.elim0) (0 : G)] at hpos
        exact lt_irrefl (0 : G) hpos
      · rintro ⟨st, hst, _⟩; exact hno_step _ ⟨st, hst⟩
    | subLt s1 s2 =>
      simp [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, hbot_eq_top (s1.eval _), hbot_eq_top (s2.eval _)]
    | subEq s1 s2 =>
      simp [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, hbot_eq_top (s1.eval _), hbot_eq_top (s2.eval _)]
    | isDisc s =>
      simp [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, hno_step]
    | hasDim p s1 s2 r =>
      have hpp : p.Prime := hp
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, beq_iff_eq]
      constructor
      · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
      · intro ⟨u, _, hind⟩; by_contra hr0
        let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
        exact hind (fun j => if j = i0 then 1 else 0)
          (fun j => by split_ifs; exact hpp.one_lt; exact hpp.pos)
          ⟨i0, by simp⟩ ⟨0, CSub.zero_mem _, 0, Subsingleton.elim _ _⟩
    | hasJumpDim p s r =>
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, beq_iff_eq]
      constructor
      · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ ⟨i, _⟩ => i.elim0⟩
      · intro ⟨u, hu, _⟩; by_contra hr0
        exact (hu ⟨0, Nat.pos_of_ne_zero hr0⟩).1 ⟨0, Subsingleton.elim _ _⟩
    | hasQuotDim p s k1 k2 r =>
      have hpp : p.Prime := hp
      simp only [evalTrivialOAG, evalTrivialOAGAtom, OAGForm.Realize, OAGAtom.Realize, beq_iff_eq]
      constructor
      · rintro rfl; exact hasQuotDimAtLeast_zero p _ k1 k2
      · intro ⟨u, _, hind⟩; by_contra hr0
        let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
        have hnot := hind (fun j => if j = i0 then 1 else 0)
          (fun j => by split_ifs; exact hpp.one_lt; exact hpp.pos) ⟨i0, by simp⟩
        split_ifs at hnot
        · exact hnot ⟨0, CSub.zero_mem _, 0, Subsingleton.elim _ _⟩
        · exact hnot ⟨0, fun H' hH' => by rw [hbot_eq_top H', hbot_eq_top (s.eval _)] at hH'; exact absurd hH' (lt_irrefl _),
            0, Subsingleton.elim _ _⟩
  | .falsum => simp [evalTrivialOAG, OAGForm.Realize]
  | .imp φ ψ =>
    simp only [OAGForm.isGroupQF, Bool.and_eq_true] at hqf
    simp only [evalTrivialOAG, Bool.or_eq_true, Bool.not_eq_true', OAGForm.Realize]
    rw [← evalTrivialOAG_iff φ hqf.1 hp.1, ← evalTrivialOAG_iff ψ hqf.2 hp.2]
    cases evalTrivialOAG φ <;> cases evalTrivialOAG ψ <;> simp
  | .exG _ => simp [OAGForm.isGroupQF] at hqf
  | .exS p φ =>
    simp only [evalTrivialOAG, Bool.false_eq_true, OAGForm.Realize, false_iff, not_exists, not_and]
    intro H hdim _; exact hno_jdim p H hdim
  | .exJ φ =>
    simp only [evalTrivialOAG, Bool.false_eq_true, OAGForm.Realize, false_iff, not_exists, not_and]
    intro H hJ _; exact hno_jump H hJ

end FODecide.OrderedAbelianGroups
