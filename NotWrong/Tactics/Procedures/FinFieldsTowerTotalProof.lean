/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerBoolProof3

/-!
# Total Stratification Extension & `ModelsCovRange`

Proves:
1. `TowerStrat.ModelsCovRange`, `towerStratBot_modelsCovRange`, `towerOrStrat_modelsCovRange`,
   `foldl_towerOrStrat_modelsCovRange`, `raiseThreshold_modelsCovRange`.
2. `elemDefinedAt_imp_elemDenoms_ne_zero`, `towerDenoms_valid`.
3. `complementBaseTower_spec` and `extendToTotalStrat_modelsCovRange`.
-/

@[expose] public section

namespace FODecide.FinFields

private lemma foldl_max_le {α : Type} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => by simp at h⟩
  | cons a rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'

private lemma concatWithH_height_le {α : Type} (xs : List (ℕ × List α)) :
    ∀ x ∈ xs, x.1 ≤ (concatWithH xs).1 := by
  simpa [concatWithH] using (foldl_max_le (Prod.fst : ℕ × List α → ℕ) xs 1).2

/-! ## Section 1: `TowerStrat.ModelsCovRange` & Disjunction Folding -/

/-- Sandwiched stratification modeling invariant: every stratum is WF, `CoverDefinedOfNZ`,
has height `≤ S.threshold`, covers every point `a : Fin n → K` with `TowerDefinedAt`, and
on every stratum `st.Holds a` lies between `P_lo K hK a` and `P_hi K hK a`. -/
def TowerStrat.ModelsCovRange {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} (S : TowerStrat α₀ n)
    (P_lo P_hi : (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop) : Prop :=
  (∀ st ∈ S.strata, TowerStratumWF M₀ st ∧ CoverDefinedOfNZ engM st ∧
    towerStratumHeight eng.elemHeight st ≤ S.threshold) ∧
  ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
    S.threshold ≤ bound → ∀ (a : Fin n → K),
    (∃ st ∈ S.strata, st.PointOn engM hK a ∧ TowerDefinedAt engM hK st.tower a) ∧
    (∀ st ∈ S.strata, st.PointOn engM hK a →
      (P_lo K hK a → st.Holds engM hK a) ∧ (st.Holds engM hK a → P_hi K hK a))

lemma TowerStrat.ModelsCovRange.toModelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {S : TowerStrat α₀ n}
    {P : (K : Type) → [Field K] → [Fintype K] → (Fin n → K) → Prop}
    (h : S.ModelsCovRange engM (fun K _ _ _ _ a => P K a) (fun K _ _ _ _ a => P K a)) :
    S.ModelsCov engM P :=
  ⟨h.1, fun K _ _ bound hK hb a =>
    ⟨(h.2 K hK hb a).1, fun st hst hpt =>
      ⟨((h.2 K hK hb a).2 st hst hpt).2, ((h.2 K hK hb a).2 st hst hpt).1⟩⟩⟩

lemma TowerStrat.ModelsCovRange.weaken {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {S : TowerStrat α₀ n}
    {P_lo P_hi Q_lo Q_hi : (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop}
    (h : S.ModelsCovRange engM P_lo P_hi)
    (hlo : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      S.threshold ≤ bound → ∀ a, Q_lo K hK a → P_lo K hK a)
    (hhi : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      S.threshold ≤ bound → ∀ a, P_hi K hK a → Q_hi K hK a) :
    S.ModelsCovRange engM Q_lo Q_hi :=
  ⟨h.1, fun K _ _ bound hK hb a =>
    ⟨(h.2 K hK hb a).1, fun st hst hpt =>
      ⟨fun hq => ((h.2 K hK hb a).2 st hst hpt).1 (hlo K hK hb a hq),
       fun hh => hhi K hK hb a (((h.2 K hK hb a).2 st hst hpt).2 hh)⟩⟩⟩

lemma raiseThreshold_modelsCovRange {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {S : TowerStrat α₀ n} {P_lo P_hi}
    (h : S.ModelsCovRange engM P_lo P_hi) (hExtra : ℕ) :
    ({ S with threshold := max S.threshold hExtra } : TowerStrat α₀ n).ModelsCovRange engM P_lo P_hi :=
  ⟨fun st hst => ⟨(h.1 st hst).1, (h.1 st hst).2.1, le_trans (h.1 st hst).2.2 (le_max_left _ _)⟩,
   fun K _ _ bound hK hb a => h.2 K hK (le_trans (le_max_left _ _) hb) a⟩

lemma towerStratBot_modelsCovRange {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1) (n : ℕ) :
    (towerStratBot eng.K₀ n).ModelsCovRange engM (fun _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ => False) := by
  have h := towerStratBot_modelsCov engM h01 n
  exact ⟨h.1, fun K _ _ bound hK hb a =>
    ⟨(h.2 K hK hb a).1, fun st hst hpt =>
      ⟨((h.2 K hK hb a).2 st hst hpt).mpr, ((h.2 K hK hb a).2 st hst hpt).mp⟩⟩⟩

lemma towerOrStrat_modelsCovRange {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} {S₁ S₂ : TowerStrat α₀ n} {P_lo₁ P_hi₁ P_lo₂ P_hi₂}
    (h₁ : S₁.ModelsCovRange engM P_lo₁ P_hi₁) (h₂ : S₂.ModelsCovRange engM P_lo₂ P_hi₂) :
    (towerOrStrat eng S₁ S₂).ModelsCovRange engM
      (fun K _ _ _ hK a => P_lo₁ K hK a ∨ P_lo₂ K hK a)
      (fun K _ _ _ hK a => P_hi₁ K hK a ∨ P_hi₂ K hK a) := by
  dsimp only [towerOrStrat, combineTowerStrat]
  let pairs := S₁.strata.flatMap fun st₁ => S₂.strata.map fun st₂ => intersectTowerStrata eng false st₁ st₂
  have hmem_pair : ∀ st' ∈ (concatWithH pairs).2,
      ∃ st₁ ∈ S₁.strata, ∃ st₂ ∈ S₂.strata,
        st' ∈ (intersectTowerStrata eng false st₁ st₂).2 ∧
        (intersectTowerStrata eng false st₁ st₂).1 ≤ (concatWithH pairs).1 := by
    intro st' hst'
    rw [concatWithH_mem] at hst'
    obtain ⟨p, hp_mem, hst'_in⟩ := hst'
    have hh := concatWithH_height_le pairs p hp_mem
    obtain ⟨st₁, hst₁, hp2⟩ := List.mem_flatMap.mp hp_mem
    obtain ⟨st₂, hst₂, rfl⟩ := List.mem_map.mp hp2
    exact ⟨st₁, hst₁, st₂, hst₂, hst'_in, hh⟩
  refine ⟨?_, ?_⟩
  · intro st' hst'
    obtain ⟨st₁, hst₁, st₂, hst₂, hst'_in, _⟩ := hmem_pair st' hst'
    have hi := (intersectTowerStrata_spec engM hF₀_frob false st₁ st₂
      (h₁.1 st₁ hst₁).1 (h₁.1 st₁ hst₁).2.1 (h₂.1 st₂ hst₂).1 (h₂.1 st₂ hst₂).2.1).1 st' hst'_in
    exact ⟨hi.1, hi.2.1,
      le_trans ((foldl_max_le _ (concatWithH pairs).2 (concatWithH pairs).1).2 st' hst') (le_max_right _ _)⟩
  · intro K _ _ bound hK hb a
    have hb1 : S₁.threshold ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
    have hb2 : S₂.threshold ≤ bound := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
    have hAll_le : (concatWithH pairs).1 ≤ bound :=
      le_trans (foldl_max_le _ (concatWithH pairs).2 (concatWithH pairs).1).1 (le_trans (le_max_right _ _) hb)
    constructor
    · obtain ⟨st₁, hst₁, hpt1, hdef1⟩ := (h₁.2 K hK hb1 a).1
      obtain ⟨st₂, hst₂, hpt2, hdef2⟩ := (h₂.2 K hK hb2 a).1
      have hp_mem : intersectTowerStrata eng false st₁ st₂ ∈ pairs :=
        List.mem_flatMap.mpr ⟨st₁, hst₁, List.mem_map.mpr ⟨st₂, hst₂, rfl⟩⟩
      have hb_i : max (towerStratumHeight eng.elemHeight st₁) (intersectTowerStrata eng false st₁ st₂).1 ≤ bound :=
        max_le (le_trans (h₁.1 st₁ hst₁).2.2 hb1)
          (le_trans (concatWithH_height_le pairs _ hp_mem) hAll_le)
      obtain ⟨st', hst'_in, hpt', hdef'⟩ := ((intersectTowerStrata_spec engM hF₀_frob false st₁ st₂
        (h₁.1 st₁ hst₁).1 (h₁.1 st₁ hst₁).2.1 (h₂.1 st₂ hst₂).1 (h₂.1 st₂ hst₂).2.1).2 K hK hb_i a).2
        hpt1 hdef1 hpt2 hdef2
      exact ⟨st', concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩, hpt', hdef'⟩
    · intro st' hst' hpt'
      obtain ⟨st₁, hst₁, st₂, hst₂, hst'_in, hp_le⟩ := hmem_pair st' hst'
      have hb_i : max (towerStratumHeight eng.elemHeight st₁) (intersectTowerStrata eng false st₁ st₂).1 ≤ bound :=
        max_le (le_trans (h₁.1 st₁ hst₁).2.2 hb1) (le_trans hp_le hAll_le)
      obtain ⟨hpt1, hpt2, hiff⟩ := ((intersectTowerStrata_spec engM hF₀_frob false st₁ st₂
        (h₁.1 st₁ hst₁).1 (h₁.1 st₁ hst₁).2.1 (h₂.1 st₂ hst₂).1 (h₂.1 st₂ hst₂).2.1).2 K hK hb_i a).1 st' hst'_in hpt'
      simp only [Bool.false_eq_true, ↓reduceIte] at hiff
      have h1 := (h₁.2 K hK hb1 a).2 st₁ hst₁ hpt1
      have h2 := (h₂.2 K hK hb2 a).2 st₂ hst₂ hpt2
      exact ⟨fun hlo => hiff.mpr (hlo.elim (fun h => Or.inl (h1.1 h)) (fun h => Or.inr (h2.1 h))),
             fun hh => (hiff.mp hh).elim (fun h => Or.inl (h1.2 h)) (fun h => Or.inr (h2.2 h))⟩

lemma foldl_towerOrStrat_modelsCovRange {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} (Ss : List (TowerStrat α₀ n))
    (P_lo P_hi : TowerStrat α₀ n → (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop)
    (hSs : ∀ S ∈ Ss, S.ModelsCovRange engM (P_lo S) (P_hi S))
    (S₀ : TowerStrat α₀ n)
    (P_lo₀ P_hi₀ : (K : Type) → [Field K] → [Fintype K] → {bound : ℕ} →
      engM.validFinField K bound → (Fin n → K) → Prop)
    (hS₀ : S₀.ModelsCovRange engM P_lo₀ P_hi₀) :
    (Ss.foldl (towerOrStrat eng) S₀).ModelsCovRange engM
      (fun K _ _ _ hK a => P_lo₀ K hK a ∨ ∃ S ∈ Ss, P_lo S K hK a)
      (fun K _ _ _ hK a => P_hi₀ K hK a ∨ ∃ S ∈ Ss, P_hi S K hK a) := by
  induction Ss generalizing S₀ P_lo₀ P_hi₀ with
  | nil =>
      exact hS₀.weaken
        (fun _ _ _ _ _ _ _ h => h.elim id (fun ⟨_, h, _⟩ => by cases h))
        (fun _ _ _ _ _ _ _ h => Or.inl h)
  | cons S rest ih =>
      simp only [List.foldl_cons]
      have hOr := towerOrStrat_modelsCovRange engM hF₀_frob hS₀ (hSs S (List.mem_cons_self ..))
      have hRes := ih (fun S' hS' => hSs S' (List.mem_cons_of_mem _ hS')) (towerOrStrat eng S₀ S) _ _ hOr
      refine hRes.weaken ?_ ?_
      · intro K _ _ bound hK _ a h
        rcases h with h0 | ⟨S', hS', hP⟩
        · exact Or.inl (Or.inl h0)
        · rcases List.mem_cons.mp hS' with rfl | hS''
          · exact Or.inl (Or.inr hP)
          · exact Or.inr ⟨S', hS'', hP⟩
      · intro K _ _ bound hK _ a h
        rcases h with (h0 | h1) | ⟨S', hS', hP⟩
        · exact Or.inl h0
        · exact Or.inr ⟨S, List.mem_cons_self .., h1⟩
        · exact Or.inr ⟨S', List.mem_cons_of_mem _ hS', hP⟩

/-! ## Section 2: Public `TowerSpec` Inversion, Lifting, and `towerDenoms` -/

lemma towerSpec_free_inv {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} {hB' : TowerWF M₀ B' F' M'}
    {a : Fin (n + 1) → K} {R : Subring (RatFunc F')} {φ : R →+* K}
    (hsp : TowerSpec engM hK (TowerWF.free hB') a R φ) :
    ∃ (R' : Subring F') (φ' : R' →+* K), TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' := by
  have aux : ∀ {F : Type} [Field F] {M : CompFieldModel ((BaseTower.free B').field eng.K₀) F}
      (hB : TowerWF M₀ (.free B') F M) {R : Subring F} {φ : R →+* K},
      TowerSpec engM hK hB a R φ →
      ∃ (R' : Subring F') (φ' : R' →+* K), TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' := by
    intro F _ M hB R φ hsp0
    cases hsp0 with
    | @free _ _ _ F0 _ M0 hB0 _ R0 φ0 hsp0' =>
        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB0; cases hinst; cases hM
        exact ⟨R0, φ0, hsp0'⟩
  exact aux (TowerWF.free hB') hsp

lemma towerSpec_alg_inv {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} {hB' : TowerWF M₀ B' F' M'}
    {g : Poly (s'.Elem α₀)} {hg_v : M'.PolyValid g}
    {hg_mon : (M'.polyToF g).Monic} {hg_irred : Irreducible (M'.polyToF g)}
    [Fact (Irreducible (M'.polyToF g))]
    {hg_sep : (M'.polyToF g).Separable} {e₂ : ℕ}
    {a : Fin (n + 1) → K} {R : Subring (AdjoinRoot (M'.polyToF g))} {φ : R →+* K}
    (hsp : TowerSpec engM hK (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e₂) a R φ) :
    ∃ (R' : Subring F') (φ' : R' →+* K),
      TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
      ∃ (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R'),
        (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e₂ (a 0)) = 0 := by
  have aux : ∀ {F : Type} [Field F] {M : CompFieldModel ((BaseTower.alg B' g e₂).field eng.K₀) F}
      (hB : TowerWF M₀ (.alg B' g e₂) F M) {R : Subring F} {φ : R →+* K},
      TowerSpec engM hK hB a R φ →
      ∃ (R' : Subring F') (φ' : R' →+* K),
        TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
        ∃ (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R'),
          (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e₂ (a 0)) = 0 := by
    intro F _ M hB R φ hsp0
    cases hsp0 with
    | @alg _ _ _ F0 _ M0 hB0 _ _ _ _ _ _ _ R0 φ0 hsp0' hg_R hroot =>
        obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB0; cases hinst; cases hM
        exact ⟨R0, φ0, hsp0', hg_R, hroot⟩
  exact aux (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep e₂) hsp

lemma liftFree_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F} (_hB : TowerWF M₀ B F M)
    (x : s.Elem α₀) (hx : M.valid x) :
    (ratFuncModel M).valid (B.liftFree K₀ x) :=
  ⟨M.polyValid_C hx, M.polyValid_one, by dsimp only [BaseTower.liftFree, rfC]; rw [M.polyToF_one]; exact one_ne_zero⟩

lemma liftFree_toF {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F} (_hB : TowerWF M₀ B F M)
    (x : s.Elem α₀) (hx : M.valid x) :
    (ratFuncModel M).toF (B.liftFree K₀ x) = algebraMap F (RatFunc F) (M.toF x) := by
  dsimp only [ratFuncModel, BaseTower.liftFree, rfC]
  rw [M.polyToF_C hx, M.polyToF_one, map_one, div_one]; rfl

lemma liftFree_spec_eq {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K} (_hsp : TowerSpec engM hK hB a R φ)
    (x₀ : K) (u : s.Elem α₀) (hu : M.valid u) (hu_R : M.toF u ∈ R)
    (hl_R : (ratFuncModel M).toF (B.liftFree eng.K₀ u) ∈ ratFuncSpecSubring φ x₀) :
    ratFuncSpecHom φ x₀ ⟨(ratFuncModel M).toF (B.liftFree eng.K₀ u), hl_R⟩ = φ ⟨M.toF u, hu_R⟩ := by
  have hmem := ratFuncSpecHom_C φ x₀ hu_R
  have hsub : (⟨(ratFuncModel M).toF (B.liftFree eng.K₀ u), hl_R⟩ : ratFuncSpecSubring φ x₀) =
      ⟨algebraMap F (RatFunc F) (M.toF u), hmem.1⟩ := Subtype.ext (liftFree_toF hB u hu)
  rw [hsub]; exact hmem.2

lemma liftAlg_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F} (_hB : TowerWF M₀ B F M)
    {g : Poly (s.Elem α₀)} (hg_v : M.PolyValid g) (hg_irred : Irreducible (M.polyToF g))
    [Fact (Irreducible (M.polyToF g))] (x : s.Elem α₀) (hx : M.valid x) :
    (M.extFieldModel g hg_v).valid (B.liftAlg K₀ x) :=
  ⟨M.polyValid_C hx, Or.inr (by dsimp only [BaseTower.liftAlg]; rw [M.polyToF_C hx, Polynomial.natDegree_C]; exact hg_irred.natDegree_pos)⟩

lemma liftAlg_toF {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s}
    {F : Type} [Field F] {M : CompFieldModel (B.field K₀) F} (_hB : TowerWF M₀ B F M)
    {g : Poly (s.Elem α₀)} (hg_v : M.PolyValid g)
    [Fact (Irreducible (M.polyToF g))] (x : s.Elem α₀) (hx : M.valid x) :
    (M.extFieldModel g hg_v).toF (B.liftAlg K₀ x) = AdjoinRoot.of (M.polyToF g) (M.toF x) := by
  dsimp only [CompFieldModel.extFieldModel, BaseTower.liftAlg]
  rw [M.polyToF_C hx]; rfl

private lemma specLocHom_mem_of_eq {F K : Type*} [Field F] [Field K] {R : Subring F} (ψ : R →+* K)
    {x y : F} (hxy : x = y) {hy : y ∈ R} {c : K} (hψ : ψ ⟨y, hy⟩ = c) :
    ∃ h_R : x ∈ specLocSubring ψ, specLocHom ψ ⟨x, h_R⟩ = c := by
  subst hxy
  obtain ⟨hloc, heq⟩ := specLocHom_mem ψ hy
  exact ⟨hloc, heq.trans hψ⟩

set_option maxHeartbeats 600000 in
lemma liftAlg_spec_mem_eq {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {K : Type} [Field K]
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M)
    {g : Poly (s.Elem α₀)} {hg_v : M.PolyValid g} {hg_mon : (M.polyToF g).Monic}
    [Fact (Irreducible (M.polyToF g))]
    {R' : Subring F} (φ' : R' →+* K)
    {hg_R' : ∀ j, (M.polyToF g).coeff j ∈ R'} {y₀ : K}
    (hg_root' : (polyMapSubring φ' (M.polyToF g) hg_R').eval y₀ = 0)
    (u : s.Elem α₀) (hu : M.valid u) (hu_R' : M.toF u ∈ R') :
    ∃ h_R : (M.extFieldModel g hg_v).toF (B.liftAlg eng.K₀ u) ∈
        specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R' hg_root'),
      specLocHom (adjoinRootSpecHom φ' hg_mon hg_R' hg_root')
        ⟨(M.extFieldModel g hg_v).toF (B.liftAlg eng.K₀ u), h_R⟩ = φ' ⟨M.toF u, hu_R'⟩ := by
  obtain ⟨hof_mem, hof_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R' hg_root' hu_R'
  exact specLocHom_mem_of_eq (adjoinRootSpecHom φ' hg_mon hg_R' hg_root')
    (liftAlg_toF hB hg_v u hu) hof_eq

private lemma polyMapSubring_polyX_sep {α : Type} {K_c : CompField α} {F K : Type*}
    [Field F] [Field K] {M : CompFieldModel K_c F} {R : Subring F} (φ : R →+* K)
    (hX_R : ∀ j, (M.polyToF (polyX K_c)).coeff j ∈ R) :
    (polyMapSubring φ (M.polyToF (polyX K_c)) hX_R).Separable := by
  have hpx : polyMapSubring φ (M.polyToF (polyX K_c)) hX_R = Polynomial.X := by
    ext j; rw [polyMapSubring_coeff, Polynomial.coeff_X]
    by_cases hj : 1 = j
    · have hs : (⟨(M.polyToF (polyX K_c)).coeff j, hX_R j⟩ : R) = 1 :=
        Subtype.ext (by dsimp; rw [M.polyToF_X, Polynomial.coeff_X, if_pos hj])
      rw [hs, map_one, if_pos hj]
    · have hs : (⟨(M.polyToF (polyX K_c)).coeff j, hX_R j⟩ : R) = 0 :=
        Subtype.ext (by dsimp; rw [M.polyToF_X, Polynomial.coeff_X, if_neg hj])
      rw [hs, map_zero, if_neg hj]
  rw [hpx]; exact Polynomial.separable_X

lemma towerDenoms_valid {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field eng.K₀) F},
      TowerWF M₀ B F M →
      ∀ d ∈ towerDenoms eng.K₀ B, M.valid d ∧ M.toF d ≠ 0 := by
  intro n s B F _ M hB
  induction hB with
  | base => intro _ h; cases h
  | @free n' s' B' F' _ M' hB' ih =>
      intro d hd
      simp only [towerDenoms, List.mem_map] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := hd
      obtain ⟨hv, hne⟩ := ih d₀ hd₀
      refine ⟨liftFree_valid hB' d₀ hv, ?_⟩
      rw [liftFree_toF hB' d₀ hv]
      exact (map_ne_zero (algebraMap F' (RatFunc F'))).mpr hne
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep e ih =>
      intro d hd
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      simp only [towerDenoms, List.mem_map, List.mem_append] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := hd
      have ⟨hv, hne⟩ : M'.valid d₀ ∧ M'.toF d₀ ≠ 0 := by
        rcases hd₀ with h1 | h2
        · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp h1
          exact elemDenoms_valid hB' c (hg_v c hc) d₀ hd'
        · exact ih d₀ h2
      refine ⟨liftAlg_valid hB' hg_v hg_irred d₀ hv, ?_⟩
      rw [liftAlg_toF hB' hg_v d₀ hv]
      exact (map_ne_zero (AdjoinRoot.of (M'.polyToF g))).mpr hne

/-! ## Section 3: `complementBaseTower_spec` and `extendToTotalStrat_modelsCovRange` -/

lemma liftFree_trivialStratum_wf {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M)
    (nz : List (s.Elem α₀)) (hnz_v : ∀ u ∈ nz, M.valid u) (hnz_ne : ∀ u ∈ nz, M.toF u ≠ 0)
    (b : Bool) :
    TowerStratumWFAt M₀
      (trivialTowerStratum eng.K₀ (.free B) (nz.map (B.liftFree eng.K₀)) b)
      (RatFunc F) (ratFuncModel M) := by
  refine trivialTowerStratum_wf (TowerWF.free hB) ?_ ?_ b
  · intro u hu; obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    exact liftFree_valid hB u₀ (hnz_v u₀ hu₀)
  · intro u hu; obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    rw [liftFree_toF hB u₀ (hnz_v u₀ hu₀)]
    exact (map_ne_zero (algebraMap F (RatFunc F))).mpr (hnz_ne u₀ hu₀)

lemma liftFree_trivialStratum_pointOn_iff {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M)
    (nz : List (s.Elem α₀)) (hnz_v : ∀ u ∈ nz, M.valid u) (b : Bool) (a : Fin (n + 1) → K) :
    (trivialTowerStratum eng.K₀ (.free B) (nz.map (B.liftFree eng.K₀)) b).PointOn engM hK a ↔
      (trivialTowerStratum eng.K₀ B nz b).PointOn engM hK (a ∘ Fin.succ) := by
  constructor
  · intro hpt
    obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, _⟩ := hpt
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (TowerWF.free hB) hB2; cases hinst; cases hM
    obtain ⟨R', φ', hsp'⟩ := towerSpec_free_inv hsp2
    obtain ⟨rfl, hφ2⟩ := TowerSpec.det hsp2 (TowerSpec.free hsp'); cases hφ2
    obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp'
    have hcov_def : ∀ c ∈ polyX (B.field eng.K₀), ElemDefinedAt engM hK B (a ∘ Fin.succ) c := fun c hc => by
      change c ∈ [(B.field eng.K₀).zero, (B.field eng.K₀).one] at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h0_def
      · rw [List.mem_singleton.mp hc']; exact h1_def
    refine ⟨F, inferInstance, M, hB, R', φ', hsp', fun u hu => ?_, hcov_def, ?_,
      poly_mem_subring_of_defined hsp' hcov_def, polyMapSubring_polyX_sep φ' _⟩
    · obtain ⟨hdef_l, hu_R2, hu_ne2⟩ := hnz2 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      have hu_def : ElemDefinedAt engM hK B (a ∘ Fin.succ) u := by
        have h1 := hdef_l.1
        dsimp only [BaseTower.liftFree, rfC, polyC] at h1
        by_cases hzu : (B.field eng.K₀).isZero u = true
        · have hu0 : M.toF u = 0 := (M.isZero_iff (hnz_v u hu)).mp hzu
          exfalso
          have htoF : (ratFuncModel M).toF (B.liftFree eng.K₀ u) = 0 := by
            rw [liftFree_toF hB u (hnz_v u hu), hu0, map_zero]
          exact hu_ne2 (by rw [show (⟨(ratFuncModel M).toF (B.liftFree eng.K₀ u), hu_R2⟩ : ratFuncSpecSubring φ' (a 0)) = 0 from Subtype.ext htoF, map_zero])
        · simp only [hzu, Bool.false_eq_true, ↓reduceIte] at h1
          exact h1 u (List.mem_singleton_self _)
      have hu_R' := ElemDefinedAt.mem_subring hsp' hu_def
      refine ⟨hu_def, hu_R', ?_⟩
      have heq := liftFree_spec_eq hsp' (a 0) u (hnz_v u hu) hu_R' hu_R2
      rwa [← heq]
    · intro g hg c hc; dsimp only [trivialTowerStratum] at hg
      cases hg with | head => cases hc | tail _ h => cases h
  · intro hpt
    obtain ⟨F2, _, M2, hB2, R', φ', hsp', hnz', _⟩ := hpt
    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB hB2; cases hinst; cases hM
    have hsp := TowerSpec.free (a := a) hsp'
    obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp
    have hcov_def : ∀ c ∈ polyX ((BaseTower.free B).field eng.K₀), ElemDefinedAt engM hK (.free B) a c := fun c hc => by
      change c ∈ [((BaseTower.free B).field eng.K₀).zero, ((BaseTower.free B).field eng.K₀).one] at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h0_def
      · rw [List.mem_singleton.mp hc']; exact h1_def
    refine ⟨RatFunc F, inferInstance, ratFuncModel M, TowerWF.free hB, _, _, hsp, fun u hu => ?_,
      hcov_def, ?_, poly_mem_subring_of_defined hsp hcov_def, polyMapSubring_polyX_sep _ _⟩
    · obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hu₀_def, hu₀_R, hu₀_ne⟩ := hnz' u₀ hu₀
      have hlift_def := elemDefinedAt_liftFree B a hu₀_def
      have hlift_R := ElemDefinedAt.mem_subring hsp hlift_def
      refine ⟨hlift_def, hlift_R, ?_⟩
      have heq := liftFree_spec_eq hsp' (a 0) u₀ (hnz_v u₀ hu₀) hu₀_R hlift_R
      exact fun h0 => hu₀_ne (heq.symm.trans h0)
    · intro g hg c hc; dsimp only [trivialTowerStratum] at hg
      cases hg with | head => cases hc | tail _ h => cases h

private lemma polyExpandXPow_mem {α : Type} (K : CompField α) (k : ℕ) :
    ∀ (p : Poly α) {c : α}, c ∈ polyExpandXPow K k p → c = K.zero ∨ c ∈ p
  | [], _, h => by cases h
  | [a], _, h => Or.inr h
  | a :: b :: rest, c, h => by
      simp only [polyExpandXPow, List.mem_cons, List.mem_append, List.mem_replicate] at h
      rcases h with (rfl | ⟨_, rfl⟩) | h'
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
      · rcases polyExpandXPow_mem K k (b :: rest) h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h'')

private lemma polyExpandXPow_valid {α : Type} {K : CompField α} {F : Type} [Field F]
    {M : CompFieldModel K F} (k : ℕ) {p : Poly α} (hp : M.PolyValid p) :
    M.PolyValid (polyExpandXPow K k p) := fun c hc =>
  (polyExpandXPow_mem K k p hc).elim (fun h => h ▸ M.valid_zero) (hp c)

private lemma polyExpandXPow_toF {α : Type} {K : CompField α} {F : Type} [Field F]
    {M : CompFieldModel K F} {k : ℕ} (hk : 1 ≤ k) :
    ∀ (p : Poly α), M.PolyValid p →
      M.polyToF (polyExpandXPow K k p) = (M.polyToF p).comp (Polynomial.X ^ k)
  | [], _ => by simp [polyExpandXPow, CompFieldModel.polyToF]
  | [a], hp => by
      simp only [polyExpandXPow]
      have h1 : M.polyToF [a] = Polynomial.C (M.toF a) := by
        simp [CompFieldModel.polyToF]
      rw [h1, Polynomial.C_comp]
  | a :: b :: rest, hp => by
      have hrest : M.PolyValid (b :: rest) := fun c hc => hp c (List.mem_cons_of_mem _ hc)
      have ih := polyExpandXPow_toF hk (b :: rest) hrest
      have hrep : ∀ (m : ℕ) (q : Poly α),
          M.polyToF (List.replicate m K.zero ++ q) = Polynomial.X ^ m * M.polyToF q := by
        intro m q; induction m with
        | zero => simp
        | succ m' ihm =>
            simp only [List.replicate_succ, List.cons_append]
            change Polynomial.C (M.toF K.zero) + Polynomial.X * M.polyToF (List.replicate m' K.zero ++ q) = _
            rw [M.toF_zero, map_zero, zero_add, ihm, pow_succ']; ring
      have hlhs : M.polyToF (polyExpandXPow K k (a :: b :: rest)) =
          Polynomial.C (M.toF a) + Polynomial.X * M.polyToF (List.replicate (k - 1) K.zero ++ polyExpandXPow K k (b :: rest)) := rfl
      rw [hlhs, hrep, ih]
      have hrhs : M.polyToF (a :: b :: rest) = Polynomial.C (M.toF a) + Polynomial.X * M.polyToF (b :: rest) := rfl
      rw [hrhs, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
      have hk_eq : Polynomial.X * (Polynomial.X : Polynomial F) ^ (k - 1) = Polynomial.X ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      rw [← mul_assoc, hk_eq]

set_option maxHeartbeats 600000 in
/-- Specification of `complementBaseTower eng B`:
every stratum is WF, `CoverDefinedOfNZ`, has trivial `con = [false]`, is disjoint from points on
`B` where `towerDenoms` are nonzero, and together they cover all points outside
`TowerSpec B ∧ TowerDefinedAt B`. -/
lemma complementBaseTower_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} {s : TowerShape n} (B : BaseTower α₀ s) {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} (hB : TowerWF M₀ B F M) :
    let res := complementBaseTower eng B
    (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
      st' = trivialTowerStratum eng.K₀ st'.tower st'.nonzeros false) ∧
    (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      res.1 ≤ bound → ∀ (a : Fin n → K),
        (∀ st' ∈ res.2, st'.PointOn engM hK a →
          ∀ {R : Subring F} {φ : R →+* K}, TowerSpec engM hK hB a R φ →
            ∃ d ∈ towerDenoms eng.K₀ B, ElemDefinedAt engM hK B a d →
              ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ = 0) ∧
        (¬ (∃ (R : Subring F) (φ : R →+* K), TowerSpec engM hK hB a R φ ∧ TowerDefinedAt engM hK B a) →
          ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  induction hB with
  | base =>
      refine ⟨fun _ h => (by cases h), fun K _ _ bound hK _ a => ⟨fun _ h => (by cases h), fun hnot => ?_⟩⟩
      exact absurd ⟨_, _, TowerSpec.base a, trivial⟩ hnot
  | @free n' s' B' F' _ M' hB' ih =>
      dsimp only [complementBaseTower]
      obtain ⟨ih_wf, ih_pt⟩ := ih
      let sub := complementBaseTower eng B'
      constructor
      · intro st' hst'
        obtain ⟨st0, hst0, rfl⟩ := List.mem_map.mp hst'
        obtain ⟨⟨F0, _, M0, hwf0⟩, _, htriv0⟩ := ih_wf st0 hst0
        refine ⟨⟨RatFunc F0, inferInstance, ratFuncModel M0,
          liftFree_trivialStratum_wf hwf0.towerWF st0.nonzeros hwf0.nonzeros_valid hwf0.nonzeros_ne_zero false⟩,
          trivialTowerStratum_coverDefinedOfNZ engM (.free st0.tower) _ false, rfl⟩
      · intro K _ _ bound hK hb a
        constructor
        · intro st' hst' hpt' R φ hsp
          obtain ⟨st0, hst0, rfl⟩ := List.mem_map.mp hst'
          obtain ⟨⟨F0, _, M0, hwf0⟩, _, htriv0⟩ := ih_wf st0 hst0
          have hpt0 : st0.PointOn engM hK (a ∘ Fin.succ) := by
            rw [htriv0]
            exact (liftFree_trivialStratum_pointOn_iff hwf0.towerWF st0.nonzeros hwf0.nonzeros_valid false a).mp hpt'
          obtain ⟨R', φ', hsp'⟩ := towerSpec_free_inv hsp
          obtain ⟨d₀, hd₀, hd₀_z_of⟩ := (ih_pt K hK hb (a ∘ Fin.succ)).1 st0 hst0 hpt0 hsp'
          obtain ⟨hR, hφ⟩ := TowerSpec.det hsp (TowerSpec.free (a := a) hsp'); cases hR; cases hφ
          refine ⟨B'.liftFree eng.K₀ d₀, List.mem_map.mpr ⟨d₀, hd₀, rfl⟩, fun hdl_def => ?_⟩
          have hd₀_def : ElemDefinedAt engM hK B' (a ∘ Fin.succ) d₀ := by
            have h1 := hdl_def.1
            dsimp only [BaseTower.liftFree, rfC, polyC] at h1
            have hz : (B'.field eng.K₀).isZero d₀ = false :=
              Bool.eq_false_iff.mpr ((M'.isZero_iff (towerDenoms_valid hB' d₀ hd₀).1).not.mpr (towerDenoms_valid hB' d₀ hd₀).2)
            simp only [hz, Bool.false_eq_true, ↓reduceIte] at h1
            exact h1 d₀ (List.mem_singleton_self _)
          obtain ⟨hd₀_R, hd₀_z⟩ := hd₀_z_of hd₀_def
          have hdl_R : (ratFuncModel M').toF (B'.liftFree eng.K₀ d₀) ∈ ratFuncSpecSubring φ' (a 0) := by
            rw [liftFree_toF hB' d₀ (towerDenoms_valid hB' d₀ hd₀).1]
            exact (ratFuncSpecHom_C φ' (a 0) hd₀_R).1
          refine ⟨hdl_R, ?_⟩
          rw [liftFree_spec_eq hsp' (a 0) d₀ (towerDenoms_valid hB' d₀ hd₀).1 hd₀_R hdl_R]
          exact hd₀_z
        · intro hnot
          have hnot' : ¬ ∃ (R' : Subring F') (φ' : R' →+* K),
              TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧ TowerDefinedAt engM hK B' (a ∘ Fin.succ) := by
            rintro ⟨R', φ', hsp', hdef'⟩
            exact hnot ⟨_, _, TowerSpec.free (a := a) hsp', hdef'⟩
          obtain ⟨st0, hst0, hpt0, hdef0⟩ := (ih_pt K hK hb (a ∘ Fin.succ)).2 hnot'
          obtain ⟨⟨F0, _, M0, hwf0⟩, _, htriv0⟩ := ih_wf st0 hst0
          refine ⟨trivialTowerStratum eng.K₀ (.free st0.tower) (st0.nonzeros.map (st0.tower.liftFree eng.K₀)) false,
            List.mem_map.mpr ⟨st0, hst0, rfl⟩, ?_, hdef0⟩
          rw [liftFree_trivialStratum_pointOn_iff hwf0.towerWF st0.nonzeros hwf0.nonzeros_valid false a, ← htriv0]
          exact hpt0
  | @alg n' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep e ih =>
      dsimp only [complementBaseTower]
      obtain ⟨ih_wf, ih_pt⟩ := ih
      let K' := B'.field eng.K₀
      let gPowNum := if eng.charP == 0 || e == 0 then g
        else polyExpandXPow K' (eng.charP ^ e) g
      let gPow : RatFuncPoly (s'.Elem α₀) := { num := gPowNum, den := polyOne K' }
      let gDens := (polyDenoms eng.K₀ B' g).filter fun d => !K'.isZero d
      let stNeq := trivialTowerStratum eng.K₀ (.free B') (gPow :: gDens.map (B'.liftFree eng.K₀)) false
      have hgDens_v : ∀ d ∈ gDens, M'.valid d ∧ M'.toF d ≠ 0 := by
        intro d hd
        obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hd).1
        exact elemDenoms_valid hB' c (hg_v c hc) d hd'
      have hgPowNum_v : M'.PolyValid gPowNum := by
        dsimp only [gPowNum]; split_ifs
        · exact hg_v
        · exact polyExpandXPow_valid _ hg_v
      have hgPowNum_toF : M'.polyToF gPowNum =
          if eng.charP = 0 ∨ e = 0 then M'.polyToF g
          else (M'.polyToF g).comp (Polynomial.X ^ (eng.charP ^ e)) := by
        dsimp only [gPowNum]
        by_cases hc : eng.charP = 0 ∨ e = 0
        · have hb : (eng.charP == 0 || e == 0) = true := by
            rcases hc with h1 | h2
            · simp [h1]
            · simp [h2]
          rw [if_pos hb, if_pos hc]
        · have hb : (eng.charP == 0 || e == 0) = false := by
            push Not at hc; simp [hc.1, hc.2]
          have hp_pos : 1 ≤ eng.charP ^ e := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (by push Not at hc; exact hc.1))
          rw [if_neg (by simp [hb]), if_neg hc, polyExpandXPow_toF hp_pos g hg_v]
      have hgPowNum_ne : M'.polyToF gPowNum ≠ 0 := by
        rw [hgPowNum_toF]; split_ifs with hc
        · exact hg_mon.ne_zero
        · intro h0
          push Not at hc
          have hp_pos : 0 < eng.charP ^ e := Nat.pos_of_ne_zero (pow_ne_zero _ hc.1)
          have hdeg : ((M'.polyToF g).comp (Polynomial.X ^ (eng.charP ^ e))).natDegree =
              (M'.polyToF g).natDegree * (eng.charP ^ e) := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
          rw [h0, Polynomial.natDegree_zero] at hdeg
          have := hg_irred.natDegree_pos; nlinarith
      have hgPow_v : (ratFuncModel M').valid gPow :=
        ⟨hgPowNum_v, M'.polyValid_one, by rw [M'.polyToF_one]; exact one_ne_zero⟩
      have hgPow_ne : (ratFuncModel M').toF gPow ≠ 0 := by
        change algebraMap (Polynomial F') (RatFunc F') (M'.polyToF gPowNum) /
          algebraMap (Polynomial F') (RatFunc F') (M'.polyToF (polyOne K')) ≠ 0
        rw [M'.polyToF_one, map_one, div_one]
        simpa only [map_zero] using (IsFractionRing.injective (Polynomial F') (RatFunc F')).ne hgPowNum_ne
      have hstNeq_wf : TowerStratumWFAt M₀ stNeq (RatFunc F') (ratFuncModel M') := by
        refine trivialTowerStratum_wf (TowerWF.free hB') ?_ ?_ false
        · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
          · exact hgPow_v
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu'
            exact liftFree_valid hB' d (hgDens_v d hd).1
        · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
          · exact hgPow_ne
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu'
            rw [liftFree_toF hB' d (hgDens_v d hd).1]
            exact (map_ne_zero (algebraMap F' (RatFunc F'))).mpr (hgDens_v d hd).2
      have hR_spec : ∀ d ∈ gDens,
          ∀ br ∈ (restrictBaseTowerZero eng B' d).2, TowerStratumWF M₀
            (trivialTowerStratum eng.K₀ (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) false) := by
        intro d hd br hbr
        obtain ⟨_, _, F'', _, M'', hB'', hnz''_wf⟩ :=
          (restrictBaseTowerZero_spec engM n' B' hB' d (hgDens_v d hd).1).1 br hbr
        exact ⟨RatFunc F'', inferInstance, ratFuncModel M'',
          liftFree_trivialStratum_wf hB'' br.2.2 (fun u hu => (hnz''_wf u hu).1) (fun u hu => (hnz''_wf u hu).2) false⟩
      constructor
      · intro st' hst'
        rcases List.mem_cons.mp hst' with rfl | hrest
        · exact ⟨⟨RatFunc F', inferInstance, ratFuncModel M', hstNeq_wf⟩,
            trivialTowerStratum_coverDefinedOfNZ engM (.free B') _ false, rfl⟩
        · rcases List.mem_append.mp hrest with hsub | hR
          · obtain ⟨st0, hst0, rfl⟩ := List.mem_map.mp hsub
            obtain ⟨⟨F0, _, M0, hwf0⟩, _, _⟩ := ih_wf st0 hst0
            exact ⟨⟨RatFunc F0, inferInstance, ratFuncModel M0,
              liftFree_trivialStratum_wf hwf0.towerWF st0.nonzeros hwf0.nonzeros_valid hwf0.nonzeros_ne_zero false⟩,
              trivialTowerStratum_coverDefinedOfNZ engM (.free st0.tower) _ false, rfl⟩
          · obtain ⟨p, hp_mem, hst'_in⟩ := List.mem_flatMap.mp hR
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp_mem
            obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hst'_in
            exact ⟨hR_spec d hd br hbr,
              trivialTowerStratum_coverDefinedOfNZ engM (.free br.2.1) _ false, rfl⟩
      · intro K _ _ bound hK hb a
        have hbSub : (complementBaseTower eng B').1 ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
        have hbR : (concatWithH (gDens.map fun d =>
            let (hd, bs) := restrictBaseTowerZero eng B' d
            (hd, bs.map fun ⟨_, B'', nz''⟩ =>
              trivialTowerStratum eng.K₀ (.free B'') (nz''.map (B''.liftFree eng.K₀)) false))).1 ≤ bound :=
          le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
        have hbg : polyHeightTower eng.elemHeight g ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
        haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
        constructor
        · intro st' hst' hpt' R φ hsp
          obtain ⟨R', φ', hsp', hg_R', hg_root'⟩ :=
            towerSpec_alg_inv (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp
          rcases TowerSpec.det hsp (TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) (a := a) hsp' hg_R' hg_root') with ⟨rfl, rfl⟩
          rcases List.mem_cons.mp hst' with rfl | hrest
          · exfalso
            obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, _⟩ := hpt'
            obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (TowerWF.free hB') hB2; cases hinst; cases hM
            obtain ⟨R2', φ2', hsp2'⟩ := towerSpec_free_inv hsp2
            obtain ⟨rfl, hφ2⟩ := TowerSpec.det hsp' hsp2'; cases hφ2
            obtain ⟨rfl, hφ2_full⟩ := TowerSpec.det hsp2 (TowerSpec.free (a := a) hsp'); cases hφ2_full
            obtain ⟨_, hgP_R, hgP_ne⟩ := hnz2 gPow (List.mem_cons_self ..)
            have hgPow_R' : ∀ j, (M'.polyToF gPowNum).coeff j ∈ R' := by
              rw [hgPowNum_toF]; split_ifs
              · exact hg_R'
              · intro j
                have hcomp_R : ∀ k, ((M'.polyToF g).comp (Polynomial.X ^ (eng.charP ^ e))).coeff k ∈ R' := by
                  have h1 := polyLiftSubring_map_subtype (M'.polyToF g) hg_R'
                  have hX_R : ∀ k, ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k ∈ R' := fun k => by
                    rw [Polynomial.coeff_X_pow]; split_ifs; exact R'.one_mem; exact R'.zero_mem
                  have h2 := polyLiftSubring_map_subtype ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)) hX_R
                  have h3 : ((polyLiftSubring (M'.polyToF g) hg_R').comp
                      (polyLiftSubring ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)) hX_R)).map R'.subtype =
                      (M'.polyToF g).comp (Polynomial.X ^ (eng.charP ^ e)) := by
                    rw [Polynomial.map_comp, h1, h2]
                  intro k; rw [← h3, Polynomial.coeff_map]; exact ((_ : Polynomial R').coeff k).2
                exact hcomp_R j
            have hgPow_eval : ratFuncSpecHom φ' (a 0) ⟨(ratFuncModel M').toF gPow, hgP_R⟩ =
                (polyMapSubring φ' (M'.polyToF g) hg_R').eval (frobPowK eng.charP e (a 0)) := by
              have htoF : (ratFuncModel M').toF gPow = algebraMap (Polynomial F') (RatFunc F') (M'.polyToF gPowNum) := by
                change algebraMap _ _ (M'.polyToF gPowNum) / algebraMap _ _ (M'.polyToF (polyOne K')) = _
                rw [M'.polyToF_one, map_one, div_one]
              have hmem := ratFuncSpecHom_poly φ' (a 0) hgPow_R'
              have hsub : (⟨(ratFuncModel M').toF gPow, hgP_R⟩ : ratFuncSpecSubring φ' (a 0)) =
                  ⟨algebraMap (Polynomial F') (RatFunc F') (M'.polyToF gPowNum), hmem.1⟩ := Subtype.ext htoF
              rw [hsub, hmem.2]
              unfold frobPowK
              by_cases hp0 : eng.charP = 0
              · simp only [hp0, ↓reduceIte]
                have h1 : M'.polyToF gPowNum = M'.polyToF g := by rw [hgPowNum_toF, if_pos (Or.inl hp0)]
                have h2 : polyMapSubring φ' (M'.polyToF gPowNum) hgPow_R' = polyMapSubring φ' (M'.polyToF g) hg_R' := by
                  ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (by simp [h1])
                rw [h2]
              · simp only [hp0, ↓reduceIte]
                by_cases he0 : e = 0
                · simp only [he0, pow_zero, pow_one]
                  have h1 : M'.polyToF gPowNum = M'.polyToF g := by rw [hgPowNum_toF, if_pos (Or.inr he0)]
                  have h2 : polyMapSubring φ' (M'.polyToF gPowNum) hgPow_R' = polyMapSubring φ' (M'.polyToF g) hg_R' := by
                    ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (by simp [h1])
                  rw [h2]
                · have h1 : M'.polyToF gPowNum = (M'.polyToF g).comp (Polynomial.X ^ (eng.charP ^ e)) := by
                    rw [hgPowNum_toF, if_neg (by push_neg; exact ⟨hp0, he0⟩)]
                  have hX_R : ∀ k, ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k ∈ R' := fun k => by
                    rw [Polynomial.coeff_X_pow]; split_ifs; exact R'.one_mem; exact R'.zero_mem
                  have hX_map : polyMapSubring φ' ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)) hX_R =
                      Polynomial.X ^ (eng.charP ^ e) := by
                    ext k; rw [polyMapSubring_coeff]
                    by_cases hk : k = eng.charP ^ e
                    · have hs : (⟨((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k, hX_R k⟩ : R') = 1 :=
                        Subtype.ext (by change ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k = 1; rw [Polynomial.coeff_X_pow, if_pos hk])
                      rw [hs, map_one, Polynomial.coeff_X_pow, if_pos hk]
                    · have hs : (⟨((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k, hX_R k⟩ : R') = 0 :=
                        Subtype.ext (by change ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k = 0; rw [Polynomial.coeff_X_pow, if_neg hk])
                      rw [hs, map_zero, Polynomial.coeff_X_pow, if_neg hk]
                  have hcomp := polyMapSubring_comp φ' hg_R' hX_R
                  have h2 : polyMapSubring φ' (M'.polyToF gPowNum) hgPow_R' =
                      (polyMapSubring φ' (M'.polyToF g) hg_R').comp (Polynomial.X ^ (eng.charP ^ e)) := by
                    rw [← hX_map, ← hcomp (by intro j; rw [← h1]; exact hgPow_R' j)]
                    ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (by simp [h1])
                  rw [h2, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
            exact hgP_ne (hgPow_eval.trans hg_root')
          · rcases List.mem_append.mp hrest with hsub | hR
            · obtain ⟨st0, hst0, rfl⟩ := List.mem_map.mp hsub
              obtain ⟨⟨F0, _, M0, hwf0⟩, _, htriv0⟩ := ih_wf st0 hst0
              have hpt0 : st0.PointOn engM hK (a ∘ Fin.succ) := by
                rw [htriv0]
                exact (liftFree_trivialStratum_pointOn_iff hwf0.towerWF st0.nonzeros hwf0.nonzeros_valid false a).mp hpt'
              obtain ⟨d₀, hd₀, hd₀_z_of⟩ := (ih_pt K hK hbSub (a ∘ Fin.succ)).1 st0 hst0 hpt0 hsp'
              have hd₀_v := (towerDenoms_valid hB' d₀ hd₀).1
              refine ⟨B'.liftAlg eng.K₀ d₀, List.mem_map.mpr ⟨d₀, List.mem_append_right _ hd₀, rfl⟩, fun hdl_def => ?_⟩
              have hd₀_def : ElemDefinedAt engM hK B' (a ∘ Fin.succ) d₀ := by
                dsimp only [ElemDefinedAt, BaseTower.liftAlg, polyC] at hdl_def
                have hz : (B'.field eng.K₀).isZero d₀ = false :=
                  Bool.eq_false_iff.mpr ((M'.isZero_iff hd₀_v).not.mpr (towerDenoms_valid hB' d₀ hd₀).2)
                simp only [hz, Bool.false_eq_true, ↓reduceIte] at hdl_def
                exact hdl_def d₀ (List.mem_singleton_self _)
              obtain ⟨hd₀_R, hd₀_z⟩ := hd₀_z_of hd₀_def
              obtain ⟨hdl_R, hdl_eq⟩ := liftAlg_spec_mem_eq hB' φ' hg_root' d₀ hd₀_v hd₀_R
              exact ⟨hdl_R, hdl_eq.trans hd₀_z⟩
            · obtain ⟨p, hp_mem, hst'_in⟩ := List.mem_flatMap.mp hR
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp_mem
              obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hst'_in
              have hrec := restrictBaseTowerZero_spec engM n' B' hB' d (hgDens_v d hd).1
              obtain ⟨_, _, F'', _, M'', hB'', hnz''_wf⟩ := hrec.1 br hbr
              have hpt0 := (liftFree_trivialStratum_pointOn_iff hB'' br.2.2
                (fun u hu => (hnz''_wf u hu).1) false a).mp hpt'
              obtain ⟨F3, _, M3, hB3, R'', φ'', hsp'', hnz'', _⟩ := hpt0
              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB'' hB3; cases hinst; cases hM
              have hbd : (restrictBaseTowerZero eng B' d).1 ≤ bound := by
                have h1 := concatWithH_height_le _ _ hp_mem
                exact le_trans h1 hbR
              obtain ⟨R_r, φ_r, hsp_r, hd_z_of⟩ := (hrec.2 K bound hK hbd (a ∘ Fin.succ)).1
                br hbr hsp'' (fun u hu => (hnz'' u hu).2)
              obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp' hsp_r; cases hφ_eq
              refine ⟨B'.liftAlg eng.K₀ d, List.mem_map.mpr ⟨d, List.mem_append_left _ (List.mem_filter.mp hd).1, rfl⟩,
                fun hdl_def => ?_⟩
              have hd_def : ElemDefinedAt engM hK B' (a ∘ Fin.succ) d := by
                dsimp only [ElemDefinedAt, BaseTower.liftAlg, polyC] at hdl_def
                have hz : (B'.field eng.K₀).isZero d = false :=
                  Bool.eq_false_iff.mpr ((M'.isZero_iff (hgDens_v d hd).1).not.mpr (hgDens_v d hd).2)
                simp only [hz, Bool.false_eq_true, ↓reduceIte] at hdl_def
                exact hdl_def d (List.mem_singleton_self _)
              obtain ⟨hd_R_r, hd_z_r⟩ := hd_z_of hd_def
              obtain ⟨hdl_R, hdl_eq⟩ := liftAlg_spec_mem_eq hB' φ' hg_root' d (hgDens_v d hd).1 hd_R_r
              exact ⟨hdl_R, hdl_eq.trans hd_z_r⟩
        · intro hnot
          by_cases hbase : ∃ (R' : Subring F') (φ' : R' →+* K),
              TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧ TowerDefinedAt engM hK B' (a ∘ Fin.succ)
          · obtain ⟨R', φ', hsp', hdef'⟩ := hbase
            have hg_h : ∀ c ∈ g, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
              le_trans ((foldl_max_le _ g 1).2 c hc) hbg
            rcases list_defined_or_exists_bad_denom hsp' g hg_v hg_h with
              ⟨hg_def, hdens_def⟩ | ⟨d, hd_mem, hd_v, hd_ne, hd_def, hd_R, hd_z⟩
            · have hg_R' := poly_mem_subring_of_defined hsp' hg_def
              have hg_ev_ne : (polyMapSubring φ' (M'.polyToF g) hg_R').eval (frobPowK eng.charP e (a 0)) ≠ 0 := by
                intro h0
                exact hnot ⟨_, _, TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) (a := a) hsp' hg_R' h0, hdef', hg_def⟩
              have hsp_f := TowerSpec.free (a := a) hsp'
              have hgPowNum_def : ∀ c ∈ gPowNum, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c := by
                intro c hc
                dsimp only [gPowNum] at hc
                split_ifs at hc
                · exact hg_def c hc
                · rcases polyExpandXPow_mem K' (eng.charP ^ e) g hc with rfl | hc'
                  · exact (zero_one_elemDefinedAt hsp').1
                  · exact hg_def c hc'
              have hgPow_def : ElemDefinedAt engM hK (.free B') a gPow := by
                refine ⟨hgPowNum_def, ?_, ?_⟩
                · intro c hc; change c ∈ [K'.one] at hc; rw [List.mem_singleton.mp hc]
                  exact (zero_one_elemDefinedAt hsp').2
                · intro F2 _ M2 hB2 R2 φ2 hsp2
                  obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB' hB2; cases hinst; cases hM
                  obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp' hsp2; cases hφ
                  have h1_R : ∀ j, (M'.polyToF (polyOne K')).coeff j ∈ R' := fun j => by
                    rw [M'.polyToF_one, Polynomial.coeff_one]; split_ifs; exact R'.one_mem; exact R'.zero_mem
                  refine ⟨h1_R, ?_⟩
                  have hp1 : polyMapSubring φ' (M'.polyToF (polyOne K')) h1_R = 1 := by
                    ext j; rw [polyMapSubring_coeff, Polynomial.coeff_one]
                    split_ifs with hj
                    · have hs : (⟨(M'.polyToF (polyOne K')).coeff j, h1_R j⟩ : R') = 1 :=
                        Subtype.ext (by dsimp; rw [M'.polyToF_one, Polynomial.coeff_one, if_pos hj])
                      rw [hs, map_one]
                    · have hs : (⟨(M'.polyToF (polyOne K')).coeff j, h1_R j⟩ : R') = 0 :=
                        Subtype.ext (by dsimp; rw [M'.polyToF_one, Polynomial.coeff_one, if_neg hj])
                      rw [hs, map_zero]
                  rw [hp1, Polynomial.eval_one]; exact one_ne_zero
              have hgPow_R := ElemDefinedAt.mem_subring hsp_f hgPow_def
              have hgPow_R' := poly_mem_subring_of_defined hsp' hgPowNum_def
              have hgPow_ne_pt : ratFuncSpecHom φ' (a 0) ⟨(ratFuncModel M').toF gPow, hgPow_R⟩ ≠ 0 := by
                have htoF : (ratFuncModel M').toF gPow = algebraMap (Polynomial F') (RatFunc F') (M'.polyToF gPowNum) := by
                  change algebraMap _ _ (M'.polyToF gPowNum) / algebraMap _ _ (M'.polyToF (polyOne K')) = _
                  rw [M'.polyToF_one, map_one, div_one]
                have hmem := ratFuncSpecHom_poly φ' (a 0) hgPow_R'
                have hsub : (⟨(ratFuncModel M').toF gPow, hgPow_R⟩ : ratFuncSpecSubring φ' (a 0)) =
                    ⟨algebraMap (Polynomial F') (RatFunc F') (M'.polyToF gPowNum), hmem.1⟩ := Subtype.ext htoF
                rw [hsub, hmem.2]
                unfold frobPowK at hg_ev_ne
                by_cases hp0 : eng.charP = 0
                · simp only [hp0, ↓reduceIte] at hg_ev_ne
                  have h1 : M'.polyToF gPowNum = M'.polyToF g := by rw [hgPowNum_toF, if_pos (Or.inl hp0)]
                  have h2 : polyMapSubring φ' (M'.polyToF gPowNum) hgPow_R' = polyMapSubring φ' (M'.polyToF g) hg_R' := by
                    ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (by simp [h1])
                  rwa [h2]
                · simp only [hp0, ↓reduceIte] at hg_ev_ne
                  by_cases he0 : e = 0
                  · simp only [he0, pow_zero, pow_one] at hg_ev_ne
                    have h1 : M'.polyToF gPowNum = M'.polyToF g := by rw [hgPowNum_toF, if_pos (Or.inr he0)]
                    have h2 : polyMapSubring φ' (M'.polyToF gPowNum) hgPow_R' = polyMapSubring φ' (M'.polyToF g) hg_R' := by
                      ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (by simp [h1])
                    rwa [h2]
                  · have h1 : M'.polyToF gPowNum = (M'.polyToF g).comp (Polynomial.X ^ (eng.charP ^ e)) := by
                      rw [hgPowNum_toF, if_neg (by push_neg; exact ⟨hp0, he0⟩)]
                    have hX_R : ∀ k, ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k ∈ R' := fun k => by
                      rw [Polynomial.coeff_X_pow]; split_ifs; exact R'.one_mem; exact R'.zero_mem
                    have hX_map : polyMapSubring φ' ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)) hX_R =
                        Polynomial.X ^ (eng.charP ^ e) := by
                      ext k; rw [polyMapSubring_coeff]
                      by_cases hk : k = eng.charP ^ e
                      · have hs : (⟨((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k, hX_R k⟩ : R') = 1 :=
                          Subtype.ext (by change ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k = 1; rw [Polynomial.coeff_X_pow, if_pos hk])
                        rw [hs, map_one, Polynomial.coeff_X_pow, if_pos hk]
                      · have hs : (⟨((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k, hX_R k⟩ : R') = 0 :=
                          Subtype.ext (by change ((Polynomial.X : Polynomial F') ^ (eng.charP ^ e)).coeff k = 0; rw [Polynomial.coeff_X_pow, if_neg hk])
                        rw [hs, map_zero, Polynomial.coeff_X_pow, if_neg hk]
                    have hcomp := polyMapSubring_comp φ' hg_R' hX_R
                    have h2 : polyMapSubring φ' (M'.polyToF gPowNum) hgPow_R' =
                        (polyMapSubring φ' (M'.polyToF g) hg_R').comp (Polynomial.X ^ (eng.charP ^ e)) := by
                      rw [← hX_map, ← hcomp (by intro j; rw [← h1]; exact hgPow_R' j)]
                      ext j; rw [polyMapSubring_coeff, polyMapSubring_coeff]; congr 1; exact Subtype.ext (by simp [h1])
                    rw [h2, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
                    exact hg_ev_ne
              obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp_f
              have hcov_def : ∀ c ∈ polyX ((BaseTower.free B').field eng.K₀), ElemDefinedAt engM hK (.free B') a c := fun c hc => by
                change c ∈ [((BaseTower.free B').field eng.K₀).zero, ((BaseTower.free B').field eng.K₀).one] at hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact h0_def
                · rw [List.mem_singleton.mp hc']; exact h1_def
              refine ⟨stNeq, List.mem_cons_self .., ⟨RatFunc F', inferInstance, ratFuncModel M', TowerWF.free hB',
                _, _, hsp_f, fun u hu => ?_, hcov_def, ?_, poly_mem_subring_of_defined hsp_f hcov_def, polyMapSubring_polyX_sep _ _⟩, hdef'⟩
              · rcases List.mem_cons.mp hu with rfl | hu'
                · exact ⟨hgPow_def, hgPow_R, hgPow_ne_pt⟩
                · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu'
                  obtain ⟨hd_def, hd_R, hd_ne⟩ := hdens_def d (List.mem_filter.mp hd).1
                  have hdl_def := elemDefinedAt_liftFree B' a hd_def
                  have hdl_R := ElemDefinedAt.mem_subring hsp_f hdl_def
                  refine ⟨hdl_def, hdl_R, ?_⟩
                  rw [liftFree_spec_eq hsp' (a 0) d (hgDens_v d hd).1 hd_R hdl_R]; exact hd_ne
              · intro g0 hg0 c hc; dsimp only [stNeq, trivialTowerStratum] at hg0
                cases hg0 with | head => cases hc | tail _ h => cases h
            · have hd_f : d ∈ gDens := hd_mem
              let fR : s'.Elem α₀ → ℕ × List (TowerStratum α₀ (n' + 1)) := fun d' =>
                let (hd', bs) := restrictBaseTowerZero eng B' d'
                (hd', bs.map fun ⟨_, B'', nz''⟩ =>
                  trivialTowerStratum eng.K₀ (.free B'') (nz''.map (B''.liftFree eng.K₀)) false)
              have hp_mem : fR d ∈ gDens.map fR := List.mem_map.mpr ⟨d, hd_f, rfl⟩
              have hbd : (restrictBaseTowerZero eng B' d).1 ≤ bound :=
                le_trans (concatWithH_height_le _ (fR d) hp_mem) hbR
              have hrec := restrictBaseTowerZero_spec engM n' B' hB' d hd_v
              obtain ⟨br, hbr, F'', _, M'', hB'', R'', φ'', hsp'', hdef'', hnz''⟩ :=
                (hrec.2 K bound hK hbd (a ∘ Fin.succ)).2 hsp' hdef' hd_def ⟨hd_R, hd_z⟩
              obtain ⟨_, _, F3, _, M3, hB3, hnz3_wf⟩ := hrec.1 br hbr
              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB'' hB3; cases hinst; cases hM
              have hpt0 : (trivialTowerStratum eng.K₀ br.2.1 br.2.2 false).PointOn engM hK (a ∘ Fin.succ) := by
                obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp''
                have hcov_def : ∀ c ∈ polyX (br.2.1.field eng.K₀), ElemDefinedAt engM hK br.2.1 (a ∘ Fin.succ) c := fun c hc => by
                  change c ∈ [(br.2.1.field eng.K₀).zero, (br.2.1.field eng.K₀).one] at hc
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact h0_def
                  · rw [List.mem_singleton.mp hc']; exact h1_def
                refine ⟨F'', inferInstance, M'', hB'', R'', φ'', hsp'', hnz'', hcov_def, ?_,
                  poly_mem_subring_of_defined hsp'' hcov_def, polyMapSubring_polyX_sep φ'' _⟩
                · intro g0 hg0 c hc; dsimp only [trivialTowerStratum] at hg0
                  cases hg0 with | head => cases hc | tail _ h => cases h
              refine ⟨trivialTowerStratum eng.K₀ (.free br.2.1) (br.2.2.map (br.2.1.liftFree eng.K₀)) false,
                List.mem_cons_of_mem _ (List.mem_append_right _ (concatWithH_mem.mpr ⟨_, hp_mem, List.mem_map.mpr ⟨br, hbr, rfl⟩⟩)),
                ?_, hdef''⟩
              rw [liftFree_trivialStratum_pointOn_iff hB'' br.2.2 (fun u hu => (hnz3_wf u hu).1) false a]
              exact hpt0
          · obtain ⟨st0, hst0, hpt0, hdef0⟩ := (ih_pt K hK hbSub (a ∘ Fin.succ)).2 hbase
            obtain ⟨⟨F0, _, M0, hwf0⟩, _, htriv0⟩ := ih_wf st0 hst0
            refine ⟨trivialTowerStratum eng.K₀ (.free st0.tower) (st0.nonzeros.map (st0.tower.liftFree eng.K₀)) false,
              List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨st0, hst0, rfl⟩)), ?_, hdef0⟩
            rw [liftFree_trivialStratum_pointOn_iff hwf0.towerWF st0.nonzeros hwf0.nonzeros_valid false a, ← htriv0]
            exact hpt0

/-- `extendToTotalStrat eng st extraH` is a total stratification of `𝔸^n` modeling
`st.PointOn engM hK a ∧ st.Holds engM hK a` whenever `st.nonzeros` contains all nonzero
`towerDenoms eng.K₀ st.tower`. -/
lemma extendToTotalStrat_modelsCovRange {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} (st : TowerStratum α₀ n) {F : Type} [Field F]
    {M : CompFieldModel (st.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ st F M) (hcov : CoverDefinedOfNZ engM st)
    (htd : ∀ d ∈ towerDenoms eng.K₀ st.tower, d ∈ st.nonzeros) (extraH : ℕ)
    (hpt_of_nz : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
      max extraH (towerStratumHeight eng.elemHeight st) ≤ bound →
      ∀ (a : Fin n → K) {R : Subring F} {φ : R →+* K},
        TowerSpec engM hK hwf.towerWF a R φ →
        (∀ u ∈ st.nonzeros, ElemDefinedAt engM hK st.tower a u ∧
          ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) →
        st.PointOn engM hK a) :
    (extendToTotalStrat eng st extraH).ModelsCovRange engM
      (fun K _ _ _ hK a => st.PointOn engM hK a ∧ st.Holds engM hK a)
      (fun K _ _ _ hK a => st.PointOn engM hK a ∧ st.Holds engM hK a) := by
  dsimp only [extendToTotalStrat]
  let K' := st.tower.field eng.K₀
  let compPair := complementBaseTower eng st.tower
  let nzAndDens := (st.nonzeros ++ st.nonzeros.flatMap (elemDenoms eng.K₀ st.tower)).filter
    fun u => !K'.isZero u
  let stFalse := trivialTowerStratum eng.K₀ st.tower [] false
  let zPair := concatWithH <| nzAndDens.map fun u => restrictStratumZero eng stFalse u
  let strata := st :: compPair.2 ++ zPair.2
  have hcomp := complementBaseTower_spec engM st.tower hwf.towerWF
  have hstFalse_wf : TowerStratumWFAt M₀ stFalse F M :=
    trivialTowerStratum_wf hwf.towerWF (fun _ h => by cases h) (fun _ h => by cases h) false
  have hstFalse_cov : CoverDefinedOfNZ engM stFalse :=
    trivialTowerStratum_coverDefinedOfNZ engM st.tower [] false
  have hnzAD_v : ∀ u ∈ nzAndDens, M.valid u ∧ M.toF u ≠ 0 := by
    intro u hu
    rcases List.mem_append.mp (List.mem_filter.mp hu).1 with h1 | h2
    · exact ⟨hwf.nonzeros_valid u h1, hwf.nonzeros_ne_zero u h1⟩
    · obtain ⟨v, hv, hd⟩ := List.mem_flatMap.mp h2
      exact elemDenoms_valid hwf.towerWF v (hwf.nonzeros_valid v hv) u hd
  refine ⟨?_, ?_⟩
  · intro st' hst'
    have hh : towerStratumHeight eng.elemHeight st' ≤
        strata.foldl (fun acc s => max acc (towerStratumHeight eng.elemHeight s))
          (max (max extraH compPair.1) zPair.1) :=
      (foldl_max_le _ strata _).2 st' hst'
    rcases List.mem_cons.mp hst' with rfl | hrest
    · exact ⟨⟨F, inferInstance, M, hwf⟩, hcov, hh⟩
    · rcases List.mem_append.mp hrest with h1 | h2
      · obtain ⟨hwf', hcov', _⟩ := hcomp.1 st' h1
        exact ⟨hwf', hcov', hh⟩
      · rw [concatWithH_mem] at h2
        obtain ⟨p, hp_mem, hst'_in⟩ := h2
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp_mem
        obtain ⟨hwf', hcov', _⟩ :=
          (restrictStratumZero_spec engM hF₀_frob stFalse hstFalse_wf hstFalse_cov u (hnzAD_v u hu).1).1 st' hst'_in
        exact ⟨hwf', hcov', hh⟩
  · intro K _ _ bound hK hb a
    have hcomp_le : compPair.1 ≤ bound :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ strata _).1 hb))
    have hz_le : zPair.1 ≤ bound :=
      le_trans (le_max_right _ _) (le_trans (foldl_max_le _ strata _).1 hb)
    have hst_le : towerStratumHeight eng.elemHeight st ≤ bound :=
      le_trans ((foldl_max_le _ strata _).2 st (List.mem_cons_self ..)) hb
    constructor
    · -- Covering:
      by_cases hbase : ∃ (R : Subring F) (φ : R →+* K),
          TowerSpec engM hK hwf.towerWF a R φ ∧ TowerDefinedAt engM hK st.tower a
      · obtain ⟨R, φ, hsp, hdef⟩ := hbase
        have hnz_h : ∀ u ∈ st.nonzeros, elemHeightTower eng.elemHeight u ≤ bound := fun u hu => by
          dsimp only [towerStratumHeight] at hst_le
          exact le_trans ((foldl_max_le _ st.nonzeros _).2 u hu)
            (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ st.galElems _).1 hst_le))
        have hstF_pt : stFalse.PointOn engM hK a := by
          obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp
          have hcov_def : ∀ c ∈ polyX K', ElemDefinedAt engM hK st.tower a c := fun c hc => by
            change c ∈ [K'.zero, K'.one] at hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact h0_def
            · rw [List.mem_singleton.mp hc']; exact h1_def
          refine ⟨F, inferInstance, M, hwf.towerWF, R, φ, hsp, fun _ h => (by cases h), hcov_def, ?_,
            poly_mem_subring_of_defined hsp hcov_def, polyMapSubring_polyX_sep φ _⟩
          · intro g hg c hc; dsimp only [stFalse, trivialTowerStratum] at hg
            cases hg with | head => cases hc | tail _ h => cases h
        rcases list_defined_or_exists_bad_denom hsp st.nonzeros hwf.nonzeros_valid hnz_h with
          ⟨hnz_def, _⟩ | ⟨d, hd_mem, hd_v, hd_ne, hd_def, hd_R, hd_z⟩
        · by_cases hall_nz : ∀ u ∈ st.nonzeros, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0
          · have hpt_st : st.PointOn engM hK a :=
              hpt_of_nz K hK (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (foldl_max_le _ strata _).1 hb))) hst_le)
                a hsp (fun u hu => ⟨hnz_def u hu, hall_nz u hu⟩)
            exact ⟨st, List.mem_cons_self .., hpt_st, hdef⟩
          · push Not at hall_nz
            obtain ⟨u, hu_mem, hu_z_all⟩ := hall_nz
            have hu_R := ElemDefinedAt.mem_subring hsp (hnz_def u hu_mem)
            have hu_z : φ ⟨M.toF u, hu_R⟩ = 0 := hu_z_all hu_R
            have hu_ad : u ∈ nzAndDens := List.mem_filter.mpr ⟨List.mem_append_left _ hu_mem, by
              have hz : (st.tower.field eng.K₀).isZero u = false :=
                Bool.eq_false_iff.mpr ((M.isZero_iff (hwf.nonzeros_valid u hu_mem)).not.mpr (hwf.nonzeros_ne_zero u hu_mem))
              change (!((st.tower.field eng.K₀).isZero u)) = true; rw [hz]; rfl⟩
            have hp_mem : restrictStratumZero eng stFalse u ∈ nzAndDens.map (restrictStratumZero eng stFalse) :=
              List.mem_map.mpr ⟨u, hu_ad, rfl⟩
            have hbu : (restrictStratumZero eng stFalse u).1 ≤ bound :=
              le_trans (concatWithH_height_le _ _ hp_mem) hz_le
            obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
              ((restrictStratumZero_spec engM hF₀_frob stFalse hstFalse_wf hstFalse_cov u (hwf.nonzeros_valid u hu_mem)).2
                K hK hbu a).2 hstF_pt hdef (hnz_def u hu_mem) (fun {R2 φ2} hsp2 => by
                  obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp hsp2; cases hφ; exact ⟨hu_R, hu_z⟩)
            exact ⟨st', List.mem_cons_of_mem _ (List.mem_append_right _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩)),
              hpt', hdef'⟩
        · have hd_ad : d ∈ nzAndDens := List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_filter.mp hd_mem).1, by
            have hz : (st.tower.field eng.K₀).isZero d = false :=
              Bool.eq_false_iff.mpr ((M.isZero_iff hd_v).not.mpr hd_ne)
            change (!((st.tower.field eng.K₀).isZero d)) = true; rw [hz]; rfl⟩
          have hp_mem : restrictStratumZero eng stFalse d ∈ nzAndDens.map (restrictStratumZero eng stFalse) :=
            List.mem_map.mpr ⟨d, hd_ad, rfl⟩
          have hbd : (restrictStratumZero eng stFalse d).1 ≤ bound :=
            le_trans (concatWithH_height_le _ _ hp_mem) hz_le
          obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
            ((restrictStratumZero_spec engM hF₀_frob stFalse hstFalse_wf hstFalse_cov d hd_v).2
              K hK hbd a).2 hstF_pt hdef hd_def (fun {R2 φ2} hsp2 => by
                obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp hsp2; cases hφ; exact ⟨hd_R, hd_z⟩)
          exact ⟨st', List.mem_cons_of_mem _ (List.mem_append_right _ (concatWithH_mem.mpr ⟨_, hp_mem, hst'_in⟩)),
            hpt', hdef'⟩
      · obtain ⟨st', hst'_in, hpt', hdef'⟩ := (hcomp.2 K hK hcomp_le a).2 hbase
        exact ⟨st', List.mem_cons_of_mem _ (List.mem_append_left _ hst'_in), hpt', hdef'⟩
    · -- Soundness:
      intro st' hst' hpt'
      rcases List.mem_cons.mp hst' with rfl | hrest
      · exact ⟨fun h => h.2, fun h => ⟨hpt', h⟩⟩
      · rcases List.mem_append.mp hrest with h1 | h2
        · obtain ⟨⟨F', _, M', hwf'⟩, _, htriv'⟩ := hcomp.1 st' h1
          have hfalse : ¬ st'.Holds engM hK a := by
            rw [htriv'] at hpt' ⊢
            rw [trivialTowerStratum_holds_iff hwf'.towerWF hwf'.nonzeros_valid hwf'.nonzeros_ne_zero false hpt']
            simp
          refine ⟨fun ⟨hpt_st, _⟩ => False.elim ?_, fun hh => absurd hh hfalse⟩
          obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, _⟩ := hpt_st
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2; cases hinst; cases hM
          obtain ⟨d, hd, hd_z_of⟩ := (hcomp.2 K hK hcomp_le a).1 st' h1 hpt' hsp2
          obtain ⟨hd_def, _, hd_ne⟩ := hnz2 d (htd d hd)
          obtain ⟨_, hd_z⟩ := hd_z_of hd_def
          exact hd_ne hd_z
        · rw [concatWithH_mem] at h2
          obtain ⟨p, hp_mem, hst'_in⟩ := h2
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp_mem
          have hbu : (restrictStratumZero eng stFalse u).1 ≤ bound :=
            le_trans (concatWithH_height_le _ _ hp_mem) hz_le
          obtain ⟨hptF, hiff, R, φ, hsp, hzero⟩ :=
            ((restrictStratumZero_spec engM hF₀_frob stFalse hstFalse_wf hstFalse_cov u (hnzAD_v u hu).1).2
              K hK hbu a).1 st' hst'_in hpt'
          have hfalse : ¬ st'.Holds engM hK a := by
            rw [hiff, trivialTowerStratum_holds_iff hwf.towerWF (fun _ h => by cases h)
              (fun _ h => by cases h) false hptF]
            simp
          refine ⟨fun ⟨hpt_st, _⟩ => False.elim ?_, fun hh => absurd hh hfalse⟩
          obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, _⟩ := hpt_st
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2; cases hinst; cases hM
          obtain ⟨rfl, hφ⟩ := TowerSpec.det hsp hsp2; cases hφ
          rcases List.mem_append.mp (List.mem_filter.mp hu).1 with hu1 | hu2
          · obtain ⟨hu_def, _, hu_ne⟩ := hnz2 u hu1
            obtain ⟨_, hu_z⟩ := hzero hu_def
            exact hu_ne hu_z
          · obtain ⟨v, hv, hd⟩ := List.mem_flatMap.mp hu2
            obtain ⟨hv_def, _⟩ := hnz2 v hv
            obtain ⟨hu_def, _, hu_ne⟩ :=
              elemDenoms_of_elemDefinedAt hsp v (hwf.nonzeros_valid v hv) hv_def u hd
            obtain ⟨_, hu_z⟩ := hzero hu_def
            exact hu_ne hu_z

end FODecide.FinFields
