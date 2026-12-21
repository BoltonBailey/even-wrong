/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerBoolProof

/-!
# Boolean Stratification Correctness (Part 2): Atomic Equations, Tower Restriction, and `and`/`or`

Proves:
1. `TowerStrat.ModelsCov`, `towerStratBot_modelsCov`, `towerStratTop_modelsCov`,
   `towerNotStrat_modelsCov`, `towerOfAtomEq_modelsCov`.
2. `restrictStratumByAlgEqFuel_spec`, `restrictStrataByTowerEqs_spec`.
3. `combineSameTowerFuel_spec`, `intersectTowerStrata_spec`, `combineTowerStrat_modelsCov`
   (`towerAndStrat_modelsCov`, `towerOrStrat_modelsCov`).
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: `TowerStrat.ModelsCov`, `bot`, `top`, `not`, `towerOfAtomEq` -/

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

/-- Strengthened stratification modeling invariant: every stratum is well-formed, satisfies
`CoverDefinedOfNZ`, has height `≤ S.threshold`, and every point `a : Fin n → K` is covered by a
stratum where `TowerDefinedAt` holds. -/
def TowerStrat.ModelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {n : ℕ} (S : TowerStrat α₀ n)
    (P : (K : Type) → [Field K] → [Fintype K] → (Fin n → K) → Prop) : Prop :=
  (∀ st ∈ S.strata, TowerStratumWF M₀ st ∧ CoverDefinedOfNZ engM st ∧
    towerStratumHeight eng.elemHeight st ≤ S.threshold) ∧
  ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
    S.threshold ≤ bound → ∀ (a : Fin n → K),
    (∃ st ∈ S.strata, st.PointOn engM hK a ∧ TowerDefinedAt engM hK st.tower a) ∧
    (∀ st ∈ S.strata, st.PointOn engM hK a → (st.Holds engM hK a ↔ P K a))

lemma TowerStrat.ModelsCov.toModels {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {S : TowerStrat α₀ n}
    {P : (K : Type) → [Field K] → [Fintype K] → (Fin n → K) → Prop}
    (h : S.ModelsCov engM P) : S.Models engM P :=
  ⟨fun st hst => ⟨(h.1 st hst).1, (h.1 st hst).2.2⟩,
   fun K _ _ hK a =>
     ⟨let ⟨st, hst, hpt, _⟩ := (h.2 K hK (le_refl _) a).1; ⟨st, hst, hpt⟩,
      (h.2 K hK (le_refl _) a).2⟩⟩

lemma freeTower_definedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    ∀ (n : ℕ) (a : Fin n → K), TowerDefinedAt engM hK (freeTower α₀ n) a
  | 0, _ => trivial
  | n + 1, a => freeTower_definedAt engM hK n (a ∘ Fin.succ)

lemma freeTower_height {α₀ : Type} (h₀ : α₀ → ℕ) :
    ∀ (n : ℕ), towerHeight h₀ (freeTower α₀ n) = 1
  | 0 => rfl
  | n + 1 => freeTower_height h₀ n

lemma trivialFreeStratum_pointOn {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
    (n : ℕ) (a : Fin n → K) (b : Bool) :
    (trivialTowerStratum eng.K₀ (freeTower α₀ n) [] b).PointOn engM hK a := by
  obtain ⟨R, φ, hsp⟩ := freeTowerSpec_exists engM hK n a
  obtain ⟨h0_def, h1_def⟩ := zero_one_elemDefinedAt hsp
  have hcov_def : ∀ c ∈ polyX ((freeTower α₀ n).field eng.K₀),
      ElemDefinedAt engM hK (freeTower α₀ n) a c := by
    intro c hc
    change c ∈ [((freeTower α₀ n).field eng.K₀).zero, ((freeTower α₀ n).field eng.K₀).one] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h0_def
    · rw [List.mem_singleton.mp hc']; exact h1_def
  refine ⟨(freeTowerData M₀ n).F, inferInstance, (freeTowerData M₀ n).M,
    (freeTowerData M₀ n).wf, R, φ, hsp, fun _ hu => absurd hu List.not_mem_nil, hcov_def, ?_,
    poly_mem_subring_of_defined hsp hcov_def, ?_⟩
  · intro g hg c hc
    dsimp only [trivialTowerStratum] at hg
    cases hg with
    | head => cases hc
    | tail _ h => cases h
  · have hpx : polyMapSubring φ ((freeTowerData M₀ n).M.polyToF (polyX ((freeTower α₀ n).field eng.K₀)))
        (poly_mem_subring_of_defined hsp hcov_def) = Polynomial.X := by
      ext j; rw [polyMapSubring_coeff, Polynomial.coeff_X]
      by_cases hj : 1 = j
      · have hs : (⟨((freeTowerData M₀ n).M.polyToF (polyX ((freeTower α₀ n).field eng.K₀))).coeff j,
            poly_mem_subring_of_defined hsp hcov_def j⟩ : R) = 1 :=
          Subtype.ext (by
            dsimp only; rw [(freeTowerData M₀ n).M.polyToF_X, Polynomial.coeff_X, if_pos hj]; rfl)
        rw [hs, map_one, if_pos hj]
      · have hs : (⟨((freeTowerData M₀ n).M.polyToF (polyX ((freeTower α₀ n).field eng.K₀))).coeff j,
            poly_mem_subring_of_defined hsp hcov_def j⟩ : R) = 0 :=
          Subtype.ext (by
            dsimp only; rw [(freeTowerData M₀ n).M.polyToF_X, Polynomial.coeff_X, if_neg hj]; rfl)
        rw [hs, map_zero, if_neg hj]
    change (polyMapSubring φ ((freeTowerData M₀ n).M.polyToF (polyX ((freeTower α₀ n).field eng.K₀))) _).Separable
    rw [hpx]; exact Polynomial.separable_X

private lemma trivialFreeStratum_height {α₀ : Type} (eng : TowerEngine α₀)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1)
    (n : ℕ) (b : Bool) :
    towerStratumHeight eng.elemHeight (trivialTowerStratum eng.K₀ (freeTower α₀ n) [] b) ≤ 1 := by
  have h01_n : ∀ k : ℕ,
      elemHeightTower eng.elemHeight ((freeTower α₀ k).field eng.K₀).zero ≤ 1 ∧
      elemHeightTower eng.elemHeight ((freeTower α₀ k).field eng.K₀).one ≤ 1 := by
    intro k; induction k with
    | zero => exact h01
    | succ k ih =>
        refine ⟨?_, ?_⟩
        · change ([((freeTower α₀ k).field eng.K₀).one].foldl
            (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1) ≤ 1
          simp [ih.2]
        · change ([((freeTower α₀ k).field eng.K₀).one].foldl
            (fun acc c => max acc (elemHeightTower eng.elemHeight c))
            ([((freeTower α₀ k).field eng.K₀).one].foldl
              (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1)) ≤ 1
          simp [ih.2]
  have h01k := h01_n n
  dsimp only [towerStratumHeight, trivialTowerStratum, listHeightTower, polyHeightTower, polyX]
  simp [freeTower_height, h01k.1, h01k.2]

lemma towerStratBot_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1) (n : ℕ) :
    (towerStratBot eng.K₀ n).ModelsCov engM (fun _ _ _ _ => False) := by
  refine ⟨fun st hst => ?_, fun K _ _ bound hK _ a => ?_⟩
  · rw [List.mem_singleton.mp hst]
    exact ⟨⟨(freeTowerData M₀ n).F, inferInstance, (freeTowerData M₀ n).M,
        trivialTowerStratum_wf (freeTowerData M₀ n).wf (fun _ h => by simp at h)
          (fun _ h => by simp at h) false⟩,
      trivialTowerStratum_coverDefinedOfNZ engM (freeTower α₀ n) [] false,
      trivialFreeStratum_height eng h01 n false⟩
  · refine ⟨⟨trivialTowerStratum eng.K₀ (freeTower α₀ n) [] false, List.mem_singleton_self _,
        trivialFreeStratum_pointOn engM hK n a false, freeTower_definedAt engM hK n a⟩,
      fun st hst hpt => ?_⟩
    rw [List.mem_singleton.mp hst] at hpt ⊢
    rw [trivialTowerStratum_holds_iff (freeTowerData M₀ n).wf (fun _ h => by simp at h)
      (fun _ h => by simp at h) false hpt]
    simp

lemma towerStratTop_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1) (n : ℕ) :
    (towerStratTop eng.K₀ n).ModelsCov engM (fun _ _ _ _ => True) := by
  refine ⟨fun st hst => ?_, fun K _ _ bound hK _ a => ?_⟩
  · rw [List.mem_singleton.mp hst]
    exact ⟨⟨(freeTowerData M₀ n).F, inferInstance, (freeTowerData M₀ n).M,
        trivialTowerStratum_wf (freeTowerData M₀ n).wf (fun _ h => by simp at h)
          (fun _ h => by simp at h) true⟩,
      trivialTowerStratum_coverDefinedOfNZ engM (freeTower α₀ n) [] true,
      trivialFreeStratum_height eng h01 n true⟩
  · refine ⟨⟨trivialTowerStratum eng.K₀ (freeTower α₀ n) [] true, List.mem_singleton_self _,
        trivialFreeStratum_pointOn engM hK n a true, freeTower_definedAt engM hK n a⟩,
      fun st hst hpt => ?_⟩
    rw [List.mem_singleton.mp hst] at hpt ⊢
    rw [trivialTowerStratum_holds_iff (freeTowerData M₀ n).wf (fun _ h => by simp at h)
      (fun _ h => by simp at h) true hpt]
    simp

lemma towerNotStrat_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {n : ℕ} {S : TowerStrat α₀ n}
    {P : (K : Type) → [Field K] → [Fintype K] → (Fin n → K) → Prop}
    (hS : S.ModelsCov engM P) :
    (towerNotStrat S).ModelsCov engM (fun K _ _ a => ¬ P K a) := by
  have hM0 := towerNotStrat_models hS.toModels
  refine ⟨fun st hst => ?_, fun K _ _ bound hK hb a => ⟨?_, ?_⟩⟩
  · obtain ⟨hwf, hh⟩ := hM0.1 st hst
    obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
    exact ⟨hwf, (hS.1 st₀ hst₀).2.1, hh⟩
  · obtain ⟨st₀, hst₀, hpt₀, hdef₀⟩ := (hS.2 K hK hb a).1
    exact ⟨{ st₀ with con := st₀.con.map (!·) }, List.mem_map.mpr ⟨st₀, hst₀, rfl⟩, hpt₀, hdef₀⟩
  · have hS_b : ({ S with threshold := bound } : TowerStrat α₀ n).Models engM P :=
      ⟨fun st hst => ⟨(hS.1 st hst).1, le_trans (hS.1 st hst).2.2 hb⟩,
       fun K' _ _ hK' a' =>
         ⟨let ⟨st, hst, hpt, _⟩ := (hS.2 K' hK' hb a').1; ⟨st, hst, hpt⟩, (hS.2 K' hK' hb a').2⟩⟩
    exact ((towerNotStrat_models hS_b).2 K hK a).2

/-- Structural predicate on elements of `freeTower α₀ n`: all denominators are identically `1`.
Every `evalTerm` and subtraction of `evalTerm`s satisfies `FreePolyOnly`. -/
def FreePolyOnly {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) : (n : ℕ) → (freeTowerShape n).Elem α₀ → Prop
  | 0, _ => True
  | n + 1, e =>
      (∀ c ∈ e.num, FreePolyOnly M₀ n c) ∧
      (∀ c ∈ e.den, FreePolyOnly M₀ n c) ∧
      (freeTowerData M₀ n).M.polyToF e.den = 1

private lemma polyTrim_all {α : Type} (K : CompField α) (P : α → Prop) :
    ∀ p : Poly α, (∀ c ∈ p, P c) → ∀ c ∈ polyTrim K p, P c
  | [], _ => fun _ h => by simp [polyTrim] at h
  | a :: rest, hp => fun c hc => by
      simp only [polyTrim] at hc
      split_ifs at hc with h
      · cases hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hp c (List.mem_cons_self ..)
        · exact polyTrim_all K P rest (fun x hx => hp x (List.mem_cons_of_mem _ hx)) c hc'

private lemma polyAddRaw_all {α : Type} (K : CompField α) (P : α → Prop)
    (hadd : ∀ a b, P a → P b → P (K.add a b)) :
    ∀ p q : Poly α, (∀ c ∈ p, P c) → (∀ c ∈ q, P c) → ∀ c ∈ polyAddRaw K p q, P c
  | [], q, _, hq => hq
  | p, [], hp, _ => by cases p with | nil => exact fun _ h => by cases h | cons _ _ => exact hp
  | a :: as, b :: bs, hp, hq => fun c hc => by
      simp only [polyAddRaw, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hadd a b (hp a (List.mem_cons_self ..)) (hq b (List.mem_cons_self ..))
      · exact polyAddRaw_all K P hadd as bs
          (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)) c hc'

private lemma polyAdd_all {α : Type} (K : CompField α) (P : α → Prop)
    (hadd : ∀ a b, P a → P b → P (K.add a b)) (p q : Poly α)
    (hp : ∀ c ∈ p, P c) (hq : ∀ c ∈ q, P c) : ∀ c ∈ polyAdd K p q, P c :=
  polyTrim_all K P _ (polyAddRaw_all K P hadd p q hp hq)

private lemma polyNeg_all {α : Type} (K : CompField α) (P : α → Prop)
    (hneg : ∀ a, P a → P (K.neg a)) (p : Poly α) (hp : ∀ c ∈ p, P c) :
    ∀ c ∈ polyNeg K p, P c :=
  polyTrim_all K P _ fun c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact hneg x (hp x hx)

private lemma polySub_all {α : Type} (K : CompField α) (P : α → Prop)
    (hadd : ∀ a b, P a → P b → P (K.add a b))
    (hneg : ∀ a, P a → P (K.neg a))
    (p q : Poly α) (hp : ∀ c ∈ p, P c) (hq : ∀ c ∈ q, P c) :
    ∀ c ∈ polySub K p q, P c :=
  polyAdd_all K P hadd p (polyNeg K q) hp (polyNeg_all K P hneg q hq)

private lemma polyMulRaw_all {α : Type} (K : CompField α) (P : α → Prop)
    (h0 : P K.zero)
    (hadd : ∀ a b, P a → P b → P (K.add a b))
    (hmul : ∀ a b, P a → P b → P (K.mul a b)) :
    ∀ p q : Poly α, (∀ c ∈ p, P c) → (∀ c ∈ q, P c) → ∀ c ∈ polyMulRaw K p q, P c
  | [], _, _, _ => fun _ h => by simp [polyMulRaw] at h
  | a :: as, q, hp, hq => by
      simp only [polyMulRaw]
      refine polyAddRaw_all K P hadd _ _ (fun c hc => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        exact hmul a x (hp a (List.mem_cons_self ..)) (hq x hx)) ?_
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h0
      · exact polyMulRaw_all K P h0 hadd hmul as q
          (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hq c hc'

private lemma polyMul_all {α : Type} (K : CompField α) (P : α → Prop)
    (h0 : P K.zero)
    (hadd : ∀ a b, P a → P b → P (K.add a b))
    (hmul : ∀ a b, P a → P b → P (K.mul a b)) (p q : Poly α)
    (hp : ∀ c ∈ p, P c) (hq : ∀ c ∈ q, P c) : ∀ c ∈ polyMul K p q, P c :=
  polyTrim_all K P _ (polyMulRaw_all K P h0 hadd hmul p q hp hq)

lemma freePolyOnly_ops {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) :
    ∀ (n : ℕ),
      FreePolyOnly M₀ n ((freeTower α₀ n).field K₀).zero ∧
      FreePolyOnly M₀ n ((freeTower α₀ n).field K₀).one ∧
      (∀ i : ℕ, FreePolyOnly M₀ n ((freeTower α₀ n).var K₀ i)) ∧
      (∀ a b, (freeTowerData M₀ n).M.valid a → (freeTowerData M₀ n).M.valid b →
        FreePolyOnly M₀ n a → FreePolyOnly M₀ n b →
        FreePolyOnly M₀ n (((freeTower α₀ n).field K₀).add a b)) ∧
      (∀ a b, (freeTowerData M₀ n).M.valid a → (freeTowerData M₀ n).M.valid b →
        FreePolyOnly M₀ n a → FreePolyOnly M₀ n b →
        FreePolyOnly M₀ n (((freeTower α₀ n).field K₀).sub a b)) ∧
      (∀ a, FreePolyOnly M₀ n a →
        FreePolyOnly M₀ n (((freeTower α₀ n).field K₀).neg a)) ∧
      (∀ a b, (freeTowerData M₀ n).M.valid a → (freeTowerData M₀ n).M.valid b →
        FreePolyOnly M₀ n a → FreePolyOnly M₀ n b →
        FreePolyOnly M₀ n (((freeTower α₀ n).field K₀).mul a b))
  | 0 => ⟨trivial, trivial, fun _ => trivial, fun _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  | n + 1 => by
      obtain ⟨h0, h1, hvar, hadd, hsub, hneg, hmul⟩ := freePolyOnly_ops M₀ n
      let Kn := (freeTower α₀ n).field K₀
      let Mn := (freeTowerData M₀ n).M
      have h1_den : Mn.polyToF (polyOne Kn) = 1 := Mn.polyToF_one
      have h1_all : ∀ c ∈ polyOne Kn, FreePolyOnly M₀ n c := fun c hc => by
        rw [List.mem_singleton.mp hc]; exact h1
      have hrfZ : FreePolyOnly M₀ (n + 1) (rfZero Kn) :=
        ⟨fun _ h => by simp [rfZero, polyZero] at h, h1_all, h1_den⟩
      have hrfO : FreePolyOnly M₀ (n + 1) (rfOne Kn) :=
        ⟨h1_all, h1_all, h1_den⟩
      -- Note: for `FreePolyOnly` closure under `polyAdd`/`polyMul` we need validity too;
      -- actually `polyAdd_all` only needs closure on `FreePolyOnly ∧ valid`!
      -- Wait: let's prove `FreePolyOnly` WITHOUT validity by just checking `valid` is not needed!
      -- Wait: `hadd` here took `valid` only because `Mn.polyToF_mul` needs `valid` for `den`!
      -- Let's check: on `a.den` and `b.den`, `ha.2.1` & `hb.2.1` give `valid` from `ha_v` & `hb_v`!
      refine ⟨hrfZ, hrfO, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i with
        | zero =>
            refine ⟨fun c hc => ?_, h1_all, h1_den⟩
            change c ∈ [Kn.zero, Kn.one] at hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact h0
            · rw [List.mem_singleton.mp hc']; exact h1
        | succ j =>
            refine ⟨fun c hc => ?_, h1_all, h1_den⟩
            dsimp only [freeTower, BaseTower.var, BaseTower.liftFree, rfC, polyC] at hc
            split_ifs at hc
            · cases hc
            · rw [List.mem_singleton.mp hc]; exact hvar j
      · intro a b ha_v hb_v ha hb
        rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
        dsimp only [freeTower, BaseTower.field, ratFuncField]
        by_cases h1 : polyIsZero ((freeTower α₀ n).field K₀) an = true
        · simp only [h1, ↓reduceIte]; exact hb
        · by_cases h2 : polyIsZero ((freeTower α₀ n).field K₀) bn = true
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact ha
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, ?_⟩
            · have hP_add : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
                  Mn.valid (Kn.add x y) ∧ FreePolyOnly M₀ n (Kn.add x y) :=
                fun x y hx hy => ⟨Mn.valid_add hx.1 hy.1, hadd x y hx.1 hy.1 hx.2 hy.2⟩
              have hP_mul : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
                  Mn.valid (Kn.mul x y) ∧ FreePolyOnly M₀ n (Kn.mul x y) :=
                fun x y hx hy => ⟨Mn.valid_mul hx.1 hy.1, hmul x y hx.1 hy.1 hx.2 hy.2⟩
              have h1' := polyMul_all Kn (fun x => Mn.valid x ∧ FreePolyOnly M₀ n x)
                ⟨Mn.valid_zero, h0⟩ hP_add hP_mul an bd
                (fun c hc => ⟨ha_v.1 c hc, ha.1 c hc⟩) (fun c hc => ⟨hb_v.2.1 c hc, hb.2.1 c hc⟩)
              have h2' := polyMul_all Kn (fun x => Mn.valid x ∧ FreePolyOnly M₀ n x)
                ⟨Mn.valid_zero, h0⟩ hP_add hP_mul bn ad
                (fun c hc => ⟨hb_v.1 c hc, hb.1 c hc⟩) (fun c hc => ⟨ha_v.2.1 c hc, ha.2.1 c hc⟩)
              exact fun c hc => (polyAdd_all Kn _ hP_add _ _ h1' h2' c hc).2
            · have hP_add : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
                  Mn.valid (Kn.add x y) ∧ FreePolyOnly M₀ n (Kn.add x y) :=
                fun x y hx hy => ⟨Mn.valid_add hx.1 hy.1, hadd x y hx.1 hy.1 hx.2 hy.2⟩
              have hP_mul : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
                  Mn.valid (Kn.mul x y) ∧ FreePolyOnly M₀ n (Kn.mul x y) :=
                fun x y hx hy => ⟨Mn.valid_mul hx.1 hy.1, hmul x y hx.1 hy.1 hx.2 hy.2⟩
              exact fun c hc => (polyMul_all Kn (fun x => Mn.valid x ∧ FreePolyOnly M₀ n x)
                ⟨Mn.valid_zero, h0⟩ hP_add hP_mul ad bd
                (fun c hc => ⟨ha_v.2.1 c hc, ha.2.1 c hc⟩) (fun c hc => ⟨hb_v.2.1 c hc, hb.2.1 c hc⟩) c hc).2
            · exact by rw [Mn.polyToF_mul ha_v.2.1 hb_v.2.1, ha.2.2, hb.2.2, mul_one]
      · intro a b ha_v hb_v ha hb
        rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
        dsimp only [freeTower, BaseTower.field, ratFuncField]
        by_cases h2 : polyIsZero ((freeTower α₀ n).field K₀) bn = true
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ha
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hP_add : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
              Mn.valid (Kn.add x y) ∧ FreePolyOnly M₀ n (Kn.add x y) :=
            fun x y hx hy => ⟨Mn.valid_add hx.1 hy.1, hadd x y hx.1 hy.1 hx.2 hy.2⟩
          have hP_neg : ∀ x, (Mn.valid x ∧ FreePolyOnly M₀ n x) →
              Mn.valid (Kn.neg x) ∧ FreePolyOnly M₀ n (Kn.neg x) :=
            fun x hx => ⟨Mn.valid_neg hx.1, hneg x hx.2⟩
          have hP_mul : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
              Mn.valid (Kn.mul x y) ∧ FreePolyOnly M₀ n (Kn.mul x y) :=
            fun x y hx hy => ⟨Mn.valid_mul hx.1 hy.1, hmul x y hx.1 hy.1 hx.2 hy.2⟩
          refine ⟨?_, ?_, ?_⟩
          · have h1' := polyMul_all Kn _ ⟨Mn.valid_zero, h0⟩ hP_add hP_mul an bd
              (fun c hc => ⟨ha_v.1 c hc, ha.1 c hc⟩) (fun c hc => ⟨hb_v.2.1 c hc, hb.2.1 c hc⟩)
            have h2' := polyMul_all Kn _ ⟨Mn.valid_zero, h0⟩ hP_add hP_mul bn ad
              (fun c hc => ⟨hb_v.1 c hc, hb.1 c hc⟩) (fun c hc => ⟨ha_v.2.1 c hc, ha.2.1 c hc⟩)
            exact fun c hc => (polySub_all Kn _ hP_add hP_neg _ _ h1' h2' c hc).2
          · exact fun c hc => (polyMul_all Kn _ ⟨Mn.valid_zero, h0⟩ hP_add hP_mul ad bd
              (fun c hc => ⟨ha_v.2.1 c hc, ha.2.1 c hc⟩) (fun c hc => ⟨hb_v.2.1 c hc, hb.2.1 c hc⟩) c hc).2
          · exact by rw [Mn.polyToF_mul ha_v.2.1 hb_v.2.1, ha.2.2, hb.2.2, mul_one]
      · intro a ha
        dsimp only [freeTower, BaseTower.field, ratFuncField]
        exact ⟨polyNeg_all Kn _ hneg a.num ha.1, ha.2.1, ha.2.2⟩
      · intro a b ha_v hb_v ha hb
        rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
        dsimp only [freeTower, BaseTower.field, ratFuncField]
        by_cases h12 : (polyIsZero ((freeTower α₀ n).field K₀) an ||
            polyIsZero ((freeTower α₀ n).field K₀) bn) = true
        · simp only [h12, Bool.false_eq_true, ↓reduceIte]; exact hrfZ
        · simp only [h12, Bool.false_eq_true, ↓reduceIte]
          have hP_add : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
              Mn.valid (Kn.add x y) ∧ FreePolyOnly M₀ n (Kn.add x y) :=
            fun x y hx hy => ⟨Mn.valid_add hx.1 hy.1, hadd x y hx.1 hy.1 hx.2 hy.2⟩
          have hP_mul : ∀ x y, (Mn.valid x ∧ FreePolyOnly M₀ n x) → (Mn.valid y ∧ FreePolyOnly M₀ n y) →
              Mn.valid (Kn.mul x y) ∧ FreePolyOnly M₀ n (Kn.mul x y) :=
            fun x y hx hy => ⟨Mn.valid_mul hx.1 hy.1, hmul x y hx.1 hy.1 hx.2 hy.2⟩
          refine ⟨fun c hc => (polyMul_all Kn _ ⟨Mn.valid_zero, h0⟩ hP_add hP_mul an bn
              (fun c hc => ⟨ha_v.1 c hc, ha.1 c hc⟩) (fun c hc => ⟨hb_v.1 c hc, hb.1 c hc⟩) c hc).2,
            fun c hc => (polyMul_all Kn _ ⟨Mn.valid_zero, h0⟩ hP_add hP_mul ad bd
              (fun c hc => ⟨ha_v.2.1 c hc, ha.2.1 c hc⟩) (fun c hc => ⟨hb_v.2.1 c hc, hb.2.1 c hc⟩) c hc).2,
            by rw [Mn.polyToF_mul ha_v.2.1 hb_v.2.1, ha.2.2, hb.2.2, mul_one]⟩

private lemma freeTower_var_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) :
    ∀ (n i : ℕ), (freeTowerData M₀ n).M.valid ((freeTower α₀ n).var K₀ i)
  | 0, _ => M₀.valid_zero
  | n + 1, 0 => (rfX_spec (freeTowerData M₀ n).M).1
  | n + 1, i + 1 => (rfC_spec (freeTowerData M₀ n).M (freeTower_var_valid M₀ n i)).1

lemma freeTower_evalTerm_valid_polyOnly {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel K₀ F₀) (n : ℕ) (t : RingTerm) :
    (freeTowerData M₀ n).M.valid ((freeTower α₀ n).evalTerm K₀ t) ∧
    FreePolyOnly M₀ n ((freeTower α₀ n).evalTerm K₀ t) := by
  obtain ⟨h0, h1, hvar, hadd, _, hneg, hmul⟩ := freePolyOnly_ops M₀ n
  let M := (freeTowerData M₀ n).M
  induction t with
  | var i => exact ⟨freeTower_var_valid M₀ n i, hvar i⟩
  | zero => exact ⟨M.valid_zero, h0⟩
  | one => exact ⟨M.valid_one, h1⟩
  | add t₁ t₂ ih₁ ih₂ => exact ⟨M.valid_add ih₁.1 ih₂.1, hadd _ _ ih₁.1 ih₂.1 ih₁.2 ih₂.2⟩
  | mul t₁ t₂ ih₁ ih₂ => exact ⟨M.valid_mul ih₁.1 ih₂.1, hmul _ _ ih₁.1 ih₂.1 ih₁.2 ih₂.2⟩
  | neg t ih => exact ⟨M.valid_neg ih.1, hneg _ ih.2⟩

lemma freePolyOnly_elemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    ∀ (n : ℕ) (a : Fin n → K) (e : (freeTowerShape n).Elem α₀),
      (freeTowerData M₀ n).M.valid e →
      FreePolyOnly M₀ n e →
      elemHeightTower eng.elemHeight e ≤ bound →
      ElemDefinedAt engM hK (freeTower α₀ n) a e
  | 0, _, _, hv, _, hh => ⟨hv, engM.mem_baseSubring hv hh⟩
  | n + 1, a, e, hv, he, hh => by
      let hn := e.num.foldl (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1
      have hh' : e.den.foldl (fun acc c => max acc (elemHeightTower eng.elemHeight c)) hn ≤ bound := hh
      have hnum_def : ∀ c ∈ e.num, ElemDefinedAt engM hK (freeTower α₀ n) (a ∘ Fin.succ) c :=
        fun c hc => freePolyOnly_elemDefinedAt engM hK n (a ∘ Fin.succ) c (hv.1 c hc) (he.1 c hc)
          (le_trans ((foldl_max_le (elemHeightTower eng.elemHeight) e.num 1).2 c hc)
            (le_trans (foldl_max_le (elemHeightTower eng.elemHeight) e.den hn).1 hh'))
      have hden_def : ∀ c ∈ e.den, ElemDefinedAt engM hK (freeTower α₀ n) (a ∘ Fin.succ) c :=
        fun c hc => freePolyOnly_elemDefinedAt engM hK n (a ∘ Fin.succ) c (hv.2.1 c hc) (he.2.1 c hc)
          (le_trans ((foldl_max_le (elemHeightTower eng.elemHeight) e.den hn).2 c hc) hh')
      refine ⟨hnum_def, hden_def, ?_⟩
      intro F' _ M' hB' R' φ' hsp'
      obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (freeTowerData M₀ n).wf hB'
      cases hinst; cases hM
      refine ⟨poly_mem_subring_of_defined hsp' hden_def, ?_⟩
      have h1 : polyMapSubring φ' ((freeTowerData M₀ n).M.polyToF e.den)
          (poly_mem_subring_of_defined hsp' hden_def) = 1 := by
        ext j; rw [polyMapSubring_coeff, Polynomial.coeff_one]
        by_cases hj : j = 0
        · have hs : (⟨((freeTowerData M₀ n).M.polyToF e.den).coeff j,
              poly_mem_subring_of_defined hsp' hden_def j⟩ : R') = 1 :=
            Subtype.ext (by dsimp only; rw [he.2.2, Polynomial.coeff_one, if_pos hj]; rfl)
          rw [hs, map_one, if_pos hj]
        · have hs : (⟨((freeTowerData M₀ n).M.polyToF e.den).coeff j,
              poly_mem_subring_of_defined hsp' hden_def j⟩ : R') = 0 :=
            Subtype.ext (by dsimp only; rw [he.2.2, Polynomial.coeff_one, if_neg hj]; rfl)
          rw [hs, map_zero, if_neg hj]
      rw [h1, Polynomial.eval_one]; exact one_ne_zero

/-- `towerOfAtomEq` models `t₁ = t₂` over finite fields above its threshold. -/
lemma towerOfAtomEq_modelsCov {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    (h01 : eng.elemHeight eng.K₀.zero ≤ 1 ∧ eng.elemHeight eng.K₀.one ≤ 1)
    (n : ℕ) (t₁ t₂ : RingTerm) :
    (towerOfAtomEq eng n t₁ t₂).ModelsCov engM
      (fun K _ _ a =>
        t₁.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) =
        t₂.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0)) := by
  dsimp only [towerOfAtomEq]
  let B := freeTower α₀ n
  let K_c := B.field eng.K₀
  let M := (freeTowerData M₀ n).M
  let p := K_c.sub (B.evalTerm eng.K₀ t₁) (B.evalTerm eng.K₀ t₂)
  obtain ⟨ht₁_v, ht₁_po⟩ := freeTower_evalTerm_valid_polyOnly M₀ n t₁
  obtain ⟨ht₂_v, ht₂_po⟩ := freeTower_evalTerm_valid_polyOnly M₀ n t₂
  have hp_v : M.valid p := M.valid_sub ht₁_v ht₂_v
  have hp_po : FreePolyOnly M₀ n p :=
    (freePolyOnly_ops M₀ n).2.2.2.2.1 _ _ ht₁_v ht₂_v ht₁_po ht₂_po
  have hp_eval : ∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound)
      (a : Fin n → K) {R : Subring (freeTowerData M₀ n).F} {φ : R →+* K}
      (hsp : TowerSpec engM hK (freeTowerData M₀ n).wf a R φ),
      ∃ hp_R : M.toF p ∈ R,
        φ ⟨M.toF p, hp_R⟩ =
          t₁.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) -
          t₂.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) := by
    intro K _ _ bound hK a R φ hsp
    obtain ⟨_, h1_R, h1_eq⟩ := freeTower_evalTerm hsp t₁
    obtain ⟨_, h2_R, h2_eq⟩ := freeTower_evalTerm hsp t₂
    have hp_toF : M.toF p = M.toF (B.evalTerm eng.K₀ t₁) - M.toF (B.evalTerm eng.K₀ t₂) :=
      M.toF_sub ht₁_v ht₂_v
    have hp_R : M.toF p ∈ R := hp_toF ▸ R.sub_mem h1_R h2_R
    refine ⟨hp_R, ?_⟩
    have hsub : (⟨M.toF p, hp_R⟩ : R) =
        ⟨M.toF (B.evalTerm eng.K₀ t₁), h1_R⟩ - ⟨M.toF (B.evalTerm eng.K₀ t₂), h2_R⟩ :=
      Subtype.ext hp_toF
    rw [hsub, map_sub, h1_eq, h2_eq]
  by_cases hpz : ((freeTower α₀ n).field eng.K₀).isZero
      (((freeTower α₀ n).field eng.K₀).sub ((freeTower α₀ n).evalTerm eng.K₀ t₁)
        ((freeTower α₀ n).evalTerm eng.K₀ t₂)) = true
  · simp only [hpz, ↓reduceIte]
    have hp0 : M.toF p = 0 := (M.isZero_iff hp_v).mp hpz
    have htop := towerStratTop_modelsCov engM h01 n
    refine ⟨htop.1, fun K _ _ bound hK hb a => ⟨(htop.2 K hK hb a).1, fun st hst hpt => ?_⟩⟩
    rw [(htop.2 K hK hb a).2 st hst hpt]
    obtain ⟨R, φ, hsp⟩ := freeTowerSpec_exists engM hK n a
    obtain ⟨hp_R, hp_eq⟩ := hp_eval K hK a hsp
    have h0 : φ ⟨M.toF p, hp_R⟩ = 0 := by
      rw [show (⟨M.toF p, hp_R⟩ : R) = 0 from Subtype.ext hp0, map_zero]
    rw [h0] at hp_eq
    exact ⟨fun _ => sub_eq_zero.mp hp_eq.symm, fun _ => trivial⟩
  · simp only [hpz, ↓reduceIte]
    have hp_ne : M.toF p ≠ 0 := (M.isZero_iff hp_v).not.mp hpz
    let stNZ := trivialTowerStratum eng.K₀ B [p] false
    let stTop := trivialTowerStratum eng.K₀ B [] true
    let resZ := restrictStratumZero eng stTop p
    have hstTop_wf : TowerStratumWFAt M₀ stTop (freeTowerData M₀ n).F M :=
      trivialTowerStratum_wf (freeTowerData M₀ n).wf (fun _ h => by simp at h)
        (fun _ h => by simp at h) true
    have hstTop_cov : CoverDefinedOfNZ engM stTop :=
      trivialTowerStratum_coverDefinedOfNZ engM B [] true
    have hstNZ_wf : TowerStratumWFAt M₀ stNZ (freeTowerData M₀ n).F M :=
      trivialTowerStratum_wf (freeTowerData M₀ n).wf
        (fun u hu => by rw [List.mem_singleton.mp hu]; exact hp_v)
        (fun u hu => by rw [List.mem_singleton.mp hu]; exact hp_ne) false
    have hresZ := restrictStratumZero_spec engM hF₀_frob stTop hstTop_wf hstTop_cov p hp_v
    let allSt := stNZ :: resZ.2
    let hFold := allSt.foldl (fun acc st => max acc (towerStratumHeight eng.elemHeight st)) resZ.1
    have hZ_le : resZ.1 ≤ max hFold (elemHeightTower eng.elemHeight p) :=
      le_trans (foldl_max_le (towerStratumHeight eng.elemHeight) allSt resZ.1).1 (le_max_left _ _)
    have hp_h_le : elemHeightTower eng.elemHeight p ≤ max hFold (elemHeightTower eng.elemHeight p) :=
      le_max_right _ _
    refine ⟨?_, ?_⟩
    · intro st hst
      have hh : towerStratumHeight eng.elemHeight st ≤ max hFold (elemHeightTower eng.elemHeight p) :=
        le_trans ((foldl_max_le (towerStratumHeight eng.elemHeight) allSt resZ.1).2 st hst) (le_max_left _ _)
      rcases List.mem_cons.mp hst with rfl | hZ
      · exact ⟨⟨_, inferInstance, _, hstNZ_wf⟩, trivialTowerStratum_coverDefinedOfNZ engM B [p] false, hh⟩
      · exact ⟨(hresZ.1 st hZ).1, (hresZ.1 st hZ).2.1, hh⟩
    · intro K _ _ bound hK hb a
      have hp_def : ElemDefinedAt engM hK B a p :=
        freePolyOnly_elemDefinedAt engM hK n a p hp_v hp_po (le_trans hp_h_le hb)
      constructor
      · -- Covering: either `t₁(a) = t₂(a)` (covered by `resZ`) or `t₁(a) ≠ t₂(a)` (covered by `stNZ`)!
        obtain ⟨R, φ, hsp⟩ := freeTowerSpec_exists engM hK n a
        obtain ⟨hp_R, hp_eq⟩ := hp_eval K hK a hsp
        by_cases heq : t₁.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) =
            t₂.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0)
        · have hzero_all : ∀ {R' : Subring (freeTowerData M₀ n).F} {φ' : R' →+* K},
              TowerSpec engM hK (freeTowerData M₀ n).wf a R' φ' →
              ∃ hp_R' : M.toF p ∈ R', φ' ⟨M.toF p, hp_R'⟩ = 0 := by
            intro R' φ' hsp'
            obtain ⟨hR', heq'⟩ := hp_eval K hK a hsp'
            exact ⟨hR', by rw [heq', heq, sub_self]⟩
          obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
            (hresZ.2 K hK (le_trans hZ_le hb) a).2 (trivialFreeStratum_pointOn engM hK n a true)
              (freeTower_definedAt engM hK n a) hp_def hzero_all
          exact ⟨st', List.mem_cons_of_mem _ hst'_in, hpt', hdef'⟩
        · have hp_nz : φ ⟨M.toF p, hp_R⟩ ≠ 0 := by
            rw [hp_eq]; exact sub_ne_zero.mpr heq
          obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, _, hcov2, hgal2, hcov_R2, hsep2⟩ :=
            trivialFreeStratum_pointOn engM hK n a false
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (freeTowerData M₀ n).wf hB2
          cases hinst; cases hM
          obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp hsp2; cases hφ_eq
          refine ⟨stNZ, List.mem_cons_self .., ⟨_, inferInstance, _, (freeTowerData M₀ n).wf,
            R, φ, hsp, fun u hu => ?_, hcov2, hgal2, hcov_R2, hsep2⟩, freeTower_definedAt engM hK n a⟩
          rw [List.mem_singleton.mp hu]
          exact ⟨hp_def, hp_R, hp_nz⟩
      · -- Soundness on `stNZ :: resZ.2`
        intro st hst hpt
        rcases List.mem_cons.mp hst with rfl | hZ
        · rw [trivialTowerStratum_holds_iff (freeTowerData M₀ n).wf
            (fun u hu => by rw [List.mem_singleton.mp hu]; exact hp_v)
            (fun u hu => by rw [List.mem_singleton.mp hu]; exact hp_ne) false hpt]
          obtain ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, _⟩ := hpt
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det (freeTowerData M₀ n).wf hB2
          cases hinst; cases hM
          obtain ⟨_, hp_R2, hp_nz2⟩ := hnz2 p (List.mem_singleton_self _)
          obtain ⟨hp_R2', hp_eq2⟩ := hp_eval K hK a hsp2
          have hne : t₁.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) ≠
              t₂.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) := by
            intro heq; apply hp_nz2; rw [hp_eq2, heq, sub_self]
          simp [hne]
        · obtain ⟨htop_pt, hiff, R, φ, hsp, hzero⟩ := (hresZ.2 K hK (le_trans hZ_le hb) a).1 st hZ hpt
          rw [hiff, trivialTowerStratum_holds_iff (freeTowerData M₀ n).wf
            (fun _ h => by simp at h) (fun _ h => by simp at h) true htop_pt]
          obtain ⟨hp_R, hp_z⟩ := hzero hp_def
          obtain ⟨hp_R', hp_eq⟩ := hp_eval K hK a hsp
          have heq : t₁.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) =
              t₂.evalK (fun i => if h : i < n then a ⟨i, h⟩ else 0) :=
            sub_eq_zero.mp (hp_eq.symm.trans hp_z)
          simp [heq]

/-! ## Section 2: Generic Soundness of `specializeStratumFuel` / `restrictStratumZero`, and `restrictStrataByTowerEqs` -/

/-- Generic soundness of `specializeStratumFuel`: any generic specialization on an output stratum
`st'` where `st'.nonzeros` do not vanish induces a generic specialization on `B_dst` where all
`ancestors`'s nonzeros do not vanish (and if `hsubGen` holds, also on `st.tower` with `st.nonzeros`
nonzero). -/
lemma specializeStratumFuel_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} (st : TowerStratum α₀ n) {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (st.tower.field eng.K₀) F_src}
    (hwf : TowerStratumWFAt M₀ st F_src M_src) :
    ∀ (dimFuel : ℕ) {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
      {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
      (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
      (ancestors : List (Σ s_a : TowerShape n, BaseTower α₀ s_a × List (s_a.Elem α₀)))
      (hanc_wf : AncestorsWF M₀ ancestors)
      (hsubGen : ∀ {Ω : Type} [Field Ω]
        (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_dst : Subring F_dst} {φ_dst : R_dst →+* Ω},
        TowerGenSpec eng.charP ι₀ hB_dst a R_dst φ_dst →
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
        ∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
          TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src)
      (st' : TowerStratum α₀ n),
      st' ∈ (specializeStratumFuel eng dimFuel B_dst ancestors st).2 →
      ∀ {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
        (hB' : TowerWF M₀ st'.tower F' M')
        {Ω : Type} [Field Ω]
        (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
        TowerGenSpec eng.charP ι₀ hB' a R' φ' →
        (∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
        (∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* Ω),
          TowerGenSpec eng.charP ι₀ hB_dst a R_dst φ_dst) ∧
        (∀ anc ∈ ancestors,
          ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
            {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
            TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
            ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) ∧
        (∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
          TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src ∧
          ∀ u ∈ st.nonzeros, ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0) := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hst'; simp [specializeStratumFuel] at hst'
  | succ df ih =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf hsubGen st' hst' F' _ M' hB' Ω _ hchar ι₀ a R' φ' hsp' hnz'
      dsimp only [specializeStratumFuel] at hst'
      -- Helper for recursive bad-locus branches:
      have hbad_gen : ∀ (cands : List (s_dst.Elem α₀)),
          (∀ b ∈ cands, M_dst.valid b) →
          st' ∈ (concatWithH <| cands.map fun b =>
            let (hRecB, recBs) := restrictBaseTowerZero eng B_dst b
            let (hSub, subStrats) := concatWithH <|
              recBs.map fun ⟨s'', B'', nz''⟩ =>
                specializeStratumFuel eng df B'' (⟨s'', B'', nz''⟩ :: ancestors) st
            (max hRecB hSub, subStrats)).2 →
          (∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* Ω),
            TowerGenSpec eng.charP ι₀ hB_dst a R_dst φ_dst) ∧
          (∀ anc ∈ ancestors,
            ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
              {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
              TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
              ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) ∧
          (∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
            TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src ∧
            ∀ u ∈ st.nonzeros, ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0) := by
        intro cands hc_v hmem
        rw [concatWithH_mem] at hmem
        obtain ⟨p1, hp1_mem, hst1⟩ := hmem
        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp1_mem
        rw [concatWithH_mem] at hst1
        obtain ⟨p2, hp2_mem, hst2⟩ := hst1
        obtain ⟨rec_br, hrec_mem, rfl⟩ := List.mem_map.mp hp2_mem
        have hrec_sp := restrictBaseTowerZero_spec engM n B_dst hB_dst b (hc_v b hb_mem)
        have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n B_dst hB_dst b (hc_v b hb_mem)
        obtain ⟨_, _, F'', instF'', M'', hB'', hnz''_wf⟩ := hrec_sp.1 rec_br hrec_mem
        have hanc_wf' : AncestorsWF M₀ (rec_br :: ancestors) := fun x hx =>
          (List.mem_cons.mp hx).elim
            (fun h => h ▸ ⟨F'', instF'', M'', hB'', fun u hu => (hnz''_wf u hu).1⟩) (hanc_wf x)
        have hsubGen' : ∀ {Ω' : Type} [Field Ω']
            (hchar' : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω' eng.charP))
            {ι₀' : F₀ →+* Ω'} {a' : Fin n → Ω'} {R'' : Subring F''} {φ'' : R'' →+* Ω'},
            TowerGenSpec eng.charP ι₀' hB'' a' R'' φ'' →
            (∀ anc ∈ rec_br :: ancestors,
              ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω'},
                TowerGenSpec eng.charP ι₀' hB_a a' R_a φ_a →
                ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
            ∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω'),
              TowerGenSpec eng.charP ι₀' hwf.towerWF a' R_src φ_src := by
          intro Ω' _ hchar' ι₀' a' R'' φ'' hsp'' hanc_nz''
          obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ := hrec_gen rec_br hrec_mem hB'' hchar' hsp''
            (hanc_nz'' rec_br (List.mem_cons_self ..) hsp'')
          exact hsubGen hchar' hsp_dst (fun anc hanc => hanc_nz'' anc (List.mem_cons_of_mem _ hanc))
        obtain ⟨⟨R'', φ'', hsp''⟩, hanc_all, hsrc_all⟩ :=
          ih rec_br.2.1 hB'' (rec_br :: ancestors) hanc_wf' hsubGen' st' hst2 hB' hchar hsp' hnz'
        obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ := hrec_gen rec_br hrec_mem hB'' hchar hsp''
          (hanc_all rec_br (List.mem_cons_self ..) hsp'')
        exact ⟨⟨R_dst, φ_dst, hsp_dst⟩, fun anc hanc => hanc_all anc (List.mem_cons_of_mem _ hanc), hsrc_all⟩
      -- Helper for direct branches on `B_dst`:
      have hvars_v := varsForSrc_valid eng.charP st.tower hB_dst
      cases hanc_ev : evalAncestorsNZ eng B_dst ancestors with
      | none => rw [hanc_ev] at hst'; simp at hst'
      | some panc =>
          rcases panc with ⟨ancD, ancDens⟩
          rw [hanc_ev] at hst'
          cases hnz_ev : evalListInTower eng.K₀ B_dst (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.nonzeros with
          | none => rw [hnz_ev] at hst'; simp at hst'
          | some pnz =>
              rcases pnz with ⟨nzD, den1⟩
              rw [hnz_ev] at hst'
              have hancD_wf := evalAncestorsNZ_valid_wf (eng := eng) hB_dst hanc_wf hanc_ev
              have hnzD_wf := evalListInTower_valid_wf hB_dst hwf.towerWF hvars_v hwf.nonzeros_valid hnz_ev
              by_cases hany : (ancD.any (B_dst.field eng.K₀).isZero || nzD.any (B_dst.field eng.K₀).isZero) = true
              · simp only [hany, ↓reduceIte] at hst'; simp at hst'
              · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hst'
                -- Shared helper: from `hsp_dst` on `B_dst` + `ancD, ancDens, nzD, den1` nonzero, deduce conclusion!
                have hdirect : ∀ (R_dst : Subring F_dst) (φ_dst : R_dst →+* Ω),
                    TowerGenSpec eng.charP ι₀ hB_dst a R_dst φ_dst →
                    (∀ u ∈ ancD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∀ u ∈ ancDens, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∀ u ∈ nzD, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∀ u ∈ den1, ∃ hu : M_dst.toF u ∈ R_dst, φ_dst ⟨M_dst.toF u, hu⟩ ≠ 0) →
                    (∃ (R_dst' : Subring F_dst) (φ_dst' : R_dst' →+* Ω),
                      TowerGenSpec eng.charP ι₀ hB_dst a R_dst' φ_dst') ∧
                    (∀ anc ∈ ancestors,
                      ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
                        {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω},
                        TowerGenSpec eng.charP ι₀ hB_a a R_a φ_a →
                        ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) ∧
                    (∃ (R_src : Subring F_src) (φ_src : R_src →+* Ω),
                      TowerGenSpec eng.charP ι₀ hwf.towerWF a R_src φ_src ∧
                      ∀ u ∈ st.nonzeros, ∃ hu : M_src.toF u ∈ R_src, φ_src ⟨M_src.toF u, hu⟩ ≠ 0) := by
                  intro R_dst φ_dst hsp_dst hancD_p hancDens_p hnzD_p hden1_p
                  have hanc_g := evalAncestorsNZ_genSound hF₀_frob hB_dst hchar hsp_dst
                    ancestors ancD ancDens hanc_wf hanc_ev hancD_p hancDens_p
                  obtain ⟨R_src, φ_src, hsp_src⟩ := hsubGen hchar hsp_dst hanc_g
                  refine ⟨⟨R_dst, φ_dst, hsp_dst⟩, hanc_g, R_src, φ_src, hsp_src, ?_⟩
                  let M_pow := if eng.charP == 0 then 0 else B_dst.maxFrobPow
                  obtain ⟨R_sh, φ_sh, hsp_sh, hR_iff, hφ_sh_eq⟩ :=
                    hsp_src.comp_frobPowK hchar hF₀_frob M_pow
                  obtain ⟨hlen_v, hval_v, hvars_g⟩ := varsForSrc_genSpec st.tower hsp_dst
                  obtain ⟨hlen_nz, hnz_eq⟩ := evalListInTower_genSound hsp_dst hsp_sh
                    _ hlen_v hval_v hvars_g st.nonzeros nzD den1 hwf.nonzeros_valid hnz_ev hden1_p
                  intro u hu
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
                  obtain ⟨hx_sh, hy_R, heq⟩ := hnz_eq ⟨idx, hidx⟩
                  have hx_R : M_src.toF st.nonzeros[idx] ∈ R_src := (hR_iff _).mp hx_sh
                  obtain ⟨hx_sh', hsh_val⟩ := hφ_sh_eq hx_R
                  obtain ⟨hy_R2, hy_ne⟩ := hnzD_p _ (List.getElem_mem (hlen_nz ▸ hidx))
                  refine ⟨hx_R, fun h0 => hy_ne ?_⟩
                  have h1 : φ_dst ⟨M_dst.toF (nzD[idx]'(hlen_nz ▸ hidx)), hy_R⟩ =
                      frobPowK eng.charP M_pow (φ_src ⟨M_src.toF st.nonzeros[idx], hx_R⟩) :=
                    heq.symm.trans hsh_val
                  rw [h0] at h1
                  have h2 : frobPowK eng.charP M_pow (0 : Ω) = 0 := by
                    unfold frobPowK; split_ifs with h
                    · rfl
                    · rcases hchar with h0' | ⟨hp, _⟩
                      · exact absurd h0' h
                      · exact zero_pow (pow_ne_zero M_pow hp.ne_zero)
                  rw [h2] at h1; convert h1
                by_cases htriv : isTrivialTowerCover st = true
                · simp only [htriv, ↓reduceIte] at hst'
                  rcases List.mem_cons.mp hst' with rfl | hbad_in
                  · obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_dst hB'
                    cases hinst; cases hM
                    exact hdirect R' φ' hsp'
                      (fun u hu => hnz' u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu)))))
                      (fun u hu => hnz' u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu)))))
                      (fun u hu => hnz' u (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hu))))
                      (fun u hu => hnz' u (List.mem_append_right _ (List.mem_append_right _ hu)))
                  · refine hbad_gen _ (fun b hb => ?_) hbad_in
                    obtain ⟨hb_in, _⟩ := List.mem_filter.mp hb
                    obtain ⟨c, hc, hbd⟩ := List.mem_flatMap.mp hb_in
                    have hc_v : M_dst.valid c := by
                      rcases List.mem_append.mp hc with h123 | h4
                      · rcases List.mem_append.mp h123 with h12 | h3
                        · rcases List.mem_append.mp h12 with h1 | h2
                          · exact hancD_wf.1 c h1
                          · exact (hancD_wf.2 c h2).1
                        · exact hnzD_wf.1 c h3
                      · exact (hnzD_wf.2 c h4).1
                    exact (elemDenoms_valid hB_dst c hc_v b hbd).1
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hst'
                  cases hcov_ev : evalPolyInTower eng.K₀ B_dst (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.coverPoly with
                  | none => rw [hcov_ev] at hst'; simp at hst'
                  | some pcov =>
                      rcases pcov with ⟨covD, den2⟩
                      rw [hcov_ev] at hst'
                      have hcovD_wf := evalPolyInTower_valid_wf hB_dst hwf.towerWF hvars_v hwf.cover_valid hcov_ev
                      by_cases hdd : (polyDeg (B_dst.field eng.K₀) covD == 0 ||
                          (B_dst.field eng.K₀).isZero (polyResultant (B_dst.field eng.K₀) covD
                            (polyDeriv (B_dst.field eng.K₀) covD))) = true
                      · simp only [hdd, ↓reduceIte] at hst'; simp at hst'
                      · simp only [hdd, Bool.false_eq_true, ↓reduceIte] at hst'
                        cases hgal_ev : specializeStratumFuel.evalGals eng s_dst B_dst st
                            (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.galElems with
                        | none => rw [hgal_ev] at hst'; simp at hst'
                        | some pgal =>
                            rcases pgal with ⟨galsD, den3⟩
                            rw [hgal_ev] at hst'
                            let sd := eng.splitTower B_dst covD
                            let L_c := extField (B_dst.field eng.K₀) sd.minpoly
                            let covL := covD.map (polyC (B_dst.field eng.K₀))
                            cases hfind : sd.roots.find? (fun r => L_c.isZero (polyEval L_c covL r)) with
                            | none => rw [hfind] at hst'; simp at hst'
                            | some α₁ =>
                                rw [hfind] at hst'
                                rcases List.mem_cons.mp hst' with rfl | hbad_in
                                · obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hB_dst hB'
                                  cases hinst; cases hM
                                  exact hdirect R' φ' hsp'
                                    (fun u hu => hnz' u (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))))))))
                                    (fun u hu => hnz' u (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))))))
                                    (fun u hu => hnz' u (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu)))))))
                                    (fun u hu => hnz' u (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hu))))))
                                · -- For the recursive bad-locus branches, we need `∀ b ∈ badSD, M_dst.valid b`.
                                  -- Since `covD` is separable (disc ≠ 0) and `evalGals = evalPolyListInTower`,
                                  -- wait: we can deduce `M_dst.valid b` from `engM.splitTower_spec`!
                                  -- Even simpler: let's prove `hcovD_sepF` via `polyResultant_spec`!
                                  have hgal_eq : evalPolyListInTower eng.K₀ B_dst
                                      (st.tower.varsForSrc eng.K₀ eng.charP B_dst) st.galElems = some (galsD, den3) := by
                                    have haux : ∀ gs, specializeStratumFuel.evalGals eng s_dst B_dst st
                                        (st.tower.varsForSrc eng.K₀ eng.charP B_dst) gs =
                                        evalPolyListInTower eng.K₀ B_dst
                                          (st.tower.varsForSrc eng.K₀ eng.charP B_dst) gs := fun gs => by
                                      induction gs with
                                      | nil => rfl
                                      | cons g rest ihG =>
                                          simp only [specializeStratumFuel.evalGals, evalPolyListInTower, ihG]
                                          cases evalPolyInTower eng.K₀ B_dst _ g with
                                          | none => rfl
                                          | some p => cases evalPolyListInTower eng.K₀ B_dst _ rest <;> rfl
                                    rw [← haux]; exact hgal_ev
                                  have hvars_len : (st.tower.varsForSrc eng.K₀ eng.charP B_dst).length = n := by
                                    unfold BaseTower.varsForSrc
                                    by_cases hp0 : eng.charP = 0
                                    · simp [hp0]
                                    · simp [beq_false_of_ne hp0, B_dst.frobPows_length, st.tower.frobPows_length]
                                  have hgalD_wf := evalPolyListInTower_valid_wf hB_dst hwf.towerWF ⟨hvars_len, hvars_v⟩
                                    st.galElems (fun g hg => (hwf.gal_valid g hg).1) hgal_eq
                                  -- Use `towerGenSpec_self` to get `hcovD_mon`, `hcovD_deg`, `hcovD_sepF`:
                                  let Ω_dst := AlgebraicClosure F_dst
                                  let ι_dst : F_dst →+* Ω_dst := algebraMap F_dst Ω_dst
                                  have hcharΩ : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω_dst eng.charP) := by
                                    rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp, hcp, _⟩
                                    · exact Or.inl h0
                                    · right; refine ⟨hp, ?_⟩
                                      obtain ⟨hι0, _, _, _, _, _, _, _⟩ :=
                                        towerGenSpec_self (p := 0) hB_dst Ω_dst (Or.inl rfl) ι_dst
                                      exact (RingHom.charP_iff_charP hι0 eng.charP).mp hcp
                                  obtain ⟨ι₀_g, a_g, R_g, φ_g, _, hsp_g, _, hφ_g_all⟩ :=
                                    towerGenSpec_self (p := eng.charP) hB_dst Ω_dst hcharΩ ι_dst
                                  have hancD_ne : ∀ u ∈ ancD, M_dst.toF u ≠ 0 := fun u hu h0 =>
                                    hany (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨u, hu, (M_dst.isZero_iff (hancD_wf.1 u hu)).mpr h0⟩)))
                                  have hanc_g_nz := evalAncestorsNZ_genSound hF₀_frob hB_dst hcharΩ hsp_g
                                    ancestors ancD ancDens hanc_wf hanc_ev
                                    (fun u hu => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF u); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hancD_ne u hu)⟩)
                                    (fun d hd => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF d); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hancD_wf.2 d hd).2⟩)
                                  obtain ⟨R_src_g, φ_src_g, hsp_src_g⟩ := hsubGen hcharΩ hsp_g hanc_g_nz
                                  obtain ⟨R_sh_g, φ_sh_g, hsp_sh_g, _, _⟩ :=
                                    hsp_src_g.comp_frobPowK hcharΩ hF₀_frob (if eng.charP == 0 then 0 else B_dst.maxFrobPow)
                                  obtain ⟨hlen_vg, hval_vg, hvars_g⟩ := varsForSrc_genSpec st.tower hsp_g
                                  obtain ⟨hcov_R_g, hcovD_R_g, hcov_eq_g⟩ := evalPolyInTower_genSound hsp_g hsp_sh_g
                                    _ hlen_vg hval_vg hvars_g st.coverPoly covD den2 hwf.cover_valid hcov_ev
                                    (fun d hd => let ⟨hR, heq⟩ := hφ_g_all (M_dst.toF d); ⟨hR, by rw [heq]; exact (map_ne_zero ι_dst).mpr (hcovD_wf.2 d hd).2⟩)
                                  have hcovD_map_g : polyMapSubring φ_sh_g (M_src.polyToF st.coverPoly) hcov_R_g =
                                      (M_dst.polyToF covD).map ι_dst := by
                                    rw [hcov_eq_g]; ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map]
                                    exact (hφ_g_all ((M_dst.polyToF covD).coeff j)).choose_spec
                                  obtain ⟨hm1, hdeg_sh⟩ := polyMapSubring_monic φ_sh_g hcov_R_g hwf.cover_monic
                                  have hcovD_mon : (M_dst.polyToF covD).Monic := by
                                    have hm1' : ((M_dst.polyToF covD).map ι_dst).Monic := by rw [← hcovD_map_g]; exact hm1
                                    rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply ι_dst.injective
                                    rw [map_one, ← Polynomial.coeff_map, ← Polynomial.natDegree_map_eq_of_injective ι_dst.injective]
                                    exact hm1'.leadingCoeff
                                  have hcovD_deg : 1 ≤ (M_dst.polyToF covD).natDegree := by
                                    have hnd1 : (M_dst.polyToF covD).natDegree = (M_src.polyToF st.coverPoly).natDegree := by
                                      rw [← Polynomial.natDegree_map_eq_of_injective ι_dst.injective, ← hcovD_map_g]; exact hdeg_sh
                                    rw [hnd1]; exact hwf.cover_irred.natDegree_pos
                                  have hdisc_v : M_dst.valid (polyResultant (B_dst.field eng.K₀) covD (polyDeriv (B_dst.field eng.K₀) covD)) :=
                                    (M_dst.polyResultant_spec ι_dst hcovD_wf.1 (M_dst.polyValid_deriv hcovD_wf.1)).1
                                  have hdisc_ne : M_dst.toF (polyResultant (B_dst.field eng.K₀) covD (polyDeriv (B_dst.field eng.K₀) covD)) ≠ 0 :=
                                    fun h0 => hdd (Bool.or_eq_true_iff.mpr (Or.inr ((M_dst.isZero_iff hdisc_v).mpr h0)))
                                  have hcovD_sepF : (M_dst.polyToF covD).Separable := by
                                    obtain ⟨_, _, hiff⟩ := polyResultant_deriv_sep_iff
                                      ((RingHom.id F_dst).comp (⊤ : Subring F_dst).subtype)
                                      hcovD_wf.1 hcovD_mon hcovD_deg (fun _ => Subring.mem_top _)
                                    have hsep_id := hiff.mp hdisc_ne
                                    have heq_id : polyMapSubring ((RingHom.id F_dst).comp (⊤ : Subring F_dst).subtype)
                                        (M_dst.polyToF covD) (fun _ => Subring.mem_top _) = M_dst.polyToF covD := by
                                      ext j; rw [polyMapSubring_coeff]; rfl
                                    rwa [heq_id] at hsep_id
                                  obtain ⟨hm_v, _, _, hroots_v, _, _, hsd_gal_v, _, _, _⟩ :=
                                    engM.splitTower_spec hB_dst covD hcovD_wf.1 hcovD_mon.ne_zero hcovD_sepF
                                  have hdiscSD_v : M_dst.valid (polyResultant (B_dst.field eng.K₀) sd.minpoly (polyDeriv (B_dst.field eng.K₀) sd.minpoly)) :=
                                    (M_dst.polyResultant_spec ι_dst hm_v (M_dst.polyValid_deriv hm_v)).1
                                  refine hbad_gen _ (fun b hb => ?_) hbad_in
                                  obtain ⟨hb_in, _⟩ := List.mem_filter.mp hb
                                  rcases List.mem_cons.mp hb_in with rfl | hb'
                                  · exact hdiscSD_v
                                  · rcases List.mem_append.mp hb' with h1 | h2
                                    · exact (elemDenoms_valid hB_dst _ hdiscSD_v b h1).1
                                    · simp only [List.mem_append, List.mem_flatMap, polyDenoms] at h2
                                      rcases h2 with ((((⟨c, hc, hd⟩ | ⟨g, hg, c, hc, hd⟩) | ⟨r, hr, c, hc, hd⟩) | ⟨c, hc, hd⟩) | ⟨c, hc, hd⟩) | ⟨g, hg, c, hc, hd⟩
                                      · exact (elemDenoms_valid hB_dst c (hm_v c hc) b hd).1
                                      · exact (elemDenoms_valid hB_dst c ((hsd_gal_v g hg).1 c hc) b hd).1
                                      · exact (elemDenoms_valid hB_dst c ((hroots_v r hr).1 c hc) b hd).1
                                      · have hc_v : M_dst.valid c := by
                                          rcases List.mem_cons.mp hc with rfl | hc'
                                          · exact hdisc_v
                                          · simp only [List.mem_append] at hc'
                                            rcases hc' with ((((h | h) | h) | h) | h) | h
                                            · exact hancD_wf.1 c h
                                            · exact (hancD_wf.2 c h).1
                                            · exact hnzD_wf.1 c h
                                            · exact (hnzD_wf.2 c h).1
                                            · exact (hcovD_wf.2 c h).1
                                            · exact (hgalD_wf.2.2 c h).1
                                        exact (elemDenoms_valid hB_dst c hc_v b hd).1
                                      · exact (elemDenoms_valid hB_dst c (hcovD_wf.1 c hc) b hd).1
                                      · exact (elemDenoms_valid hB_dst c (hgalD_wf.2.1 g hg c hc) b hd).1

/-- Generic soundness of `restrictStratumZero`: any generic specialization on `st' ∈ (restrictStratumZero eng st e).2`
where `st'.nonzeros` do not vanish induces a generic specialization on `st.tower` where `st.nonzeros`
do not vanish and `e` vanishes (provided its `elemDenoms` do not vanish). -/
lemma restrictStratumZero_genSound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} (st : TowerStratum α₀ n) {F : Type} [Field F]
    {M : CompFieldModel (st.tower.field eng.K₀) F}
    (hwf : TowerStratumWFAt M₀ st F M) (e : st.shape.Elem α₀) (he_v : M.valid e)
    (st' : TowerStratum α₀ n) (hst' : st' ∈ (restrictStratumZero eng st e).2)
    {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
    (hB' : TowerWF M₀ st'.tower F' M')
    {Ω : Type} [Field Ω]
    (hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
    {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω}
    (hsp' : TowerGenSpec eng.charP ι₀ hB' a R' φ')
    (hnz' : ∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) :
    ∃ (R : Subring F) (φ : R →+* Ω),
      TowerGenSpec eng.charP ι₀ hwf.towerWF a R φ ∧
      (∀ u ∈ st.nonzeros, ∃ hu : M.toF u ∈ R, φ ⟨M.toF u, hu⟩ ≠ 0) ∧
      ((∀ d ∈ elemDenoms eng.K₀ st.tower e, ∃ hd : M.toF d ∈ R, φ ⟨M.toF d, hd⟩ ≠ 0) →
        ∃ he : M.toF e ∈ R, φ ⟨M.toF e, he⟩ = 0) := by
  dsimp only [restrictStratumZero] at hst'
  rw [concatWithH_mem] at hst'
  obtain ⟨p, hp_mem, hst'_in⟩ := hst'
  obtain ⟨br, hbr_mem, rfl⟩ := List.mem_map.mp hp_mem
  have hrec_sp := restrictBaseTowerZero_spec engM n st.tower hwf.towerWF e he_v
  have hrec_gen := restrictBaseTowerZero_genSound engM hF₀_frob n st.tower hwf.towerWF e he_v
  obtain ⟨_, _, F_b, instF_b, M_b, hB_b, hnz_b_wf⟩ := hrec_sp.1 br hbr_mem
  have hanc_wf : AncestorsWF M₀ [br] := fun x hx => by
    rw [List.mem_singleton.mp hx]; exact ⟨F_b, instF_b, M_b, hB_b, fun u hu => (hnz_b_wf u hu).1⟩
  have hsubGen : ∀ {Ω' : Type} [Field Ω']
      (hchar' : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω' eng.charP))
      {ι₀' : F₀ →+* Ω'} {a' : Fin n → Ω'} {R_b : Subring F_b} {φ_b : R_b →+* Ω'},
      TowerGenSpec eng.charP ι₀' hB_b a' R_b φ_b →
      (∀ anc ∈ ([br] : List _),
        ∀ {F_a : Type} [Field F_a] {M_a : CompFieldModel (anc.2.1.field eng.K₀) F_a}
          {hB_a : TowerWF M₀ anc.2.1 F_a M_a} {R_a : Subring F_a} {φ_a : R_a →+* Ω'},
          TowerGenSpec eng.charP ι₀' hB_a a' R_a φ_a →
          ∀ u ∈ anc.2.2, ∃ hu : M_a.toF u ∈ R_a, φ_a ⟨M_a.toF u, hu⟩ ≠ 0) →
      ∃ (R_src : Subring F) (φ_src : R_src →+* Ω'),
        TowerGenSpec eng.charP ι₀' hwf.towerWF a' R_src φ_src := by
    intro Ω' _ hchar' ι₀' a' R_b φ_b hsp_b hanc_nz
    obtain ⟨R_src, φ_src, hsp_src, _⟩ :=
      hrec_gen br hbr_mem hB_b hchar' hsp_b (hanc_nz br (List.mem_singleton_self _) hsp_b)
    exact ⟨R_src, φ_src, hsp_src⟩
  obtain ⟨⟨R_b, φ_b, hsp_b⟩, hanc_all, ⟨R_src, φ_src, hsp_src, hnz_src⟩⟩ :=
    specializeStratumFuel_genSound engM hF₀_frob st hwf (br.1.dim + 1) br.2.1 hB_b [br] hanc_wf
      hsubGen st' hst'_in hB' hchar hsp' hnz'
  obtain ⟨R_src2, φ_src2, hsp_src2, he0⟩ :=
    hrec_gen br hbr_mem hB_b hchar hsp_b (hanc_all br (List.mem_singleton_self _) hsp_b)
  obtain ⟨rfl, hφ_eq⟩ := TowerGenSpec.det hsp_src hsp_src2; cases hφ_eq
  exact ⟨R_src, φ_src, hsp_src, hnz_src, he0⟩

private lemma towerWF_var_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M) :
    ∀ (i : ℕ), M.valid (B.var K₀ i) := by
  induction hB with
  | base => intro _; exact M₀.valid_zero
  | free _ ih =>
      intro i; cases i with
      | zero => exact (rfX_spec _).1
      | succ j => exact (rfC_spec _ (ih j)).1
  | @alg _ _ B' F' _ M' _ g hg_v hg_mon hg_irred _ _ ih =>
      haveI : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      intro i; cases i with
      | zero =>
          dsimp only [BaseTower.var]
          obtain ⟨_, hr_v, _, hr_deg⟩ := M'.polyDivMod_spec M'.polyValid_X hg_v hg_mon.ne_zero
          exact ⟨hr_v, hr_deg⟩
      | succ j =>
          dsimp only [BaseTower.var, BaseTower.liftAlg]
          exact ⟨M'.polyValid_C (ih j),
            Or.inr (by rw [M'.polyToF_C (ih j), Polynomial.natDegree_C]; exact hg_irred.natDegree_pos)⟩

private lemma towerSpec_free_inv {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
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

private lemma towerSpec_alg_inv {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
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

private lemma tailVarsForSrc_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} (p : ℕ) {n k : ℕ} (offset : ℕ) (hoff : offset + 1 + k = n)
    {s₂' : TowerShape k} (B₂' : BaseTower α₀ s₂')
    {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} (hB : TowerWF M₀ B F M) :
    let K := B.field K₀
    let M_exp := if p == 0 then 0 else B.maxFrobPow
    let tailVars := (B.allVars K₀).drop (offset + 1)
    let tailEd := B.frobPows.drop (offset + 1)
    let vars :=
      if p == 0 then tailVars
      else ((tailVars.zip (tailEd.zip B₂'.frobPows)).map fun (w, (ed, es)) =>
        K.pow w (p ^ (M_exp - ed + es)))
    vars.length = k ∧ ∀ v ∈ vars, M.valid v := by
  have hvar_v : ∀ i : Fin n, M.valid (B.var K₀ i.val) := fun i => towerWF_var_valid hB i.val
  have htv_len : ((B.allVars K₀).drop (offset + 1)).length = k := by
    simp [BaseTower.allVars]; omega
  have hte_len : (B.frobPows.drop (offset + 1)).length = k := by
    simp [B.frobPows_length]; omega
  by_cases hp : p = 0
  · subst hp
    refine ⟨by simpa using htv_len, fun v hv => ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte] at hv
    have hv' := List.mem_of_mem_drop hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    exact hvar_v ⟨j, List.mem_range.mp hj⟩
  · have hp_f : (p == 0) = false := beq_false_of_ne hp
    refine ⟨by simp [hp_f, htv_len, hte_len, B₂'.frobPows_length], fun v hv => ?_⟩
    simp only [hp_f, Bool.false_eq_true, ↓reduceIte] at hv
    obtain ⟨⟨w, ed, es⟩, hmem, rfl⟩ := List.mem_map.mp hv
    have hw_mem : w ∈ (B.allVars K₀).drop (offset + 1) := (List.of_mem_zip hmem).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hw_mem)
    exact M.valid_pow (hvar_v ⟨j, List.mem_range.mp hj⟩) _

private lemma tailVarsForSrc_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n k : ℕ} (offset : ℕ) (hoff : offset + 1 + k = n)
    {s₂' : TowerShape k} (B₂' : BaseTower α₀ s₂')
    {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field eng.K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → K} {R : Subring F} {φ : R →+* K}
    (hsp : TowerSpec engM hK hB a R φ) :
    let K_c := B.field eng.K₀
    let M_exp := if eng.charP == 0 then 0 else B.maxFrobPow
    let tailVars := (B.allVars eng.K₀).drop (offset + 1)
    let tailEd := B.frobPows.drop (offset + 1)
    let vars :=
      if eng.charP == 0 then tailVars
      else ((tailVars.zip (tailEd.zip B₂'.frobPows)).map fun (w, (ed, es)) =>
        K_c.pow w (eng.charP ^ (M_exp - ed + es)))
    ∃ hlen : vars.length = k,
      ∀ i : Fin k,
        M.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R,
          φ ⟨M.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp
              (frobPowK eng.charP (B₂'.frobPows.getD i.val 0) (a ⟨offset + 1 + i.val, by omega⟩)) := by
  intro K_c M_exp tailVars tailEd vars
  obtain ⟨hlen, _⟩ := tailVarsForSrc_valid eng.charP offset hoff B₂' hB
  refine ⟨hlen, fun i => ?_⟩
  have hlt_n : offset + 1 + i.val < n := by omega
  obtain ⟨hv, hmem, heq⟩ := hsp.var_spec ⟨offset + 1 + i.val, hlt_n⟩
  by_cases hp : eng.charP = 0
  · have hvars_eq : vars[i.val]'(hlen.symm ▸ i.isLt) = B.var eng.K₀ (offset + 1 + i.val) := by
      simp [vars, hp, tailVars, BaseTower.allVars]
    rw [hvars_eq]
    simp only [hp, frobPowK_zero_char] at heq ⊢
    exact ⟨hv, hmem, heq⟩
  · have hp_f : (eng.charP == 0) = false := beq_false_of_ne hp
    let ed := B.frobPows.getD (offset + 1 + i.val) 0
    let es := B₂'.frobPows.getD i.val 0
    have hed_le : ed ≤ B.maxFrobPow := B.frobPows_getD_le_maxFrobPow (offset + 1 + i.val)
    have hvars_eq : vars[i.val]'(hlen.symm ▸ i.isLt) =
        K_c.pow (B.var eng.K₀ (offset + 1 + i.val)) (eng.charP ^ (B.maxFrobPow - ed + es)) := by
      have hi1 : i.val < tailVars.length := by simp [tailVars, BaseTower.allVars]; omega
      have hi2 : i.val < tailEd.length := by simp [tailEd, B.frobPows_length]; omega
      have hi3 : i.val < B₂'.frobPows.length := by rw [B₂'.frobPows_length]; exact i.isLt
      have h1 : tailVars[i.val]'hi1 = B.var eng.K₀ (offset + 1 + i.val) := by
        simp [tailVars, BaseTower.allVars]
      have h2 : tailEd[i.val]'hi2 = ed := by
        have hlt : offset + 1 + i.val < B.frobPows.length := by rw [B.frobPows_length]; exact hlt_n
        simp [tailEd, ed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have h3 : B₂'.frobPows[i.val]'hi3 = es := by
        simp [es, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi3]
      simp [vars, hp_f, M_exp, h1, h2, h3]
    rw [hvars_eq]
    have hpow_v := M.valid_pow hv (eng.charP ^ (B.maxFrobPow - ed + es))
    have hpow_toF := M.toF_pow hv (eng.charP ^ (B.maxFrobPow - ed + es))
    have hpow_mem : M.toF (K_c.pow (B.var eng.K₀ (offset + 1 + i.val))
        (eng.charP ^ (B.maxFrobPow - ed + es))) ∈ R := by
      rw [hpow_toF]; exact R.pow_mem hmem _
    refine ⟨hpow_v, hpow_mem, ?_⟩
    have hsub : (⟨M.toF (K_c.pow (B.var eng.K₀ (offset + 1 + i.val))
        (eng.charP ^ (B.maxFrobPow - ed + es))), hpow_mem⟩ : R) =
        ⟨M.toF (B.var eng.K₀ (offset + 1 + i.val)), hmem⟩ ^ (eng.charP ^ (B.maxFrobPow - ed + es)) :=
      Subtype.ext hpow_toF
    rw [hsub, map_pow, heq]
    simp only [M_exp, hp_f, Bool.false_eq_true, ↓reduceIte, frobPowK, hp, ed, es]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 2; omega

private lemma tailVarsForSrc_genSpec {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} {p : ℕ} {Ω : Type*} [Field Ω] {ι₀ : F₀ →+* Ω}
    {n k : ℕ} (offset : ℕ) (hoff : offset + 1 + k = n)
    {s₂' : TowerShape k} (B₂' : BaseTower α₀ s₂')
    {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
    {M : CompFieldModel (B.field K₀) F} {hB : TowerWF M₀ B F M}
    {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
    (hsp : TowerGenSpec p ι₀ hB a R φ) :
    let K_c := B.field K₀
    let M_exp := if p == 0 then 0 else B.maxFrobPow
    let tailVars := (B.allVars K₀).drop (offset + 1)
    let tailEd := B.frobPows.drop (offset + 1)
    let vars :=
      if p == 0 then tailVars
      else ((tailVars.zip (tailEd.zip B₂'.frobPows)).map fun (w, (ed, es)) =>
        K_c.pow w (p ^ (M_exp - ed + es)))
    ∃ hlen : vars.length = k,
      (∀ v ∈ vars, M.valid v) ∧
      ∀ i : Fin k,
        ∃ hv : M.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R,
          φ ⟨M.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK p (B₂'.frobPows.getD i.val 0)
              (frobPowK p M_exp (a ⟨offset + 1 + i.val, by omega⟩)) := by
  intro K_c M_exp tailVars tailEd vars
  obtain ⟨hlen, hval⟩ := tailVarsForSrc_valid p offset hoff B₂' hB
  refine ⟨hlen, hval, fun i => ?_⟩
  have hlt_n : offset + 1 + i.val < n := by omega
  obtain ⟨hmem, heq⟩ := hsp.var_mem ⟨offset + 1 + i.val, hlt_n⟩
  by_cases hp : p = 0
  · subst hp
    have hvars_eq : vars[i.val]'(hlen.symm ▸ i.isLt) = B.var K₀ (offset + 1 + i.val) := by
      simp [vars, tailVars, BaseTower.allVars]
    rw [hvars_eq]
    simp only [frobPowK_zero_char] at heq ⊢
    exact ⟨hmem, heq⟩
  · have hp_f : (p == 0) = false := beq_false_of_ne hp
    let ed := B.frobPows.getD (offset + 1 + i.val) 0
    let es := B₂'.frobPows.getD i.val 0
    have hed_le : ed ≤ B.maxFrobPow := B.frobPows_getD_le_maxFrobPow (offset + 1 + i.val)
    have hvars_eq : vars[i.val]'(hlen.symm ▸ i.isLt) =
        K_c.pow (B.var K₀ (offset + 1 + i.val)) (p ^ (B.maxFrobPow - ed + es)) := by
      have hi1 : i.val < tailVars.length := by simp [tailVars, BaseTower.allVars]; omega
      have hi2 : i.val < tailEd.length := by simp [tailEd, B.frobPows_length]; omega
      have hi3 : i.val < B₂'.frobPows.length := by rw [B₂'.frobPows_length]; exact i.isLt
      have h1 : tailVars[i.val]'hi1 = B.var K₀ (offset + 1 + i.val) := by
        simp [tailVars, BaseTower.allVars]
      have h2 : tailEd[i.val]'hi2 = ed := by
        have hlt : offset + 1 + i.val < B.frobPows.length := by rw [B.frobPows_length]; exact hlt_n
        simp [tailEd, ed, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have h3 : B₂'.frobPows[i.val]'hi3 = es := by
        simp [es, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi3]
      simp [vars, hp_f, M_exp, h1, h2, h3]
    rw [hvars_eq]
    have hv : M.valid (B.var K₀ (offset + 1 + i.val)) := towerWF_var_valid hB (offset + 1 + i.val)
    have hpow_toF := M.toF_pow hv (p ^ (B.maxFrobPow - ed + es))
    have hpow_mem : M.toF (K_c.pow (B.var K₀ (offset + 1 + i.val))
        (p ^ (B.maxFrobPow - ed + es))) ∈ R := by
      rw [hpow_toF]; exact R.pow_mem hmem _
    refine ⟨hpow_mem, ?_⟩
    have hsub : (⟨M.toF (K_c.pow (B.var K₀ (offset + 1 + i.val))
        (p ^ (B.maxFrobPow - ed + es))), hpow_mem⟩ : R) =
        ⟨M.toF (B.var K₀ (offset + 1 + i.val)), hmem⟩ ^ (p ^ (B.maxFrobPow - ed + es)) :=
      Subtype.ext hpow_toF
    rw [hsub, map_pow, heq]
    simp only [M_exp, hp_f, Bool.false_eq_true, ↓reduceIte, frobPowK, hp, ed, es]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 2; omega

set_option maxHeartbeats 800000 in
/-- `restrictStratumByAlgEqFuel` restricts a stratum `st` to `g(x_offset^{p^{e₂}}) = 0`,
producing strata where both pointwise `TowerSpec.alg` and generic `TowerGenSpec.alg` hold on
`.alg B₂' g e₂`! -/
lemma restrictStratumByAlgEqFuel_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n k : ℕ} (offset : ℕ) (hoff : offset + 1 + k = n)
    {s₂' : TowerShape k} (B₂' : BaseTower α₀ s₂')
    {F₂' : Type} [Field F₂'] {M₂' : CompFieldModel (B₂'.field eng.K₀) F₂'}
    (hB₂' : TowerWF M₀ B₂' F₂' M₂')
    (g : Poly (s₂'.Elem α₀)) (hg_v : M₂'.PolyValid g)
    (hg_mon : (M₂'.polyToF g).Monic) (hg_irred : Irreducible (M₂'.polyToF g))
    [Fact (Irreducible (M₂'.polyToF g))]
    (hg_sep : (M₂'.polyToF g).Separable) (e₂ : ℕ) :
    ∀ (dimFuel : ℕ) (st : TowerStratum α₀ n),
      TowerStratumWF M₀ st → CoverDefinedOfNZ engM st → st.shape.dim < dimFuel →
      (bound0 : ℕ) →
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        bound0 ≤ bound → ∀ (a : Fin n → K), st.PointOn engM hK a →
        ∃ (R₂' : Subring F₂') (φ₂' : R₂' →+* K),
          TowerSpec engM hK hB₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) R₂' φ₂') →
      (∀ {F_s : Type} [Field F_s] {M_s : CompFieldModel (st.tower.field eng.K₀) F_s}
        (hB_s : TowerWF M₀ st.tower F_s M_s)
        {Ω : Type} [Field Ω]
        (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
        {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R_s : Subring F_s} {φ_s : R_s →+* Ω},
        TowerGenSpec eng.charP ι₀ hB_s a R_s φ_s →
        (∀ u ∈ st.nonzeros, ∃ hu : M_s.toF u ∈ R_s, φ_s ⟨M_s.toF u, hu⟩ ≠ 0) →
        ∃ (R₂' : Subring F₂') (φ₂' : R₂' →+* Ω),
          TowerGenSpec eng.charP ι₀ hB₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) R₂' φ₂') →
      let res := restrictStratumByAlgEqFuel eng B₂' g e₂ offset dimFuel st
      (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
        towerStratumHeight eng.elemHeight st' ≤ res.1) ∧
      (∀ st' ∈ res.2,
        ∀ {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
          (hB' : TowerWF M₀ st'.tower F' M')
          {Ω : Type} [Field Ω]
          (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
          {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
          TowerGenSpec eng.charP ι₀ hB' a R' φ' →
          (∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
          ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* Ω),
            TowerGenSpec eng.charP ι₀ (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
              (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max (max bound0 (polyHeightTower eng.elemHeight g)) res.1 ≤ bound →
        ∀ (a : Fin n → K),
          (∀ st' ∈ res.2, st'.PointOn engM hK a →
            st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
            ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
              TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
          (st.PointOn engM hK a →
            TowerDefinedAt engM hK st.tower a →
            (∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
              TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) →
            (∀ c ∈ g, ElemDefinedAt engM hK B₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) c) →
            ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ hdim; omega
  | succ df ih =>
      intro st ⟨F, instF, M, hwf⟩ hcov_def hdim bound0 htailPt htailGen
      dsimp only [restrictStratumByAlgEqFuel]
      let K_c := st.tower.field eng.K₀
      let p := eng.charP
      let M_exp := if p == 0 then 0 else st.tower.maxFrobPow
      let tailVars := (st.tower.allVars eng.K₀).drop (offset + 1)
      let tailEd := st.tower.frobPows.drop (offset + 1)
      let vars :=
        if p == 0 then tailVars
        else ((tailVars.zip (tailEd.zip B₂'.frobPows)).map fun (w, (ed, es)) =>
          K_c.pow w (p ^ (M_exp - ed + es)))
      obtain ⟨hvars_len, hvars_v⟩ := tailVarsForSrc_valid p offset hoff B₂' hwf.towerWF
      cases hg_ev : evalPolyInTower eng.K₀ st.tower vars g with
      | none =>
          refine ⟨fun _ h => by simp at h, fun _ h => by simp at h,
            fun K _ _ bound hK hb a => ⟨fun _ h => by simp at h, ?_⟩⟩
          intro hst_pt _ ⟨R₂, φ₂, hsp₂⟩ hg_def
          obtain ⟨R₂', φ₂', hsp₂', _, _⟩ :=
            towerSpec_alg_inv (hB' := hB₂') (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp₂
          obtain ⟨F_s, _, M_s, hB_s, R_s, φ_s, hsp_s, _⟩ := hst_pt
          obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB_s; cases hinst; cases hM
          obtain ⟨hlen_v, hvars_sp⟩ := tailVarsForSrc_spec offset hoff B₂' hsp_s
          have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, p, h0]
          have htail_eq : (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ =
              (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) := by
            funext i; exact congrArg a (Fin.ext (by dsimp; omega))
          rw [htail_eq] at hsp₂'
          obtain ⟨gD', dens', hsome, _⟩ := evalPolyInTower_defined_some hsp_s M_exp hM0 hsp₂'
            hlen_v hvars_sp g hg_v hg_def
          rw [hsome] at hg_ev; cases hg_ev
      | some pg =>
          rcases pg with ⟨gD, dens⟩
          have hgD_wf := evalPolyInTower_valid_wf hwf.towerWF hB₂' hvars_v hg_v hg_ev
          let w0 := st.tower.var eng.K₀ offset
          let ed0 := st.tower.frobPows.getD offset 0
          let v0 := if p == 0 then w0 else K_c.pow w0 (p ^ (M_exp - ed0 + e₂))
          have hw0_v : M.valid w0 := towerWF_var_valid hwf.towerWF offset
          have hv0_v : M.valid v0 := by
            dsimp only [v0]; split_ifs
            · exact hw0_v
            · exact M.valid_pow hw0_v _
          let val := polyEval K_c gD v0
          have hval_v : M.valid val :=
            (polyEval_spec_subring ((RingHom.id F).comp (⊤ : Subring F).subtype)
              hgD_wf.1 (fun _ => Subring.mem_top _) hv0_v (Subring.mem_top _)).1
          let badG := ((val :: dens).flatMap (elemDenoms eng.K₀ st.tower)).filter fun b => !K_c.isZero b
          let st1 : TowerStratum α₀ n := { st with nonzeros := badG ++ dens ++ st.nonzeros }
          have hbadG_wf : ∀ b ∈ badG, M.valid b ∧ M.toF b ≠ 0 := by
            intro b hb
            obtain ⟨hb_in, _⟩ := List.mem_filter.mp hb
            obtain ⟨c, hc, hbd⟩ := List.mem_flatMap.mp hb_in
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact elemDenoms_valid hwf.towerWF val hval_v b hbd
            · exact elemDenoms_valid hwf.towerWF c (hgD_wf.2 c hc').1 b hbd
          have hst1_wf : TowerStratumWFAt M₀ st1 F M := {
            towerWF := hwf.towerWF
            nonzeros_valid := fun u hu => by
              rcases List.mem_append.mp hu with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact (hbadG_wf u h1).1
                · exact (hgD_wf.2 u h2).1
              · exact hwf.nonzeros_valid u h3
            nonzeros_ne_zero := fun u hu => by
              rcases List.mem_append.mp hu with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · exact (hbadG_wf u h1).2
                · exact (hgD_wf.2 u h2).2
              · exact hwf.nonzeros_ne_zero u h3
            cover_valid := hwf.cover_valid
            cover_monic := hwf.cover_monic
            cover_irred := hwf.cover_irred
            cover_sep := hwf.cover_sep
            gal_valid := hwf.gal_valid
            gal_splits := hwf.gal_splits
            gal_nodup := hwf.gal_nodup
            gal_length := hwf.gal_length
            con_length := hwf.con_length
            con_closed := hwf.con_closed
          }
          have hst1_cov : CoverDefinedOfNZ engM st1 := by
            intro K _ _ bound hK hb a F2 _ M2 hB2 R2 φ2 hsp2 hnz2
            have hb_st : towerStratumHeight eng.elemHeight st ≤ bound := by
              dsimp only [towerStratumHeight, st1] at hb ⊢
              have h1 := le_trans (foldl_max_le _ st.galElems _).1 hb
              have h2 : st.nonzeros.foldl (fun acc u => max acc (elemHeightTower eng.elemHeight u))
                    (towerHeight eng.elemHeight st.tower) ≤
                  (badG ++ dens ++ st.nonzeros).foldl (fun acc u => max acc (elemHeightTower eng.elemHeight u))
                    (towerHeight eng.elemHeight st.tower) := by
                have hfold_sub : ∀ (l₁ l₂ : List (st.shape.Elem α₀)), (∀ x ∈ l₁, x ∈ l₂) →
                    ∀ init init2, init ≤ l₂.foldl (fun acc x => max acc (elemHeightTower eng.elemHeight x)) init2 →
                    l₁.foldl (fun acc x => max acc (elemHeightTower eng.elemHeight x)) init ≤
                    l₂.foldl (fun acc x => max acc (elemHeightTower eng.elemHeight x)) init2 := by
                  intro l₁ l₂ hsub
                  induction l₁ with
                  | nil => intro init _ hinit; exact hinit
                  | cons x xs ihL =>
                      intro init init2 hinit
                      simp only [List.foldl_cons]
                      exact ihL (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) _ init2
                        (max_le hinit ((foldl_max_le _ l₂ init2).2 x (hsub x (List.mem_cons_self ..))))
                exact hfold_sub st.nonzeros (badG ++ dens ++ st.nonzeros)
                  (fun x hx => List.mem_append_right _ hx) _ _ (foldl_max_le _ _ _).1
              have hfold_mono : ∀ {α : Type} (f : α → ℕ) (l : List α) {a b : ℕ}, a ≤ b →
                  l.foldl (fun acc x => max acc (f x)) a ≤ l.foldl (fun acc x => max acc (f x)) b := by
                intro α f l; induction l with
                | nil => intro _ _ h; exact h
                | cons x xs ihM => intro _ _ h; exact ihM (max_le_max_right _ h)
              exact le_trans (hfold_mono _ st.galElems (max_le_max_right _ h2)) hb
            exact hcov_def K bound hK hb_st a hsp2 (fun u hu => hnz2 u (List.mem_append_right _ hu))
          have hresZ := restrictStratumZero_spec engM hF₀_frob st1 hst1_wf hst1_cov val hval_v
          -- Helper for `v0` evaluation in `TowerSpec` and `TowerGenSpec`:
          have hv0_spec : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
              {a : Fin n → K} {R : Subring F} {φ : R →+* K}
              (hsp : TowerSpec engM hK hwf.towerWF a R φ),
              ∃ hv0_R : M.toF v0 ∈ R,
                φ ⟨M.toF v0, hv0_R⟩ = frobPowK eng.charP M_exp (frobPowK eng.charP e₂ (a ⟨offset, by omega⟩)) := by
            intro K _ _ bound hK a R φ hsp
            obtain ⟨_, hw_R, hw_eq⟩ := hsp.var_spec ⟨offset, by omega⟩
            by_cases hp0 : eng.charP = 0
            · have hv_eq : v0 = w0 := by simp [v0, p, hp0]
              rw [hv_eq]; simp only [hp0, frobPowK_zero_char] at hw_eq ⊢; exact ⟨hw_R, hw_eq⟩
            · have hp_f : (eng.charP == 0) = false := beq_false_of_ne hp0
              have hv_eq : v0 = K_c.pow w0 (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂)) := by
                simp [v0, p, M_exp, hp_f]
              rw [hv_eq]
              have hpow_toF := M.toF_pow hw0_v (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂))
              have hpow_R : M.toF (K_c.pow w0 (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂))) ∈ R := by
                rw [hpow_toF]; exact R.pow_mem hw_R _
              refine ⟨hpow_R, ?_⟩
              have hsub : (⟨M.toF (K_c.pow w0 (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂))), hpow_R⟩ : R) =
                  ⟨M.toF w0, hw_R⟩ ^ (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂)) := Subtype.ext hpow_toF
              rw [hsub, map_pow, hw_eq]
              have hed_le : ed0 ≤ st.tower.maxFrobPow := st.tower.frobPows_getD_le_maxFrobPow offset
              simp only [M_exp, p, hp_f, Bool.false_eq_true, ↓reduceIte, frobPowK, hp0, ed0]
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2; omega
          have hv0_gen : ∀ {Ω : Type} [Field Ω] {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R : Subring F} {φ : R →+* Ω}
              (hsp : TowerGenSpec eng.charP ι₀ hwf.towerWF a R φ),
              ∃ hv0_R : M.toF v0 ∈ R,
                φ ⟨M.toF v0, hv0_R⟩ = frobPowK eng.charP e₂ (frobPowK eng.charP M_exp (a ⟨offset, by omega⟩)) := by
            intro Ω _ ι₀ a R φ hsp
            obtain ⟨hw_R, hw_eq⟩ := hsp.var_mem ⟨offset, by omega⟩
            by_cases hp0 : eng.charP = 0
            · have hv_eq : v0 = w0 := by simp [v0, p, hp0]
              rw [hv_eq]; simp only [hp0, frobPowK_zero_char] at hw_eq ⊢; exact ⟨hw_R, hw_eq⟩
            · have hp_f : (eng.charP == 0) = false := beq_false_of_ne hp0
              have hv_eq : v0 = K_c.pow w0 (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂)) := by
                simp [v0, p, M_exp, hp_f]
              rw [hv_eq]
              have hpow_toF := M.toF_pow hw0_v (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂))
              have hpow_R : M.toF (K_c.pow w0 (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂))) ∈ R := by
                rw [hpow_toF]; exact R.pow_mem hw_R _
              refine ⟨hpow_R, ?_⟩
              have hsub : (⟨M.toF (K_c.pow w0 (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂))), hpow_R⟩ : R) =
                  ⟨M.toF w0, hw_R⟩ ^ (eng.charP ^ (st.tower.maxFrobPow - ed0 + e₂)) := Subtype.ext hpow_toF
              rw [hsub, map_pow, hw_eq]
              have hed_le : ed0 ≤ st.tower.maxFrobPow := st.tower.frobPows_getD_le_maxFrobPow offset
              simp only [M_exp, p, hp_f, Bool.false_eq_true, ↓reduceIte, frobPowK, hp0, ed0]
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2; omega
          -- Helper for the bad-locus recursive branches `b ∈ badG`:
          have hbad_ih : ∀ b ∈ badG,
              let rb := restrictStratumZero eng st b
              let sub := concatWithH (rb.2.map (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df))
              (∀ st' ∈ sub.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
                towerStratumHeight eng.elemHeight st' ≤ max rb.1 sub.1) ∧
              (∀ st' ∈ sub.2,
                ∀ {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
                  (hB' : TowerWF M₀ st'.tower F' M')
                  {Ω : Type} [Field Ω]
                  (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
                  {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
                  TowerGenSpec eng.charP ι₀ hB' a R' φ' →
                  (∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
                  ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* Ω),
                    TowerGenSpec eng.charP ι₀ (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                      (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
              (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                max (max bound0 (polyHeightTower eng.elemHeight g)) (max rb.1 sub.1) ≤ bound →
                ∀ (a : Fin n → K),
                  (∀ st' ∈ sub.2, st'.PointOn engM hK a →
                    st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
                    ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
                      TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                        (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
                  (st.PointOn engM hK a →
                    TowerDefinedAt engM hK st.tower a →
                    ElemDefinedAt engM hK st.tower a b →
                    (∀ {R : Subring F} {φ : R →+* K}, TowerSpec engM hK hwf.towerWF a R φ →
                      ∃ hb_R : M.toF b ∈ R, φ ⟨M.toF b, hb_R⟩ = 0) →
                    (∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
                      TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                        (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) →
                    (∀ c ∈ g, ElemDefinedAt engM hK B₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) c) →
                    ∃ st' ∈ sub.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
            intro b hb_mem
            have hrb := restrictStratumZero_spec engM hF₀_frob st hwf hcov_def b (hbadG_wf b hb_mem).1
            have hsub_ih : ∀ st_b ∈ (restrictStratumZero eng st b).2,
                let sub_b := restrictStratumByAlgEqFuel eng B₂' g e₂ offset df st_b
                (∀ st' ∈ sub_b.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
                  towerStratumHeight eng.elemHeight st' ≤ sub_b.1) ∧
                (∀ st' ∈ sub_b.2,
                  ∀ {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
                    (hB' : TowerWF M₀ st'.tower F' M')
                    {Ω : Type} [Field Ω]
                    (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
                    {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
                    TowerGenSpec eng.charP ι₀ hB' a R' φ' →
                    (∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
                    ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* Ω),
                      TowerGenSpec eng.charP ι₀ (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                        (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
                (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
                  max (max (max bound0 (restrictStratumZero eng st b).1) (polyHeightTower eng.elemHeight g)) sub_b.1 ≤ bound →
                  ∀ (a : Fin n → K),
                    (∀ st' ∈ sub_b.2, st'.PointOn engM hK a →
                      st_b.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st_b.Holds engM hK a) ∧
                      ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
                        TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                          (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
                    (st_b.PointOn engM hK a →
                      TowerDefinedAt engM hK st_b.tower a →
                      (∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
                        TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                          (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) →
                      (∀ c ∈ g, ElemDefinedAt engM hK B₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) c) →
                      ∃ st' ∈ sub_b.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
              intro st_b hst_b
              obtain ⟨hwf_b, hcov_b, _, hdim_b⟩ := hrb.1 st_b hst_b
              have hdim_lt : st_b.shape.dim < df := by have := hdim_b (hbadG_wf b hb_mem).2; omega
              exact ih st_b hwf_b hcov_b hdim_lt (max bound0 (restrictStratumZero eng st b).1)
                (fun K _ _ bound hK hb' a hpt_b =>
                  htailPt K hK (le_trans (le_max_left _ _) hb') a
                    ((hrb.2 K hK (le_trans (le_max_right _ _) hb') a).1 st_b hst_b hpt_b).1)
                (by
                  intro F_b _ M_b hB_b Ω _ hchar ι₀ a R_b φ_b hsp_b hnz_b
                  obtain ⟨R_s, φ_s, hsp_s, hnz_s, _⟩ :=
                    restrictStratumZero_genSound engM hF₀_frob st hwf b (hbadG_wf b hb_mem).1
                      st_b hst_b hB_b hchar hsp_b hnz_b
                  exact htailGen hwf.towerWF hchar hsp_s hnz_s)
            refine ⟨?_, ?_, ?_⟩
            · intro st' hst'
              rw [concatWithH_mem] at hst'
              obtain ⟨p1, hp1, hst'_in⟩ := hst'
              obtain ⟨st_b, hst_b, rfl⟩ := List.mem_map.mp hp1
              obtain ⟨h1, h2, h3⟩ := (hsub_ih st_b hst_b).1 st' hst'_in
              exact ⟨h1, h2, le_trans h3 (le_trans (concatWithH_height_le _ _ hp1) (le_max_right _ _))⟩
            · intro st' hst' F' _ M' hB' Ω _ hchar ι₀ a R' φ' hsp' hnz'
              rw [concatWithH_mem] at hst'
              obtain ⟨p1, hp1, hst'_in⟩ := hst'
              obtain ⟨st_b, hst_b, rfl⟩ := List.mem_map.mp hp1
              exact (hsub_ih st_b hst_b).2.1 st' hst'_in hB' hchar hsp' hnz'
            · intro K _ _ bound hK hb a
              constructor
              · intro st' hst' hpt'
                rw [concatWithH_mem] at hst'
                obtain ⟨p1, hp1, hst'_in⟩ := hst'
                obtain ⟨st_b, hst_b, rfl⟩ := List.mem_map.mp hp1
                have hrb_le : (restrictStratumZero eng st b).1 ≤ bound :=
                  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
                have hsub_le : (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df st_b).1 ≤ bound :=
                  le_trans (concatWithH_height_le _ _ hp1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb))
                have hb' : max (max (max bound0 (restrictStratumZero eng st b).1) (polyHeightTower eng.elemHeight g))
                    (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df st_b).1 ≤ bound :=
                  max_le (max_le (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)) hrb_le)
                    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb))) hsub_le
                obtain ⟨hpt_b, hiff_b, hsp2⟩ := ((hsub_ih st_b hst_b).2.2 K hK hb' a).1 st' hst'_in hpt'
                obtain ⟨hpt_st, hiff_st, _⟩ := (hrb.2 K hK hrb_le a).1 st_b hst_b hpt_b
                exact ⟨hpt_st, hiff_b.trans hiff_st, hsp2⟩
              · intro hst_pt hdef_st hb_def hb_zero hsp2 hg_def
                have hrb_le : (restrictStratumZero eng st b).1 ≤ bound :=
                  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
                obtain ⟨st_b, hst_b, hpt_b, hdef_b⟩ :=
                  (hrb.2 K hK hrb_le a).2 hst_pt hdef_st hb_def hb_zero
                have hp1 : restrictStratumByAlgEqFuel eng B₂' g e₂ offset df st_b ∈
                    (restrictStratumZero eng st b).2.map (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df) :=
                  List.mem_map.mpr ⟨st_b, hst_b, rfl⟩
                have hsub_le : (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df st_b).1 ≤ bound :=
                  le_trans (concatWithH_height_le _ _ hp1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb))
                have hb' : max (max (max bound0 (restrictStratumZero eng st b).1) (polyHeightTower eng.elemHeight g))
                    (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df st_b).1 ≤ bound :=
                  max_le (max_le (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)) hrb_le)
                    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb))) hsub_le
                obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                  ((hsub_ih st_b hst_b).2.2 K hK hb' a).2 hpt_b hdef_b hsp2 hg_def
                exact ⟨st', concatWithH_mem.mpr ⟨_, hp1, hst'_in⟩, hpt', hdef'⟩
          -- Combine `res` (main `restrictStratumZero eng st1 val`) and `badRes` (`b ∈ badG`)!
          refine ⟨?_, ?_, ?_⟩
          · intro st' hst'
            rcases List.mem_append.mp hst' with h1 | h2
            · obtain ⟨h1', h2', h3', _⟩ := hresZ.1 st' h1
              exact ⟨h1', h2', le_trans h3' (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))⟩
            · rw [concatWithH_mem] at h2
              obtain ⟨p1, hp1, hst'_in⟩ := h2
              obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp1
              obtain ⟨h1', h2', h3'⟩ := (hbad_ih b hb_mem).1 st' hst'_in
              exact ⟨h1', h2', le_trans h3' (le_trans (concatWithH_height_le _ _ hp1) (le_max_right _ _))⟩
          · intro st' hst' F' _ M' hB' Ω _ hchar ι₀ a R' φ' hsp' hnz'
            rcases List.mem_append.mp hst' with h1 | h2
            · obtain ⟨R_s, φ_s, hsp_s, hnz_s, hval0⟩ :=
                restrictStratumZero_genSound engM hF₀_frob st1 hst1_wf val hval_v st' h1 hB' hchar hsp' hnz'
              have hdens_nz : ∀ d ∈ dens, ∃ hd : M.toF d ∈ R_s, φ_s ⟨M.toF d, hd⟩ ≠ 0 :=
                fun d hd => hnz_s d (List.mem_append_left _ (List.mem_append_right _ hd))
              have hval_dens_nz : ∀ d ∈ elemDenoms eng.K₀ st.tower val, ∃ hd : M.toF d ∈ R_s, φ_s ⟨M.toF d, hd⟩ ≠ 0 := by
                intro d hd
                have hdv := elemDenoms_valid hwf.towerWF val hval_v d hd
                have hnz_b : (!K_c.isZero d) = true := by
                  have hz : (st.tower.field eng.K₀).isZero d = false :=
                    Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                  change (!((st.tower.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                exact hnz_s d (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨val, List.mem_cons_self .., hd⟩, hnz_b⟩)))
              obtain ⟨hval_R, hval_z⟩ := hval0 hval_dens_nz
              obtain ⟨R₂', φ₂', hsp₂'⟩ := htailGen hwf.towerWF hchar hsp_s
                (fun u hu => hnz_s u (List.mem_append_right _ hu))
              obtain ⟨R₂'_sh, φ₂'_sh, hsp₂'_sh, hR_iff, hφ_sh_eq⟩ :=
                hsp₂'.comp_frobPowK hchar hF₀_frob M_exp
              obtain ⟨hlen_vg, hval_vg, hvars_g⟩ := tailVarsForSrc_genSpec offset hoff B₂' hsp_s
              obtain ⟨hg_R_sh, hgD_R, hg_eq⟩ := evalPolyInTower_genSound hsp_s hsp₂'_sh
                vars hlen_vg hval_vg hvars_g g gD dens hg_v hg_ev hdens_nz
              have hg_R : ∀ j, (M₂'.polyToF g).coeff j ∈ R₂' := fun j => (hR_iff _).mp (hg_R_sh j)
              obtain ⟨hv0_R, hv0_eq⟩ := hv0_gen hsp_s
              obtain ⟨_, hpe_R, hpe_eq⟩ := polyEval_spec_subring φ_s hgD_wf.1 hgD_R hv0_v hv0_R
              have hval_eval : (polyMapSubring φ₂'_sh (M₂'.polyToF g) hg_R_sh).eval
                  (frobPowK eng.charP e₂ (frobPowK eng.charP M_exp (a ⟨offset, by omega⟩))) = 0 := by
                rw [hg_eq, ← hv0_eq, ← hpe_eq]; exact hval_z
              have hmap_sh : polyMapSubring φ₂'_sh (M₂'.polyToF g) hg_R_sh =
                  (polyMapSubring φ₂' (M₂'.polyToF g) hg_R).map (frobPowKHom Ω hchar M_exp) := by
                ext j; rw [polyMapSubring_coeff, Polynomial.coeff_map, polyMapSubring_coeff]
                obtain ⟨_, heq⟩ := hφ_sh_eq (hg_R j)
                exact heq
              have hcomm : frobPowK eng.charP e₂ (frobPowK eng.charP M_exp (a ⟨offset, by omega⟩)) =
                  frobPowKHom Ω hchar M_exp (frobPowK eng.charP e₂ (a ⟨offset, by omega⟩)) := by
                change frobPowK eng.charP e₂ (frobPowK eng.charP M_exp _) =
                  frobPowK eng.charP M_exp (frobPowK eng.charP e₂ _)
                by_cases hp0 : eng.charP = 0
                · simp [frobPowK, hp0]
                · simp only [frobPowK, hp0, ↓reduceIte]; rw [← pow_mul, ← pow_mul, mul_comm]
              rw [hmap_sh, hcomm, Polynomial.eval_map_apply] at hval_eval
              have hroot : (polyMapSubring φ₂' (M₂'.polyToF g) hg_R).eval
                  (frobPowK eng.charP e₂ (a ⟨offset, by omega⟩)) = 0 :=
                (map_eq_zero_iff (frobPowKHom Ω hchar M_exp) (frobPowKHom Ω hchar M_exp).injective).mp hval_eval
              have htail_eq : (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ =
                  (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) := by
                funext i; exact congrArg a (Fin.ext (by dsimp; omega))
              have hsp₂'_cast : TowerGenSpec eng.charP ι₀ hB₂'
                  ((fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ) R₂' φ₂' :=
                htail_eq.symm ▸ hsp₂'
              exact ⟨_, _, TowerGenSpec.alg (hg_v := hg_v) (hg_mon := hg_mon) (hg_irred := hg_irred)
                (hg_sep := hg_sep) (fpow := e₂) hsp₂'_cast hg_R (by simpa using hroot)⟩
            · rw [concatWithH_mem] at h2
              obtain ⟨p1, hp1, hst'_in⟩ := h2
              obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp1
              exact (hbad_ih b hb_mem).2.1 st' hst'_in hB' hchar hsp' hnz'
          · intro K _ _ bound hK hb a
            have hMain_le : max (max (restrictStratumZero eng st1 val).1 (elemHeightTower eng.elemHeight val))
                (max (listHeightTower eng.elemHeight dens) (listHeightTower eng.elemHeight badG)) ≤ bound :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
            have hresZ_le : (restrictStratumZero eng st1 val).1 ≤ bound :=
              le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hMain_le)
            have hval_h : elemHeightTower eng.elemHeight val ≤ bound :=
              le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hMain_le)
            have hdens_h : listHeightTower eng.elemHeight dens ≤ bound :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hMain_le)
            have hg_h : polyHeightTower eng.elemHeight g ≤ bound :=
              le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
            constructor
            · -- Soundness of `res ++ badRes`
              intro st' hst' hpt'
              rcases List.mem_append.mp hst' with h1 | h2
              · obtain ⟨hst1_pt, hiff1, R_s, φ_s, hsp_s, hval0⟩ := (hresZ.2 K hK hresZ_le a).1 st' h1 hpt'
                obtain ⟨F_s, _, M_s, hB_s, R_s2, φ_s2, hsp_s2, hnz_s2, hcov_s2, hgal_s2, hcov_R2, hsep2⟩ := hst1_pt
                obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB_s; cases hinst; cases hM
                obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp_s hsp_s2; cases hφ_eq
                have hst_pt : st.PointOn engM hK a :=
                  ⟨F, inferInstance, M, hwf.towerWF, R_s, φ_s, hsp_s,
                    fun u hu => hnz_s2 u (List.mem_append_right _ hu), hcov_s2, hgal_s2, hcov_R2, hsep2⟩
                have hiff_st1 : st1.Holds engM hK a ↔ st.Holds engM hK a := by
                  constructor
                  · intro ⟨F2, _, M2, hB2, R2, φ2, hsp2, hnz2, hcov2, hgal2, hcov_R, hsep, hcon⟩
                    exact ⟨F2, _, M2, hB2, R2, φ2, hsp2, fun u hu => hnz2 u (List.mem_append_right _ hu),
                      hcov2, hgal2, hcov_R, hsep, hcon⟩
                  · intro ⟨F2, _, M2, hB2, R2, φ2, hsp2, _, _, _, hcov_R, hsep, hcon⟩
                    obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB2; cases hinst; cases hM
                    obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp_s hsp2; cases hφ_eq
                    exact ⟨F, inferInstance, M, hwf.towerWF, R_s, φ_s, hsp_s, hnz_s2,
                      hcov_s2, hgal_s2, hcov_R, hsep, hcon⟩
                refine ⟨hst_pt, hiff1.trans hiff_st1, ?_⟩
                -- Show `val` is defined at `a` (since `elemDenoms val ⊆ badG ⊆ st1.nonzeros`), so `φ_s(val) = 0`:
                have hval_def : ElemDefinedAt engM hK st.tower a val := by
                  apply elemDefinedAt_of_elemDenoms hsp_s val hval_v hval_h
                  intro d hd
                  have hdv := elemDenoms_valid hwf.towerWF val hval_v d hd
                  have hnz_b : (!K_c.isZero d) = true := by
                    have hz : (st.tower.field eng.K₀).isZero d = false :=
                      Bool.eq_false_iff.mpr ((M.isZero_iff hdv.1).not.mpr hdv.2)
                    change (!((st.tower.field eng.K₀).isZero d)) = true; rw [hz]; rfl
                  exact (hnz_s2 d (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨val, List.mem_cons_self .., hd⟩, hnz_b⟩)))).2
                obtain ⟨hval_R, hval_z⟩ := hval0 hval_def
                obtain ⟨R₂', φ₂', hsp₂'⟩ := htailPt K hK (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)) a hst_pt
                have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, p, h0]
                obtain ⟨hlen_v, hvars_sp⟩ := tailVarsForSrc_spec offset hoff B₂' hsp_s
                have hdens_nz : ∀ d ∈ dens, ∃ hd : M.toF d ∈ R_s, φ_s ⟨M.toF d, hd⟩ ≠ 0 :=
                  fun d hd => (hnz_s2 d (List.mem_append_left _ (List.mem_append_right _ hd))).2
                have hg_def : ∀ c ∈ g, ElemDefinedAt engM hK B₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) c := by
                  have haux : ∀ (l : List (s₂'.Elem α₀)) (ys ds : List (st.shape.Elem α₀)),
                      evalPolyInTower eng.K₀ st.tower vars l = some (ys, ds) →
                      (∀ x ∈ l, M₂'.valid x) → (∀ x ∈ l, elemHeightTower eng.elemHeight x ≤ bound) →
                      (∀ d ∈ ds, ∃ hd : M.toF d ∈ R_s, φ_s ⟨M.toF d, hd⟩ ≠ 0) →
                      ∀ x ∈ l, ElemDefinedAt engM hK B₂' (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) x := by
                    intro l; induction l with
                    | nil => intro _ _ _ _ _ _ _ h; simp at h
                    | cons c cs ihL =>
                        intro ys ds hm hlv hlh hlds x hx
                        simp only [evalPolyInTower] at hm
                        cases he1 : evalInTower eng.K₀ st.tower vars c with
                        | none => rw [he1] at hm; cases hm
                        | some q1 =>
                            cases he2 : evalPolyInTower eng.K₀ st.tower vars cs with
                            | none => rw [he1, he2] at hm; cases hm
                            | some q2 =>
                                rw [he1, he2] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
                                obtain ⟨rfl, rfl⟩ := hm
                                rcases List.mem_cons.mp hx with rfl | hx'
                                · exact evalInTower_dens_imp_defined hsp_s M_exp hM0 hsp₂' hlen_v hvars_sp
                                    x q1.1 q1.2 (hlv x (List.mem_cons_self ..)) (hlh x (List.mem_cons_self ..)) he1
                                    (fun d hd => hlds d (List.mem_append_left _ hd))
                                · exact ihL q2.1 q2.2 he2
                                    (fun y hy => hlv y (List.mem_cons_of_mem _ hy))
                                    (fun y hy => hlh y (List.mem_cons_of_mem _ hy))
                                    (fun d hd => hlds d (List.mem_append_right _ hd)) x hx'
                  exact haux g gD dens hg_ev hg_v (fun c hc => le_trans ((foldl_max_le _ g 1).2 c hc) hg_h) hdens_nz
                have hgs := evalPolyInTower_sound hsp_s M_exp hM0 hsp₂' hlen_v hvars_sp g hg_v gD dens hg_ev
                obtain ⟨hgD_R, hg_R, hg_map⟩ := hgs.2.2.2 hdens_nz hg_def
                obtain ⟨hv0_R, hv0_eq⟩ := hv0_spec hsp_s
                obtain ⟨_, hpe_R, hpe_eq⟩ := polyEval_spec_subring φ_s hgD_wf.1 hgD_R hv0_v hv0_R
                have hval_eval : (polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ₂')
                    (M₂'.polyToF g) hg_R).eval
                    (frobPowK eng.charP M_exp (frobPowK eng.charP e₂ (a ⟨offset, by omega⟩))) = 0 := by
                  rw [← hg_map, ← hv0_eq, ← hpe_eq]; exact hval_z
                have hmap_frob : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ₂')
                    (M₂'.polyToF g) hg_R =
                    (polyMapSubring φ₂' (M₂'.polyToF g) hg_R).map (frobPowHom (engM.charP_K hK) M_exp) := by
                  unfold polyMapSubring; rw [Polynomial.map_map]
                rw [hmap_frob, ← frobPowHom_apply (engM.charP_K hK) M_exp, Polynomial.eval_map_apply,
                  frobPowHom_apply] at hval_eval
                have hroot : (polyMapSubring φ₂' (M₂'.polyToF g) hg_R).eval
                    (frobPowK eng.charP e₂ (a ⟨offset, by omega⟩)) = 0 :=
                  (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp _).mp hval_eval
                have htail_eq : (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ =
                    (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) := by
                  funext i; exact congrArg a (Fin.ext (by dsimp; omega))
                have hsp₂'_cast : TowerSpec engM hK hB₂'
                    ((fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ) R₂' φ₂' :=
                  htail_eq.symm ▸ hsp₂'
                exact ⟨_, _, TowerSpec.alg (hg_v := hg_v) (hg_mon := hg_mon) (hg_irred := hg_irred)
                  (hg_sep := hg_sep) (fpow := e₂) hsp₂'_cast hg_R (by simpa using hroot)⟩
              · rw [concatWithH_mem] at h2
                obtain ⟨p1, hp1, hst'_in⟩ := h2
                obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hp1
                have hb' : max (max bound0 (polyHeightTower eng.elemHeight g)) _ ≤ bound :=
                  max_le (le_trans (le_max_left _ _) hb)
                    (le_trans (concatWithH_height_le _ _ hp1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                exact ((hbad_ih b hb_mem).2.2 K hK hb' a).1 st' hst'_in hpt'
            · -- Covering of `res ++ badRes`
              intro hst_pt hdef_st hsp2_ex hg_def
              have hst_pt0 := hst_pt
              obtain ⟨F_s, _, M_s, hB_s, R_s, φ_s, hsp_s, hnz_s, hcov_s, hgal_s, hcov_R, hsep_s⟩ := hst_pt0
              obtain ⟨rfl, hinst, hM⟩ := TowerWF.det hwf.towerWF hB_s; cases hinst; cases hM
              have hall_v : ∀ x ∈ val :: dens, M.valid x := fun x hx =>
                (List.mem_cons.mp hx).elim (fun h => h ▸ hval_v) (fun h => (hgD_wf.2 x h).1)
              have hall_h : ∀ x ∈ val :: dens, elemHeightTower eng.elemHeight x ≤ bound := fun x hx =>
                (List.mem_cons.mp hx).elim (fun h => h ▸ hval_h)
                  (fun h => le_trans ((foldl_max_le _ dens 1).2 x h) hdens_h)
              rcases list_defined_or_exists_bad_denom hsp_s (val :: dens) hall_v hall_h with
                ⟨hall_def, hbad_def⟩ | ⟨b, hb_mem, _, _, hb_def, hb_R, hb_0⟩
              · -- All of `val :: dens` and `badG` are defined & nonzero → covered by `res`!
                obtain ⟨R₂, φ₂, hsp₂⟩ := hsp2_ex
                obtain ⟨R₂', φ₂', hsp₂', hg_R2, hroot2⟩ :=
                  towerSpec_alg_inv (hB' := hB₂') (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp₂
                have htail_eq : (fun i : Fin (k + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ =
                    (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) := by
                  funext i; exact congrArg a (Fin.ext (by dsimp; omega))
                have hsp₂'_t : TowerSpec engM hK hB₂'
                    (fun i : Fin k => a ⟨offset + 1 + i.val, by omega⟩) R₂' φ₂' :=
                  htail_eq ▸ hsp₂'
                have hM0 : eng.charP = 0 → M_exp = 0 := fun h0 => by simp [M_exp, p, h0]
                obtain ⟨hlen_v, hvars_sp⟩ := tailVarsForSrc_spec offset hoff B₂' hsp_s
                obtain ⟨gD', dens', hsome, hdens_nz⟩ := evalPolyInTower_defined_some hsp_s M_exp hM0 hsp₂'_t
                  hlen_v hvars_sp g hg_v hg_def
                rw [hg_ev] at hsome; rcases Option.some.inj hsome with ⟨rfl, rfl⟩
                have hst1_pt : st1.PointOn engM hK a :=
                  ⟨F, inferInstance, M, hwf.towerWF, R_s, φ_s, hsp_s, fun u hu => by
                    rcases List.mem_append.mp hu with h12 | h3
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · exact hbad_def u (List.mem_filter.mp h1).1
                      · exact ⟨hall_def u (List.mem_cons_of_mem _ h2), hdens_nz u h2⟩
                    · exact hnz_s u h3, hcov_s, hgal_s, hcov_R, hsep_s⟩
                have hval_zero_all : ∀ {R' : Subring F} {φ' : R' →+* K},
                    TowerSpec engM hK hwf.towerWF a R' φ' →
                    ∃ hv : M.toF val ∈ R', φ' ⟨M.toF val, hv⟩ = 0 := by
                  intro R' φ' hsp'
                  obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp_s hsp'; cases hφ_eq
                  have hgs := evalPolyInTower_sound hsp_s M_exp hM0 hsp₂'_t hlen_v hvars_sp g hg_v gD dens hg_ev
                  obtain ⟨hgD_R, hg_R', hg_map⟩ := hgs.2.2.2 hdens_nz hg_def
                  obtain ⟨hv0_R, hv0_eq⟩ := hv0_spec hsp_s
                  obtain ⟨_, hpe_R, hpe_eq⟩ := polyEval_spec_subring φ_s hgD_wf.1 hgD_R hv0_v hv0_R
                  refine ⟨hpe_R, ?_⟩
                  rw [hpe_eq, hg_map, hv0_eq]
                  have hmap_frob : polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ₂')
                      (M₂'.polyToF g) hg_R' =
                      (polyMapSubring φ₂' (M₂'.polyToF g) hg_R2).map (frobPowHom (engM.charP_K hK) M_exp) := by
                    rw [polyMapSubring_proof_irrel _ _ hg_R' hg_R2]
                    unfold polyMapSubring; rw [Polynomial.map_map]
                  rw [hmap_frob, ← frobPowHom_apply (engM.charP_K hK) M_exp, Polynomial.eval_map_apply,
                    frobPowHom_apply]
                  have hr2 : (polyMapSubring φ₂' (M₂'.polyToF g) hg_R2).eval
                      (frobPowK eng.charP e₂ (a ⟨offset, by omega⟩)) = 0 := by simpa using hroot2
                  rw [hr2]; exact (frobPowK_eq_zero_iff (engM.charP_K hK) M_exp 0).mpr rfl
                obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                  (hresZ.2 K hK hresZ_le a).2 hst1_pt hdef_st (hall_def val (List.mem_cons_self ..)) hval_zero_all
                exact ⟨st', List.mem_append_left _ hst'_in, hpt', hdef'⟩
              · -- Some `b ∈ badG` vanishes at `a` → covered by `badRes`!
                let fBadG : st.shape.Elem α₀ → ℕ × List (TowerStratum α₀ n) := fun b' =>
                  let (hB, bSts) := restrictStratumZero eng st b'
                  let (hSub, subSts) := concatWithH <|
                    bSts.map (restrictStratumByAlgEqFuel eng B₂' g e₂ offset df)
                  (max hB hSub, subSts)
                have hp1 : fBadG b ∈ badG.map fBadG := List.mem_map.mpr ⟨b, hb_mem, rfl⟩
                have hb' : max (max bound0 (polyHeightTower eng.elemHeight g)) (fBadG b).1 ≤ bound :=
                  max_le (le_trans (le_max_left _ _) hb)
                    (le_trans (concatWithH_height_le _ _ hp1) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)))
                have hb_zero_all : ∀ {R' : Subring F} {φ' : R' →+* K},
                    TowerSpec engM hK hwf.towerWF a R' φ' →
                    ∃ hb_R' : M.toF b ∈ R', φ' ⟨M.toF b, hb_R'⟩ = 0 := by
                  intro R' φ' hsp'
                  obtain ⟨rfl, hφ_eq⟩ := TowerSpec.det hsp_s hsp'; cases hφ_eq
                  exact ⟨hb_R, hb_0⟩
                obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
                  ((hbad_ih b hb_mem).2.2 K hK hb' a).2 hst_pt hdef_st hb_def hb_zero_all hsp2_ex hg_def
                exact ⟨st', List.mem_append_right _ (concatWithH_mem.mpr ⟨_, hp1, hst'_in⟩), hpt', hdef'⟩

/-- `restrictStrataByTowerEqs` refines a list of strata `sts` so that every output stratum
satisfies all `.alg` equations of `B₂` (both pointwise and generically!), while covering every
point that lies on both some `st ∈ sts` and `B₂`. -/
lemma restrictStrataByTowerEqs_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    (hF₀_frob : eng.charP ≠ 0 → ∀ x : F₀, x ^ eng.charP = x)
    {n : ℕ} :
    ∀ {k : ℕ} {s₂ : TowerShape k} (B₂ : BaseTower α₀ s₂)
      {F₂ : Type} [Field F₂] {M₂ : CompFieldModel (B₂.field eng.K₀) F₂}
      (hB₂ : TowerWF M₀ B₂ F₂ M₂)
      (offset : ℕ) (hoff : offset + k = n)
      (sts : List (TowerStratum α₀ n))
      (hsts_wf : ∀ st ∈ sts, TowerStratumWF M₀ st ∧ CoverDefinedOfNZ engM st)
      (hsts_h : ℕ) (hsts_hle : ∀ st ∈ sts, towerStratumHeight eng.elemHeight st ≤ hsts_h),
      let res := restrictStrataByTowerEqs eng B₂ offset sts
      (∀ st' ∈ res.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
        towerStratumHeight eng.elemHeight st' ≤ max hsts_h res.1) ∧
      (∀ st' ∈ res.2,
        ∀ {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
          (hB' : TowerWF M₀ st'.tower F' M')
          {Ω : Type} [Field Ω]
          (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
          {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
          TowerGenSpec eng.charP ι₀ hB' a R' φ' →
          (∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
          ∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* Ω),
            TowerGenSpec eng.charP ι₀ hB₂ (fun i : Fin k => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
      (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
        max hsts_h res.1 ≤ bound →
        ∀ (a : Fin n → K),
          (∀ st' ∈ res.2, st'.PointOn engM hK a →
            (∃ st ∈ sts, st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a)) ∧
            ∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* K),
              TowerSpec engM hK hB₂ (fun i : Fin k => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
          ((∃ st ∈ sts, st.PointOn engM hK a ∧ TowerDefinedAt engM hK st.tower a) →
            (∃ (R₂ : Subring F₂) (φ₂ : R₂ →+* K),
              TowerSpec engM hK hB₂ (fun i : Fin k => a ⟨offset + i.val, by omega⟩) R₂ φ₂) →
            TowerDefinedAt engM hK B₂ (fun i : Fin k => a ⟨offset + i.val, by omega⟩) →
            ∃ st' ∈ res.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
  intro k s₂ B₂ F₂ _ M₂ hB₂
  induction hB₂ with
  | base =>
      intro offset hoff sts hsts_wf hsts_h hsts_hle
      dsimp only [restrictStrataByTowerEqs]
      refine ⟨fun st hst => ⟨(hsts_wf st hst).1, (hsts_wf st hst).2, le_trans (hsts_hle st hst) (le_max_left _ _)⟩,
        fun _ _ _ _ _ _ _ _ _ ι₀ a _ _ _ _ => ⟨_, _, TowerGenSpec.base _⟩,
        fun K _ _ bound hK _ a => ⟨fun st hst hpt => ⟨⟨st, hst, hpt, Iff.rfl⟩, _, _, TowerSpec.base _⟩,
          fun ⟨st, hst, hpt, hdef⟩ _ _ => ⟨st, hst, hpt, hdef⟩⟩⟩
  | @free k' s₂' B₂' F₂' _ M₂' hB₂' ih =>
      intro offset hoff sts hsts_wf hsts_h hsts_hle
      dsimp only [restrictStrataByTowerEqs]
      have hih := ih (offset + 1) (by omega) sts hsts_wf hsts_h hsts_hle
      have htail_eq : ∀ {α : Type} (a : Fin n → α),
          (fun i : Fin (k' + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ =
          (fun i : Fin k' => a ⟨offset + 1 + i.val, by omega⟩) := by
        intro α a; funext i; exact congrArg a (Fin.ext (by dsimp; omega))
      refine ⟨hih.1, ?_, ?_⟩
      · intro st' hst' F' _ M' hB' Ω _ hchar ι₀ a R' φ' hsp' hnz'
        obtain ⟨R₂', φ₂', hsp₂'⟩ := hih.2.1 st' hst' hB' hchar hsp' hnz'
        exact ⟨_, _, TowerGenSpec.free ((htail_eq a).symm ▸ hsp₂')⟩
      · intro K _ _ bound hK hb a
        constructor
        · intro st' hst' hpt'
          obtain ⟨h1, R₂', φ₂', hsp₂'⟩ := (hih.2.2 K hK hb a).1 st' hst' hpt'
          exact ⟨h1, _, _, TowerSpec.free ((htail_eq a).symm ▸ hsp₂')⟩
        · intro hst_ex ⟨R₂, φ₂, hsp₂⟩ hdef₂
          obtain ⟨R₂', φ₂', hsp₂'⟩ := towerSpec_free_inv hsp₂
          exact (hih.2.2 K hK hb a).2 hst_ex ⟨_, _, htail_eq a ▸ hsp₂'⟩ (htail_eq a ▸ hdef₂)
  | @alg k' s₂' B₂' F₂' _ M₂' hB₂' g hg_v hg_mon hg_irred hg_sep e₂ ih =>
      haveI : Fact (Irreducible (M₂'.polyToF g)) := ⟨hg_irred⟩
      intro offset hoff sts hsts_wf hsts_h hsts_hle
      dsimp only [restrictStrataByTowerEqs]
      have hih := ih (offset + 1) (by omega) sts hsts_wf hsts_h hsts_hle
      let res1 := restrictStrataByTowerEqs eng B₂' (offset + 1) sts
      have hstep : ∀ st ∈ res1.2,
          let r := restrictStratumByAlgEqFuel eng B₂' g e₂ offset (st.shape.dim + 1) st
          (∀ st' ∈ r.2, TowerStratumWF M₀ st' ∧ CoverDefinedOfNZ engM st' ∧
            towerStratumHeight eng.elemHeight st' ≤ r.1) ∧
          (∀ st' ∈ r.2,
            ∀ {F' : Type} [Field F'] {M' : CompFieldModel (st'.tower.field eng.K₀) F'}
              (hB' : TowerWF M₀ st'.tower F' M')
              {Ω : Type} [Field Ω]
              (_hchar : eng.charP = 0 ∨ (eng.charP.Prime ∧ CharP Ω eng.charP))
              {ι₀ : F₀ →+* Ω} {a : Fin n → Ω} {R' : Subring F'} {φ' : R' →+* Ω},
              TowerGenSpec eng.charP ι₀ hB' a R' φ' →
              (∀ u ∈ st'.nonzeros, ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ ≠ 0) →
              ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* Ω),
                TowerGenSpec eng.charP ι₀ (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                  (fun i : Fin (k' + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
          (∀ (K : Type) [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound),
            max (max (max hsts_h res1.1) (polyHeightTower eng.elemHeight g)) r.1 ≤ bound →
            ∀ (a : Fin n → K),
              (∀ st' ∈ r.2, st'.PointOn engM hK a →
                st.PointOn engM hK a ∧ (st'.Holds engM hK a ↔ st.Holds engM hK a) ∧
                ∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
                  TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                    (fun i : Fin (k' + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) ∧
              (st.PointOn engM hK a →
                TowerDefinedAt engM hK st.tower a →
                (∃ (R₂ : Subring (AdjoinRoot (M₂'.polyToF g))) (φ₂ : R₂ →+* K),
                  TowerSpec engM hK (TowerWF.alg hB₂' hg_v hg_mon hg_irred hg_sep e₂)
                    (fun i : Fin (k' + 1) => a ⟨offset + i.val, by omega⟩) R₂ φ₂) →
                (∀ c ∈ g, ElemDefinedAt engM hK B₂' (fun i : Fin k' => a ⟨offset + 1 + i.val, by omega⟩) c) →
                ∃ st' ∈ r.2, st'.PointOn engM hK a ∧ TowerDefinedAt engM hK st'.tower a)) := by
        intro st hst
        obtain ⟨hwf_st, hcov_st, _⟩ := hih.1 st hst
        exact restrictStratumByAlgEqFuel_spec engM hF₀_frob offset (by omega) B₂' hB₂' g hg_v hg_mon hg_irred hg_sep e₂
          (st.shape.dim + 1) st hwf_st hcov_st (Nat.lt_succ_self _) (max hsts_h res1.1)
          (fun K _ _ bound hK hb' a hpt => ((hih.2.2 K hK hb' a).1 st hst hpt).2)
          (by
            intro F_s _ M_s hB_s Ω _ hchar ι₀ a R_s φ_s hsp_s hnz_s
            exact hih.2.1 st hst hB_s hchar hsp_s hnz_s)
      refine ⟨?_, ?_, ?_⟩
      · intro st' hst'
        simp only [restrictStrataByTowerEqs] at hst'
        rw [concatWithH_mem] at hst'
        obtain ⟨p1, hp1, hst'_in⟩ := hst'
        obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨h1, h2, h3⟩ := (hstep st1 hst1).1 st' hst'_in
        exact ⟨h1, h2, le_trans h3 (le_trans (concatWithH_height_le _ _ hp1)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))⟩
      · intro st' hst' F' _ M' hB' Ω _ hchar ι₀ a R' φ' hsp' hnz'
        simp only [restrictStrataByTowerEqs] at hst'
        rw [concatWithH_mem] at hst'
        obtain ⟨p1, hp1, hst'_in⟩ := hst'
        obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp hp1
        exact (hstep st1 hst1).2.1 st' hst'_in hB' hchar hsp' hnz'
      · intro K _ _ bound hK hb a
        have hres1_le : max hsts_h res1.1 ≤ bound :=
          max_le (le_trans (le_max_left _ _) hb)
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)))
        have hg_le : polyHeightTower eng.elemHeight g ≤ bound :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
        constructor
        · intro st' hst' hpt'
          simp only [restrictStrataByTowerEqs] at hst'
          rw [concatWithH_mem] at hst'
          obtain ⟨p1, hp1, hst'_in⟩ := hst'
          obtain ⟨st1, hst1, rfl⟩ := List.mem_map.mp hp1
          have hb' : max (max (max hsts_h res1.1) (polyHeightTower eng.elemHeight g)) _ ≤ bound :=
            max_le (max_le hres1_le hg_le)
              (le_trans (concatWithH_height_le _ _ hp1)
                (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))))
          obtain ⟨hpt1, hiff1, hsp2⟩ := ((hstep st1 hst1).2.2 K hK hb' a).1 st' hst'_in hpt'
          obtain ⟨⟨st0, hst0, hpt0, hiff0⟩, _⟩ := (hih.2.2 K hK hres1_le a).1 st1 hst1 hpt1
          exact ⟨⟨st0, hst0, hpt0, hiff1.trans hiff0⟩, hsp2⟩
        · intro hst_ex hsp2_ex hdef2
          have htail_eq : (fun i : Fin (k' + 1) => a ⟨offset + i.val, by omega⟩) ∘ Fin.succ =
              (fun i : Fin k' => a ⟨offset + 1 + i.val, by omega⟩) := by
            funext i; exact congrArg a (Fin.ext (by dsimp; omega))
          have hsp2'_ex : ∃ (R₂' : Subring F₂') (φ₂' : R₂' →+* K),
              TowerSpec engM hK hB₂' (fun i : Fin k' => a ⟨offset + 1 + i.val, by omega⟩) R₂' φ₂' := by
            obtain ⟨R₂, φ₂, hsp₂⟩ := hsp2_ex
            obtain ⟨R₂', φ₂', hsp₂', _, _⟩ :=
              towerSpec_alg_inv (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp₂
            exact ⟨_, _, htail_eq ▸ hsp₂'⟩
          obtain ⟨hdef₂', hg_def⟩ := hdef2
          obtain ⟨st1, hst1, hpt1, hdef1⟩ :=
            (hih.2.2 K hK hres1_le a).2 hst_ex hsp2'_ex (htail_eq ▸ hdef₂')
          let fStep : TowerStratum α₀ n → ℕ × List (TowerStratum α₀ n) :=
            fun st => restrictStratumByAlgEqFuel eng B₂' g e₂ offset (st.shape.dim + 1) st
          have hp1 : fStep st1 ∈ res1.2.map fStep := List.mem_map.mpr ⟨st1, hst1, rfl⟩
          have hb' : max (max (max hsts_h res1.1) (polyHeightTower eng.elemHeight g)) (fStep st1).1 ≤ bound :=
            max_le (max_le hres1_le hg_le)
              (le_trans (concatWithH_height_le _ _ hp1)
                (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))))
          obtain ⟨st', hst'_in, hpt', hdef'⟩ :=
            ((hstep st1 hst1).2.2 K hK hb' a).2 hpt1 hdef1 hsp2_ex (htail_eq ▸ hg_def)
          exact ⟨st', by simp only [restrictStrataByTowerEqs]; exact concatWithH_mem.mpr ⟨_, hp1, hst'_in⟩, hpt', hdef'⟩

end FODecide.FinFields
