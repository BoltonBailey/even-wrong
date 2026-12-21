/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NotWrong.Tactics.Procedures.FinFieldsTowerDenomProof

/-!
# Soundness and Completeness of `restrictBaseTowerZero`

This file proves the complete specification of `restrictFreePolyZero`, `restrictAlgPolyZero`,
and `restrictBaseTowerZero` from `FinFieldsTowerStrat.lean`:
1. Every output branch `⟨s', B', nz'⟩` is well-formed (`TowerWF M₀ B' F' M'`) with every
   `u ∈ nz'` valid and nonzero in `K(B')`, and `s'.dim ≤ s.dim` (strictly `s'.dim < s.dim`
   whenever `M.toF e ≠ 0`).
2. **Soundness**: any point `a : Fin n → K` lying on an output branch `⟨s', B', nz'⟩`
   also lies on `B` and satisfies `ElemDefinedAt engM hK B a e → φ(e) = 0`.
3. **Completeness**: any point `a : Fin n → K` lying on `B` with `ElemDefinedAt engM hK B a e`
   and `φ(e) = 0` (and `bound` dominating the returned threshold) lies on some output branch.
-/

@[expose] public section

namespace FODecide.FinFields

/-! ## Section 1: Basic Helpers on `concatWithH`, Heights, `evalInTower`, `polyLC`, and Subrings -/

private lemma foldl_max_spec {β : Type} (f : β → ℕ) :
    ∀ (l : List β) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (f x)) acc ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun a y => max a (f y)) acc
  | [], acc => ⟨le_refl _, fun _ h => by simp at h⟩
  | a :: rest, acc => by
      have hrest := foldl_max_spec f rest (max acc (f a))
      refine ⟨le_trans (le_max_left _ _) hrest.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) hrest.1
      · exact hrest.2 x hx'

private lemma polyEval_valid {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) :
    ∀ {p : Poly α} {x : α}, M.PolyValid p → M.valid x → M.valid (polyEval K_c p x)
  | [], _, _, _ => M.valid_zero
  | c :: cs, x, hp, hx =>
      M.valid_add (hp c List.mem_cons_self)
        (M.valid_mul hx (polyEval_valid M (fun y hy => hp y (List.mem_cons_of_mem c hy)) hx))

lemma concatWithH_mem {β : Type} {ls : List (ℕ × List β)} {x : β} :
    x ∈ (concatWithH ls).2 ↔ ∃ p ∈ ls, x ∈ p.2 := by
  simp only [concatWithH, List.mem_flatMap]

lemma concatWithH_le {β : Type} {ls : List (ℕ × List β)} {p : ℕ × List β} (hp : p ∈ ls) :
    p.1 ≤ (concatWithH ls).1 :=
  (foldl_max_spec Prod.fst ls 1).2 p hp

lemma one_le_concatWithH {β : Type} (ls : List (ℕ × List β)) :
    1 ≤ (concatWithH ls).1 :=
  (foldl_max_spec Prod.fst ls 1).1

lemma listHeightTower_spec {α₀ : Type} {h₀ : α₀ → ℕ} {n : ℕ} {s : TowerShape n}
    {l : List (s.Elem α₀)} {u : s.Elem α₀} (hu : u ∈ l) :
    elemHeightTower h₀ u ≤ listHeightTower h₀ l :=
  (foldl_max_spec (elemHeightTower h₀) l 1).2 u hu

lemma polyHeightTower_spec {α₀ : Type} {h₀ : α₀ → ℕ} {n : ℕ} {s : TowerShape n}
    {p : Poly (s.Elem α₀)} {c : s.Elem α₀} (hc : c ∈ p) :
    elemHeightTower h₀ c ≤ polyHeightTower h₀ p :=
  (foldl_max_spec (elemHeightTower h₀) p 1).2 c hc

lemma polyListHeightTower_spec {α₀ : Type} {h₀ : α₀ → ℕ} {n : ℕ} {s : TowerShape n}
    {ps : List (Poly (s.Elem α₀))} {p : Poly (s.Elem α₀)} (hp : p ∈ ps) :
    polyHeightTower h₀ p ≤ polyListHeightTower h₀ ps :=
  (foldl_max_spec (polyHeightTower h₀) ps 1).2 p hp

lemma BaseTower.const_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field K₀) F}, TowerWF M₀ B F M →
      ∀ c, M₀.valid c → M.valid (B.const K₀ c) := by
  intro n s B F _ M hB
  induction hB with
  | base => intro c hc; exact hc
  | free hB' ih =>
      intro c hc
      dsimp only [BaseTower.const, BaseTower.liftFree]
      exact (rfC_spec _ (ih c hc)).1
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred _ fpow ih =>
      intro c hc
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      have hcv := ih c hc
      have hg_pos : 0 < (M'.polyToF g).natDegree := by
        by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
        exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
      exact ⟨M'.polyValid_C hcv, Or.inr (by dsimp only [BaseTower.const, BaseTower.liftAlg]; rw [M'.polyToF_C hcv, Polynomial.natDegree_C]; exact hg_pos)⟩

lemma BaseTower.var_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field K₀) F}, TowerWF M₀ B F M →
      ∀ i : ℕ, M.valid (B.var K₀ i) := by
  intro n s B F _ M hB
  induction hB with
  | base => intro _; exact M₀.valid_zero
  | free hB' ih =>
      intro i; cases i with
      | zero => dsimp only [BaseTower.var]; exact (rfX_spec _).1
      | succ i => dsimp only [BaseTower.var, BaseTower.liftFree]; exact (rfC_spec _ (ih i)).1
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred _ fpow ih =>
      intro i; cases i with
      | zero =>
          have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
          dsimp only [BaseTower.var]
          have hmod := M'.polyMod_spec M'.polyValid_X hg_v hg_mon.ne_zero
          exact ⟨hmod.1, hmod.2.2⟩
      | succ i =>
          have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
          have hv := ih i
          have hg_pos : 0 < (M'.polyToF g).natDegree := by
            by_contra h0; have hd0 : (M'.polyToF g).natDegree = 0 := by omega
            exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
          dsimp only [BaseTower.var]
          exact ⟨M'.polyValid_C hv, Or.inr (by dsimp only [BaseTower.liftAlg]; rw [M'.polyToF_C hv, Polynomial.natDegree_C]; exact hg_pos)⟩

lemma varsForSrc_valid {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} (p : ℕ)
    {n : ℕ} {s_src s_dst : TowerShape n} (B_src : BaseTower α₀ s_src)
    {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst) :
    ∀ v ∈ B_src.varsForSrc K₀ p B_dst, M_dst.valid v := by
  intro v hv
  dsimp only [BaseTower.varsForSrc] at hv
  split_ifs at hv
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact BaseTower.var_valid hB_dst i
  · obtain ⟨⟨w, ⟨ed, es⟩⟩, hw, rfl⟩ := List.mem_map.mp hv
    have hw_mem := (List.of_mem_zip hw).1
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw_mem
    exact M_dst.valid_pow (BaseTower.var_valid hB_dst i) _

lemma evalInTower_valid_wf {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst) :
    ∀ {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
      {M_src : CompFieldModel (B_src.field K₀) F_src}, TowerWF M₀ B_src F_src M_src →
      ∀ (vars : List (s_dst.Elem α₀)), (∀ v ∈ vars, M_dst.valid v) →
      ∀ (e : s_src.Elem α₀), M_src.valid e →
      ∀ res dens, evalInTower K₀ B_dst vars e = some (res, dens) →
        M_dst.valid res ∧ ∀ d ∈ dens, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
  intro k s_src B_src F_src _ M_src hB_src
  induction hB_src with
  | base =>
      intro vars _ e he res dens heq
      dsimp only [evalInTower] at heq
      rcases Option.some.inj heq with ⟨rfl, rfl⟩
      exact ⟨BaseTower.const_valid hB_dst e he, fun _ h => by simp at h⟩
  | @free k' s' B' F' _ M' hB' ih =>
      intro vars hvars e he res dens heq
      cases vars with
      | nil => dsimp only [evalInTower] at heq; cases heq
      | cons v₀ vs =>
          have hv₀ : M_dst.valid v₀ := hvars v₀ List.mem_cons_self
          have hvs : ∀ v ∈ vs, M_dst.valid v := fun v hv => hvars v (List.mem_cons_of_mem v₀ hv)
          have hmap : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) →
              ∀ cs ds, mapOptWithDens (evalInTower K₀ B_dst vs) l = some (cs, ds) →
                (∀ c ∈ cs, M_dst.valid c) ∧ ∀ d ∈ ds, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
            intro l; induction l with
            | nil =>
                intro _ cs ds h; dsimp only [mapOptWithDens] at h
                rcases Option.some.inj h with ⟨rfl, rfl⟩
                exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
            | cons c rest ihr =>
                intro hl cs ds h; dsimp only [mapOptWithDens] at h
                cases h1 : evalInTower K₀ B_dst vs c with
                | none => rw [h1] at h; cases h
                | some p1 =>
                    cases h2 : mapOptWithDens (evalInTower K₀ B_dst vs) rest with
                    | none => rw [h1, h2] at h; cases h
                    | some p2 =>
                        rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
                        have ha := ih vs hvs c (hl c List.mem_cons_self) p1.1 p1.2 h1
                        have hb := ihr (fun x hx => hl x (List.mem_cons_of_mem c hx)) p2.1 p2.2 h2
                        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha.1) (hb.1 x),
                          fun d hd => (List.mem_append.mp hd).elim (ha.2 d) (hb.2 d)⟩
          dsimp only [evalInTower] at heq
          cases h1 : mapOptWithDens (evalInTower K₀ B_dst vs) e.num with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
              rcases p1 with ⟨numD, d1⟩
              cases h2 : mapOptWithDens (evalInTower K₀ B_dst vs) e.den with
              | none => rw [h1, h2] at heq; cases heq
              | some p2 =>
                  rcases p2 with ⟨denD, d2⟩
                  rw [h1, h2] at heq; dsimp only at heq
                  split_ifs at heq with hdv0
                  rcases Option.some.inj heq with ⟨rfl, rfl⟩
                  have hp1 := hmap e.num he.1 numD d1 h1
                  have hp2 := hmap e.den he.2.1 denD d2 h2
                  have hnv := polyEval_valid M_dst hp1.1 hv₀
                  have hdv := polyEval_valid M_dst hp2.1 hv₀
                  have hdv_nz : M_dst.toF (polyEval (B_dst.field K₀) denD v₀) ≠ 0 :=
                    fun h0 => hdv0 ((M_dst.isZero_iff hdv).mpr h0)
                  refine ⟨M_dst.valid_mul hnv (M_dst.valid_inv hdv), fun d hd => ?_⟩
                  rcases List.mem_cons.mp hd with rfl | hd
                  · exact ⟨hdv, hdv_nz⟩
                  · exact (List.mem_append.mp hd).elim (hp1.2 d) (hp2.2 d)
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred _ fpow ih =>
      intro vars hvars e he res dens heq
      cases vars with
      | nil => dsimp only [evalInTower] at heq; cases heq
      | cons v₀ vs =>
          have hv₀ : M_dst.valid v₀ := hvars v₀ List.mem_cons_self
          have hvs : ∀ v ∈ vs, M_dst.valid v := fun v hv => hvars v (List.mem_cons_of_mem v₀ hv)
          have hmap : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) →
              ∀ cs ds, mapOptWithDens (evalInTower K₀ B_dst vs) l = some (cs, ds) →
                (∀ c ∈ cs, M_dst.valid c) ∧ ∀ d ∈ ds, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
            intro l; induction l with
            | nil =>
                intro _ cs ds h; dsimp only [mapOptWithDens] at h
                rcases Option.some.inj h with ⟨rfl, rfl⟩
                exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
            | cons c rest ihr =>
                intro hl cs ds h; dsimp only [mapOptWithDens] at h
                cases h1 : evalInTower K₀ B_dst vs c with
                | none => rw [h1] at h; cases h
                | some p1 =>
                    cases h2 : mapOptWithDens (evalInTower K₀ B_dst vs) rest with
                    | none => rw [h1, h2] at h; cases h
                    | some p2 =>
                        rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
                        have ha := ih vs hvs c (hl c List.mem_cons_self) p1.1 p1.2 h1
                        have hb := ihr (fun x hx => hl x (List.mem_cons_of_mem c hx)) p2.1 p2.2 h2
                        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha.1) (hb.1 x),
                          fun d hd => (List.mem_append.mp hd).elim (ha.2 d) (hb.2 d)⟩
          dsimp only [evalInTower] at heq
          cases h1 : mapOptWithDens (evalInTower K₀ B_dst vs) e with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
              rcases p1 with ⟨pD, d1⟩
              rw [h1] at heq; rcases Option.some.inj heq with ⟨rfl, rfl⟩
              have hp1 := hmap e he.1 pD dens h1
              exact ⟨polyEval_valid M_dst hp1.1 hv₀, hp1.2⟩

lemma evalPolyInTower_valid_wf {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field K₀) F_src} (hB_src : TowerWF M₀ B_src F_src M_src)
    {vars : List (s_dst.Elem α₀)} (hvars : ∀ v ∈ vars, M_dst.valid v) :
    ∀ {p : Poly (s_src.Elem α₀)}, M_src.PolyValid p →
      ∀ {pD dens}, evalPolyInTower K₀ B_dst vars p = some (pD, dens) →
        M_dst.PolyValid pD ∧ ∀ d ∈ dens, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
  intro p; induction p with
  | nil =>
      intro _ pD dens h; dsimp only [evalPolyInTower] at h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons c cs ih =>
      intro hp pD dens h; dsimp only [evalPolyInTower] at h
      cases h1 : evalInTower K₀ B_dst vars c with
      | none => rw [h1] at h; cases h
      | some p1 =>
          cases h2 : evalPolyInTower K₀ B_dst vars cs with
          | none => rw [h1, h2] at h; cases h
          | some p2 =>
              rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
              have ha := evalInTower_valid_wf hB_dst hB_src vars hvars c (hp c List.mem_cons_self) p1.1 p1.2 h1
              have hb := ih (fun x hx => hp x (List.mem_cons_of_mem c hx)) h2
              exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha.1) (hb.1 x),
                fun d hd => (List.mem_append.mp hd).elim (ha.2 d) (hb.2 d)⟩

lemma evalListInTower_valid_wf {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field K₀) F_src} (hB_src : TowerWF M₀ B_src F_src M_src)
    {vars : List (s_dst.Elem α₀)} (hvars : ∀ v ∈ vars, M_dst.valid v) :
    ∀ {l : List (s_src.Elem α₀)}, (∀ e ∈ l, M_src.valid e) →
      ∀ {res dens}, evalListInTower K₀ B_dst vars l = some (res, dens) →
        (∀ x ∈ res, M_dst.valid x) ∧ ∀ d ∈ dens, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
  intro l; induction l with
  | nil =>
      intro _ res dens h; dsimp only [evalListInTower] at h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons c cs ih =>
      intro hl res dens h; dsimp only [evalListInTower] at h
      cases h1 : evalInTower K₀ B_dst vars c with
      | none => rw [h1] at h; cases h
      | some p1 =>
          cases h2 : evalListInTower K₀ B_dst vars cs with
          | none => rw [h1, h2] at h; cases h
          | some p2 =>
              rw [h1, h2] at h
              rcases Option.some.inj h with ⟨rfl, rfl⟩
              have ha := evalInTower_valid_wf hB_dst hB_src vars hvars c (hl c List.mem_cons_self) p1.1 p1.2 h1
              have hb := ih (fun x hx => hl x (List.mem_cons_of_mem c hx)) h2
              exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha.1) (hb.1 x),
                fun d hd => (List.mem_append.mp hd).elim (ha.2 d) (hb.2 d)⟩

lemma frobPowK_eq_zero_iff {p : ℕ} {K : Type*} [Field K]
    (hchar : p = 0 ∨ (p.Prime ∧ CharP K p)) (e : ℕ) (x : K) :
    frobPowK p e x = 0 ↔ x = 0 := by
  rcases hchar with rfl | ⟨hp, _⟩
  · simp [frobPowK]
  · simp only [frobPowK, hp.ne_zero, ↓reduceIte]
    exact ⟨eq_zero_of_pow_eq_zero, fun h => by rw [h, zero_pow (pow_ne_zero e hp.ne_zero)]⟩

private lemma evalListInTower_eq_mapOptWithDens {α₀ : Type} (K₀ : CompField α₀)
    {m k : ℕ} {s_dst : TowerShape m} {s_src : TowerShape k}
    (B_dst : BaseTower α₀ s_dst) (vars : List (s_dst.Elem α₀)) :
    ∀ (l : List (s_src.Elem α₀)),
      evalListInTower K₀ B_dst vars l = mapOptWithDens (evalInTower K₀ B_dst vars) l
  | [] => rfl
  | c :: cs => by
      dsimp only [evalListInTower, mapOptWithDens]
      rw [evalListInTower_eq_mapOptWithDens K₀ B_dst vars cs]
      cases evalInTower K₀ B_dst vars c with
      | none => rfl
      | some p => cases mapOptWithDens (evalInTower K₀ B_dst vars) cs <;> rfl

/-- If `evalInTower` succeeds with `some (res, dens)` and all `d ∈ dens` specialize to nonzero
in `K`, and `elemHeightTower eng.elemHeight e ≤ bound`, then `ElemDefinedAt engM hK B_src a_src e`
holds automatically! -/
lemma evalInTower_elemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src) :
    ∀ (vars : List (s_dst.Elem α₀)) (hlen : vars.length = k),
      (∀ (i : Fin k),
        M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
        ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
          φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
            frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) →
      ∀ (e : s_src.Elem α₀), M_src.valid e → elemHeightTower eng.elemHeight e ≤ bound →
        ∀ res dens, evalInTower eng.K₀ B_dst vars e = some (res, dens) →
        (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
        ElemDefinedAt engM hK B_src a_src e := by
  have hcharK := engM.charP_K hK
  induction hsp_src with
  | base _ =>
      intro _ _ _ e he hh _ _ _ _
      exact ⟨he, engM.mem_baseSubring he hh⟩
  | @free k' s' B' F' _ M' hB' a' R' φ' hsp' ih =>
      intro vars hlen hvars e he hh res dens heq hdens
      cases vars with
      | nil => simp at hlen
      | cons v₀ vs =>
          have hlen_vs : vs.length = k' := by simp at hlen; omega
          have hvars_vs : ∀ (i : Fin k'),
              M_dst.valid (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) :=
            fun i => by simpa [BaseTower.frobPows] using hvars i.succ
          have hv₀ := hvars 0
          simp only [Fin.val_zero, List.getElem_cons_zero, BaseTower.frobPows,
            List.getD_cons_zero, frobPowK_zero_exp] at hv₀
          dsimp only [elemHeightTower] at hh
          have hnum_le : e.num.foldl (fun acc c => max acc (elemHeightTower eng.elemHeight c)) 1 ≤ bound :=
            le_trans (foldl_max_spec (elemHeightTower eng.elemHeight) e.den _).1 hh
          have hnum_h : ∀ c ∈ e.num, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
            le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e.num 1).2 c hc) hnum_le
          have hden_h : ∀ c ∈ e.den, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
            le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e.den _).2 c hc) hh
          dsimp only [evalInTower] at heq
          cases h1 : mapOptWithDens (evalInTower eng.K₀ B_dst vs) e.num with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
              rcases p1 with ⟨numD, d1⟩
              cases h2 : mapOptWithDens (evalInTower eng.K₀ B_dst vs) e.den with
              | none => rw [h1, h2] at heq; cases heq
              | some p2 =>
                  rcases p2 with ⟨denD, d2⟩
                  rw [h1, h2] at heq; dsimp only at heq
                  split_ifs at heq with hdv0
                  rcases Option.some.inj heq with ⟨rfl, rfl⟩
                  have hmap_def : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) →
                        (∀ c ∈ l, elemHeightTower eng.elemHeight c ≤ bound) →
                        ∀ cs ds, mapOptWithDens (evalInTower eng.K₀ B_dst vs) l = some (cs, ds) →
                        (∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                        ∀ c ∈ l, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c := by
                      intro l; induction l with
                      | nil => intro _ _ _ _ _ _ _ hc; simp at hc
                      | cons c rest ihr =>
                          intro hl_v hl_h cs ds hm hds x hx
                          dsimp only [mapOptWithDens] at hm
                          cases ha : evalInTower eng.K₀ B_dst vs c with
                          | none => rw [ha] at hm; cases hm
                          | some pa =>
                              cases hb : mapOptWithDens (evalInTower eng.K₀ B_dst vs) rest with
                              | none => rw [ha, hb] at hm; cases hm
                              | some pb =>
                                  rw [ha, hb] at hm; rcases Option.some.inj hm with ⟨rfl, rfl⟩
                                  rcases List.mem_cons.mp hx with rfl | hx
                                  · exact ih vs hlen_vs hvars_vs x (hl_v x List.mem_cons_self)
                                      (hl_h x List.mem_cons_self) pa.1 pa.2 ha
                                      (fun d hd => hds d (List.mem_append.mpr (Or.inl hd)))
                                  · exact ihr (fun y hy => hl_v y (List.mem_cons_of_mem c hy))
                                      (fun y hy => hl_h y (List.mem_cons_of_mem c hy)) pb.1 pb.2 hb
                                      (fun d hd => hds d (List.mem_append.mpr (Or.inr hd))) x hx
                  have hnum_def := hmap_def e.num he.1 hnum_h numD d1 h1
                    (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hd))))
                  have hden_def := hmap_def e.den he.2.1 hden_h denD d2 h2
                    (fun d hd => hdens d (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hd))))
                  refine ⟨hnum_def, hden_def, ?_⟩
                  intro F₂' _ M₂' hB₂' R₂' φ₂' hsp₂'
                  obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB' hB₂'
                  obtain ⟨rfl, rfl⟩ := TowerSpec.det hsp' hsp₂'
                  obtain ⟨denD', d2', hden_eq', hden_len', hdenD_v', _, hden_val'⟩ :=
                    evalListInTower_complete hsp_dst M_exp hM_char0 hsp' vs hlen_vs hvars_vs e.den he.2.1 hden_def
                  rw [evalListInTower_eq_mapOptWithDens] at hden_eq'
                  rcases Option.some.inj (h2.symm.trans hden_eq') with ⟨rfl, rfl⟩
                  have hden_R : ∀ j, (M'.polyToF e.den).coeff j ∈ R' := by
                    intro j; rw [M'.polyToF_coeff]
                    by_cases hj : j < e.den.length
                    · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp' (hden_def _ (List.getElem_mem hj))
                    · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
                  refine ⟨hden_R, ?_⟩
                  have hdenD_R : ∀ j, (M_dst.polyToF denD).coeff j ∈ R_dst := by
                    intro j; rw [M_dst.polyToF_coeff]
                    by_cases hj : j < e.den.length
                    · rw [List.getElem?_eq_getElem (hden_len'.symm ▸ hj)]
                      exact (hden_val' j hj (hden_len'.symm ▸ hj)).choose
                    · rw [List.getElem?_eq_none (by omega)]; exact R_dst.zero_mem
                  obtain ⟨hv₀_R, hv₀_eq⟩ := hv₀.2
                  obtain ⟨_, hdv_R, hdv_eq⟩ := polyEval_spec_subring φ_dst hdenD_v' hdenD_R hv₀.1 hv₀_R
                  have hpoly_eq : polyMapSubring φ_dst (M_dst.polyToF denD) hdenD_R =
                      polyMapSubring ((frobPowHom hcharK M_exp).comp φ') (M'.polyToF e.den) hden_R := by
                    ext j
                    change (polyMapSubring φ_dst _ hdenD_R).coeff j = (polyMapSubring _ _ hden_R).coeff j
                    rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    by_cases hj : j < e.den.length
                    · obtain ⟨hc_R, hc_src_R, hc_eq⟩ := hden_val' j hj (hden_len'.symm ▸ hj)
                      have hc1 : (M_dst.polyToF denD).coeff j = M_dst.toF (denD[j]'(hden_len'.symm ▸ hj)) := by
                        rw [M_dst.polyToF_coeff, List.getElem?_eq_getElem (hden_len'.symm ▸ hj)]
                      have hc2 : (M'.polyToF e.den).coeff j = M'.toF e.den[j] := by
                        rw [M'.polyToF_coeff, List.getElem?_eq_getElem hj]
                      rw [show (⟨(M_dst.polyToF denD).coeff j, hdenD_R j⟩ : R_dst) = ⟨_, hc_R⟩ from Subtype.ext hc1,
                        show (⟨(M'.polyToF e.den).coeff j, hden_R j⟩ : R') = ⟨_, hc_src_R⟩ from Subtype.ext hc2]
                      exact hc_eq
                    · have hc1 : (M_dst.polyToF denD).coeff j = 0 := by rw [M_dst.polyToF_coeff, List.getElem?_eq_none (by omega)]
                      have hc2 : (M'.polyToF e.den).coeff j = 0 := by rw [M'.polyToF_coeff, List.getElem?_eq_none (by omega)]
                      rw [show (⟨(M_dst.polyToF denD).coeff j, hdenD_R j⟩ : R_dst) = 0 from Subtype.ext hc1,
                        show (⟨(M'.polyToF e.den).coeff j, hden_R j⟩ : R') = 0 from Subtype.ext hc2,
                        map_zero, map_zero]
                  obtain ⟨hdv_R', hdv_ne⟩ := hdens _ List.mem_cons_self
                  intro hev0
                  apply hdv_ne
                  rw [show (⟨M_dst.toF (polyEval (B_dst.field eng.K₀) denD v₀), hdv_R'⟩ : R_dst) = ⟨_, hdv_R⟩ from rfl,
                    hdv_eq, hv₀_eq, hpoly_eq, polyMapSubring_comp_frobPowHom φ' eng.charP M_exp hcharK hden_R (a' 0),
                    hev0]
                  exact (frobPowK_eq_zero_iff hcharK M_exp 0).mpr rfl
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred hg_sep fpow a' R' φ' hsp' hg_R hroot ih =>
      intro vars hlen hvars e he hh res dens heq hdens
      cases vars with
      | nil => simp at hlen
      | cons v₀ vs =>
          have hlen_vs : vs.length = k' := by simp at hlen; omega
          have hvars_vs : ∀ (i : Fin k'),
              M_dst.valid (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∧
              ∃ hv : M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)) ∈ R_dst,
                φ_dst ⟨M_dst.toF (vs[i.val]'(hlen_vs.symm ▸ i.isLt)), hv⟩ =
                  frobPowK eng.charP M_exp (frobPowK eng.charP (B'.frobPows.getD i.val 0) ((a' ∘ Fin.succ) i)) :=
            fun i => by simpa [BaseTower.frobPows] using hvars i.succ
          dsimp only [evalInTower] at heq
          cases h1 : mapOptWithDens (evalInTower eng.K₀ B_dst vs) e with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
              rw [h1] at heq; rcases Option.some.inj heq with ⟨rfl, rfl⟩
              have hmap_def : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) →
                  (∀ c ∈ l, elemHeightTower eng.elemHeight c ≤ bound) →
                  ∀ cs ds, mapOptWithDens (evalInTower eng.K₀ B_dst vs) l = some (cs, ds) →
                  (∀ d ∈ ds, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
                  ∀ c ∈ l, ElemDefinedAt engM hK B' (a' ∘ Fin.succ) c := by
                intro l; induction l with
                | nil => intro _ _ _ _ _ _ _ hc; simp at hc
                | cons c rest ihr =>
                    intro hl_v hl_h cs ds hm hds x hx
                    dsimp only [mapOptWithDens] at hm
                    cases ha : evalInTower eng.K₀ B_dst vs c with
                    | none => rw [ha] at hm; cases hm
                    | some pa =>
                        cases hb : mapOptWithDens (evalInTower eng.K₀ B_dst vs) rest with
                        | none => rw [ha, hb] at hm; cases hm
                        | some pb =>
                            rw [ha, hb] at hm; rcases Option.some.inj hm with ⟨rfl, rfl⟩
                            rcases List.mem_cons.mp hx with rfl | hx
                            · exact ih vs hlen_vs hvars_vs x (hl_v x List.mem_cons_self)
                                (hl_h x List.mem_cons_self) pa.1 pa.2 ha
                                (fun d hd => hds d (List.mem_append.mpr (Or.inl hd)))
                            · exact ihr (fun y hy => hl_v y (List.mem_cons_of_mem c hy))
                                (fun y hy => hl_h y (List.mem_cons_of_mem c hy)) pb.1 pb.2 hb
                                (fun d hd => hds d (List.mem_append.mpr (Or.inr hd))) x hx
              exact hmap_def e he.1 (fun c hc => le_trans ((foldl_max_spec (elemHeightTower eng.elemHeight) e 1).2 c hc) hh)
                p1.1 p1.2 h1 hdens

lemma evalListInTower_elemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ {l : List (s_src.Elem α₀)}, (∀ e ∈ l, M_src.valid e) →
      (∀ e ∈ l, elemHeightTower eng.elemHeight e ≤ bound) →
      ∀ {res dens}, evalListInTower eng.K₀ B_dst vars l = some (res, dens) →
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∀ e ∈ l, ElemDefinedAt engM hK B_src a_src e := by
  intro l; induction l with
  | nil => intro _ _ _ _ _ _ _ he; simp at he
  | cons c cs ih =>
      intro hl_v hl_h res dens heq hdens e he
      dsimp only [evalListInTower] at heq
      cases h1 : evalInTower eng.K₀ B_dst vars c with
      | none => rw [h1] at heq; cases heq
      | some p1 =>
          cases h2 : evalListInTower eng.K₀ B_dst vars cs with
          | none => rw [h1, h2] at heq; cases heq
          | some p2 =>
              rw [h1, h2] at heq
              rcases Option.some.inj heq with ⟨rfl, rfl⟩
              rcases List.mem_cons.mp he with rfl | he
              · exact evalInTower_elemDefinedAt hsp_dst M_exp hM_char0 hsp_src vars hlen hvars
                  e (hl_v e List.mem_cons_self) (hl_h e List.mem_cons_self) p1.1 p1.2 h1
                  (fun d hd => hdens d (List.mem_append.mpr (Or.inl hd)))
              · exact ih (fun x hx => hl_v x (List.mem_cons_of_mem c hx))
                  (fun x hx => hl_h x (List.mem_cons_of_mem c hx)) h2
                  (fun d hd => hdens d (List.mem_append.mpr (Or.inr hd))) e he

lemma evalPolyInTower_elemDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst} {hB_dst : TowerWF M₀ B_dst F_dst M_dst}
    {a_dst : Fin m → K} {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a_dst R_dst φ_dst)
    (M_exp : ℕ) (hM_char0 : eng.charP = 0 → M_exp = 0)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} {hB_src : TowerWF M₀ B_src F_src M_src}
    {a_src : Fin k → K} {R_src : Subring F_src} {φ_src : R_src →+* K}
    (hsp_src : TowerSpec engM hK hB_src a_src R_src φ_src)
    {vars : List (s_dst.Elem α₀)} (hlen : vars.length = k)
    (hvars : ∀ (i : Fin k),
      M_dst.valid (vars[i.val]'(hlen.symm ▸ i.isLt)) ∧
      ∃ hv : M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)) ∈ R_dst,
        φ_dst ⟨M_dst.toF (vars[i.val]'(hlen.symm ▸ i.isLt)), hv⟩ =
          frobPowK eng.charP M_exp (frobPowK eng.charP (B_src.frobPows.getD i.val 0) (a_src i))) :
    ∀ {p : Poly (s_src.Elem α₀)}, M_src.PolyValid p →
      (∀ c ∈ p, elemHeightTower eng.elemHeight c ≤ bound) →
      ∀ {pD dens}, evalPolyInTower eng.K₀ B_dst vars p = some (pD, dens) →
      (∀ d ∈ dens, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
      ∀ c ∈ p, ElemDefinedAt engM hK B_src a_src c := by
  intro p; induction p with
  | nil => intro _ _ _ _ _ _ _ hc; simp at hc
  | cons c cs ih =>
      intro hp_v hp_h pD dens heq hdens x hx
      dsimp only [evalPolyInTower] at heq
      cases h1 : evalInTower eng.K₀ B_dst vars c with
      | none => rw [h1] at heq; cases heq
      | some p1 =>
          cases h2 : evalPolyInTower eng.K₀ B_dst vars cs with
          | none => rw [h1, h2] at heq; cases heq
          | some p2 =>
              rw [h1, h2] at heq; rcases Option.some.inj heq with ⟨rfl, rfl⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact evalInTower_elemDefinedAt hsp_dst M_exp hM_char0 hsp_src vars hlen hvars
                  x (hp_v x List.mem_cons_self) (hp_h x List.mem_cons_self) p1.1 p1.2 h1
                  (fun d hd => hdens d (List.mem_append.mpr (Or.inl hd)))
              · exact ih (fun y hy => hp_v y (List.mem_cons_of_mem c hy))
                  (fun y hy => hp_h y (List.mem_cons_of_mem c hy)) h2
                  (fun d hd => hdens d (List.mem_append.mpr (Or.inr hd))) x hx

lemma polyTrim_length_eq_natDegree_add_one_gen {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    (polyTrim K_c p).length = (M.polyToF p).natDegree + 1 := by
  have htr_v : M.PolyValid (polyTrim K_c p) := M.polyValid_trim hp
  have htr_eq : M.polyToF (polyTrim K_c p) = M.polyToF p := M.polyToF_trim hp
  have htr_nz : M.polyToF (polyTrim K_c p) ≠ 0 := htr_eq.symm ▸ hp_nz
  have htr_ne : polyTrim K_c p ≠ [] := fun h => htr_nz (by rw [h]; exact M.polyToF_nil)
  have hlast_nz : M.toF ((polyTrim K_c p).getLast htr_ne) ≠ 0 := by
    have haux : ∀ (q : Poly α), M.PolyValid q → ∀ hne : polyTrim K_c q ≠ [],
        M.toF ((polyTrim K_c q).getLast hne) ≠ 0 := by
      intro q; induction q with
      | nil => intro _ hne; exact absurd rfl hne
      | cons a rest ih =>
          intro hq hne; dsimp only [polyTrim] at hne ⊢
          revert hne
          cases hr : polyTrim K_c rest with
          | nil =>
              intro hne
              simp only [List.isEmpty_nil, Bool.true_and] at hne ⊢
              split_ifs at hne ⊢ with hcond
              · exact absurd rfl hne
              · simp only [List.getLast_singleton]
                intro ha0
                exact hcond ((M.isZero_iff (hq a List.mem_cons_self)).mpr ha0)
          | cons b bs =>
              intro hne
              simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                List.getLast_cons (List.cons_ne_nil b bs)] at hne ⊢
              have hne' : polyTrim K_c rest ≠ [] := by rw [hr]; exact List.cons_ne_nil b bs
              simpa [hr] using ih (fun x hx => hq x (List.mem_cons_of_mem a hx)) hne'
    exact haux p hp htr_ne
  have hcoeff_last : (M.polyToF (polyTrim K_c p)).coeff ((polyTrim K_c p).length - 1) ≠ 0 := by
    rw [M.polyToF_coeff, List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil htr_ne) Nat.one_pos)]
    rwa [← List.getLast_eq_getElem htr_ne]
  have hdeg_ge : (polyTrim K_c p).length - 1 ≤ (M.polyToF (polyTrim K_c p)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_last
  have hdeg_le : (M.polyToF (polyTrim K_c p)).natDegree ≤ (polyTrim K_c p).length - 1 := by
    by_contra hgt; push Not at hgt
    have h0 : (M.polyToF (polyTrim K_c p)).coeff (M.polyToF (polyTrim K_c p)).natDegree = 0 := by
      rw [M.polyToF_coeff, List.getElem?_eq_none (by omega)]
    exact (Polynomial.leadingCoeff_ne_zero.mpr htr_nz) h0
  rw [← htr_eq]
  have hpos : 0 < (polyTrim K_c p).length := List.length_pos_of_ne_nil htr_ne
  omega

lemma polyTrim_length_le {α : Type} {K_c : CompField α} :
    ∀ (p : Poly α), (polyTrim K_c p).length ≤ p.length
  | [] => le_refl 0
  | a :: rest => by
      dsimp only [polyTrim]; split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (polyTrim_length_le rest)

private lemma polyTrim_idem_gen {α : Type} {K_c : CompField α} :
    ∀ (p : Poly α), polyTrim K_c (polyTrim K_c p) = polyTrim K_c p
  | [] => rfl
  | a :: rest => by
      dsimp only [polyTrim]; split_ifs with hcond
      · rfl
      · dsimp only [polyTrim]; rw [polyTrim_idem_gen rest]; simp only [hcond, Bool.false_eq_true, ↓reduceIte]

lemma polyLC_mem_polyTrim {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    polyLC K_c (polyTrim K_c p) ∈ polyTrim K_c p := by
  have htr_nz : M.polyToF (polyTrim K_c p) ≠ 0 := (M.polyToF_trim hp).symm ▸ hp_nz
  have htr_ne : polyTrim K_c p ≠ [] := fun h => htr_nz (by rw [h]; exact M.polyToF_nil)
  dsimp only [polyLC]
  rw [polyTrim_idem_gen, List.getLast?_eq_some_getLast htr_ne]
  dsimp only
  exact List.getLast_mem htr_ne

lemma polyLC_toF {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    M.valid (polyLC K_c (polyTrim K_c p)) ∧
    M.toF (polyLC K_c (polyTrim K_c p)) = (M.polyToF p).leadingCoeff := by
  have htr_v := M.polyValid_trim hp
  have htr_eq := M.polyToF_trim hp
  have htr_nz : M.polyToF (polyTrim K_c p) ≠ 0 := htr_eq.symm ▸ hp_nz
  have htr_ne : polyTrim K_c p ≠ [] := fun h => htr_nz (by rw [h]; exact M.polyToF_nil)
  have hlen := polyTrim_length_eq_natDegree_add_one_gen M hp hp_nz
  have hmem := polyLC_mem_polyTrim M hp hp_nz
  refine ⟨htr_v _ hmem, ?_⟩
  dsimp only [polyLC]
  rw [polyTrim_idem_gen, List.getLast?_eq_some_getLast htr_ne, List.getLast_eq_getElem htr_ne]
  rw [Polynomial.leadingCoeff, ← htr_eq, M.polyToF_coeff]
  have hidx : (M.polyToF (polyTrim K_c p)).natDegree = (polyTrim K_c p).length - 1 := by
    rw [htr_eq]; omega
  rw [hidx, List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil htr_ne) Nat.one_pos)]

lemma polyTrim_dropLast_spec {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) {p : Poly α} (hp : M.PolyValid p) (hp_nz : M.polyToF p ≠ 0) :
    let pT := polyTrim K_c p
    pT.dropLast.length < pT.length ∧
    (∀ c ∈ pT.dropLast, c ∈ pT) ∧
    M.PolyValid pT.dropLast ∧
    M.polyToF pT = M.polyToF pT.dropLast +
      Polynomial.C (M.toF (polyLC K_c pT)) * Polynomial.X ^ (M.polyToF p).natDegree := by
  intro pT
  have htr_v : M.PolyValid pT := M.polyValid_trim hp
  have htr_eq : M.polyToF pT = M.polyToF p := M.polyToF_trim hp
  have hlen : pT.length = (M.polyToF p).natDegree + 1 := polyTrim_length_eq_natDegree_add_one_gen M hp hp_nz
  have hsub : ∀ c ∈ pT.dropLast, c ∈ pT := fun c hc => List.mem_of_mem_dropLast hc
  refine ⟨by rw [List.length_dropLast]; omega, hsub, fun c hc => htr_v c (hsub c hc), ?_⟩
  have hlc := (polyLC_toF M hp hp_nz).2
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    M.polyToF_coeff, M.polyToF_coeff]
  by_cases hj : j < (M.polyToF p).natDegree
  · have hne : j ≠ (M.polyToF p).natDegree := by omega
    rw [if_neg hne, mul_zero, add_zero]
    have hj1 : j < pT.dropLast.length := by rw [List.length_dropLast]; omega
    have hj2 : j < pT.length := by omega
    rw [List.getElem?_eq_getElem hj2, List.getElem?_eq_getElem hj1, List.getElem_dropLast hj1]
  · by_cases hjeq : j = (M.polyToF p).natDegree
    · subst hjeq
      rw [if_pos rfl, mul_one, hlc]
      have hnone : pT.dropLast[(M.polyToF p).natDegree]? = none :=
        List.getElem?_eq_none (by rw [List.length_dropLast]; omega)
      rw [hnone, zero_add]
      have h1 : (M.polyToF pT).coeff (M.polyToF p).natDegree = (M.polyToF p).leadingCoeff := by
        rw [htr_eq, Polynomial.leadingCoeff]
      rwa [M.polyToF_coeff] at h1
    · rw [if_neg hjeq, mul_zero, add_zero,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_dropLast]; omega)]

lemma ratFuncSpecSubring_C_extract {F' K : Type*} [Field F'] [Field K]
    {R' : Subring F'} (φ' : R' →+* K)
    (hinv : ∀ {x : F'} (hx : x ∈ R'), φ' ⟨x, hx⟩ ≠ 0 → ∃ hx' : x⁻¹ ∈ R', φ' ⟨x⁻¹, hx'⟩ = (φ' ⟨x, hx⟩)⁻¹)
    (a0 : K) {x : F'} (hx_R : polyToRF F' (Polynomial.C x) ∈ ratFuncSpecSubring φ' a0)
    (hx_ne : ratFuncSpecHom φ' a0 ⟨polyToRF F' (Polynomial.C x), hx_R⟩ ≠ 0) :
    ∃ h : x ∈ R', φ' ⟨x, h⟩ ≠ 0 := by
  have hx_R0 := hx_R
  obtain ⟨p, q, hp, hq, hq_ne, heq_rf⟩ := hx_R0
  have hq_nz : q ≠ 0 := fun h0 => hq_ne (by
    have : polyMapSubring φ' q hq = 0 := by
      ext j; change (polyMapSubring φ' q hq).coeff j = 0
      rw [polyMapSubring_coeff, show (⟨q.coeff j, hq j⟩ : R') = 0 from Subtype.ext (by simp [h0]), map_zero]
    rw [this, Polynomial.eval_zero])
  have heq_p : Polynomial.C x * q = p := by
    have hq_rf_nz : polyToRF F' q ≠ 0 := fun h0 =>
      hq_nz (RatFunc.algebraMap_injective F' (by simpa [polyToRF] using h0))
    have hmul_rf : polyToRF F' (Polynomial.C x * q) = polyToRF F' p := by
      rw [map_mul, heq_rf, div_mul_cancel₀ _ hq_rf_nz]
    exact RatFunc.algebraMap_injective F' hmul_rf
  have hex_j : ∃ j₀, φ' ⟨q.coeff j₀, hq j₀⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    have hq0 : polyMapSubring φ' q hq = 0 := by
      ext j; change (polyMapSubring φ' q hq).coeff j = 0
      rw [polyMapSubring_coeff]; exact hall j
    exact hq_ne (by rw [hq0, Polynomial.eval_zero])
  obtain ⟨j₀, hj₀_ne⟩ := hex_j
  have hc_eq : x * q.coeff j₀ = p.coeff j₀ := by
    simpa [Polynomial.coeff_C_mul] using congr_arg (fun f : Polynomial F' => f.coeff j₀) heq_p
  have hq0_nz : q.coeff j₀ ≠ 0 := fun h0 => hj₀_ne (by
    rw [show (⟨q.coeff j₀, hq j₀⟩ : R') = 0 from Subtype.ext h0, map_zero])
  obtain ⟨hinv_R, _⟩ := hinv (hq j₀) hj₀_ne
  have hx' : x ∈ R' := by
    have : x = p.coeff j₀ * (q.coeff j₀)⁻¹ := by rw [← hc_eq, mul_inv_cancel_right₀ hq0_nz]
    rw [this]; exact R'.mul_mem (hp j₀) hinv_R
  obtain ⟨hC_R, hC_eq⟩ := ratFuncSpecHom_C φ' a0 hx'
  refine ⟨hx', ?_⟩
  rw [← hC_eq]
  have hsub : (⟨polyToRF F' (Polynomial.C x), hC_R⟩ : ratFuncSpecSubring φ' a0) =
      ⟨polyToRF F' (Polynomial.C x), hx_R⟩ := rfl
  rw [hsub]; exact hx_ne

set_option maxHeartbeats 600000 in
lemma adjoinRootSpecSubring_of_extract {F' K : Type*} [Field F'] [Field K]
    {R' : Subring F'} (φ' : R' →+* K)
    (hinv : ∀ {x : F'} (hx : x ∈ R'), φ' ⟨x, hx⟩ ≠ 0 → ∃ hx' : x⁻¹ ∈ R', φ' ⟨x⁻¹, hx'⟩ = (φ' ⟨x, hx⟩)⁻¹)
    {g : Polynomial F'} (hg_mon : g.Monic) [Fact (Irreducible g)]
    (hg_R : ∀ j, g.coeff j ∈ R') {α : K}
    (hroot : (polyMapSubring φ' g hg_R).eval α = 0)
    {x : F'}
    (hx_R : AdjoinRoot.of g x ∈ specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot))
    (hx_ne : specLocHom (adjoinRootSpecHom φ' hg_mon hg_R hroot) ⟨AdjoinRoot.of g x, hx_R⟩ ≠ 0) :
    ∃ h : x ∈ R', φ' ⟨x, h⟩ ≠ 0 := by
  have hx_R0 := hx_R
  obtain ⟨u, v, hu, hv, hv_ne, heq_uv⟩ := hx_R0
  obtain ⟨p, hp, rfl⟩ := hu
  obtain ⟨q, hq, rfl⟩ := hv
  have hg_lift_mon : (polyLiftSubring g hg_R).Monic := by
    have h1 := polyLiftSubring_map_subtype g hg_R
    have hdeg : (polyLiftSubring g hg_R).natDegree = g.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (f := R'.subtype) Subtype.val_injective, h1]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    change R'.subtype ((polyLiftSubring g hg_R).coeff g.natDegree) = 1
    rw [← Polynomial.coeff_map, h1]; exact hg_mon.leadingCoeff
  set pR := p %ₘ g
  set qR := q %ₘ g
  have hpR_R : ∀ j, pR.coeff j ∈ R' := fun j => by
    have h1 : (polyLiftSubring p hp %ₘ polyLiftSubring g hg_R).map R'.subtype = pR := by
      rw [Polynomial.map_modByMonic R'.subtype hg_lift_mon,
        polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
    rw [← h1, Polynomial.coeff_map]; exact ((polyLiftSubring p hp %ₘ polyLiftSubring g hg_R).coeff j).2
  have hqR_R : ∀ j, qR.coeff j ∈ R' := fun j => by
    have h1 : (polyLiftSubring q hq %ₘ polyLiftSubring g hg_R).map R'.subtype = qR := by
      rw [Polynomial.map_modByMonic R'.subtype hg_lift_mon,
        polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
    rw [← h1, Polynomial.coeff_map]; exact ((polyLiftSubring q hq %ₘ polyLiftSubring g hg_R).coeff j).2
  have hpR_mk : AdjoinRoot.mk g pR = AdjoinRoot.mk g p := by
    have h1 := congr_arg (AdjoinRoot.mk g) (Polynomial.modByMonic_add_div p g)
    simpa [map_add, map_mul, AdjoinRoot.mk_self] using h1
  have hqR_mk : AdjoinRoot.mk g qR = AdjoinRoot.mk g q := by
    have h1 := congr_arg (AdjoinRoot.mk g) (Polynomial.modByMonic_add_div q g)
    simpa [map_add, map_mul, AdjoinRoot.mk_self] using h1
  obtain ⟨hmq, heq⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hq
  obtain ⟨hmqR, heqR⟩ := adjoinRootSpecHom_mk φ' hg_mon hg_R hroot hqR_R
  have hqR_ne : (polyMapSubring φ' qR hqR_R).eval α ≠ 0 := by
    rw [← heqR]
    have hsub : (⟨AdjoinRoot.mk g qR, hmqR⟩ : adjoinRootSpecSubring R' g) =
        ⟨AdjoinRoot.mk g q, hmq⟩ := Subtype.ext hqR_mk
    rw [hsub]; exact hv_ne
  have hq_nz_ar : AdjoinRoot.mk g q ≠ 0 := fun h0 => hv_ne (by
    rw [show (⟨AdjoinRoot.mk g q, hmq⟩ : adjoinRootSpecSubring R' g) = 0 from Subtype.ext h0, map_zero])
  have hmul_mk : AdjoinRoot.mk g (Polynomial.C x * qR) = AdjoinRoot.mk g pR := by
    rw [map_mul, AdjoinRoot.mk_C, hqR_mk, hpR_mk, heq_uv, div_mul_cancel₀ _ hq_nz_ar]
  have hdeg_pR : pR.degree < g.degree := Polynomial.degree_modByMonic_lt p hg_mon
  have hdeg_qR : qR.degree < g.degree := Polynomial.degree_modByMonic_lt q hg_mon
  have hdeg_CqR : (Polynomial.C x * qR).degree < g.degree :=
    lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (add_le_of_nonpos_left Polynomial.degree_C_le)) hdeg_qR
  have hpoly_eq : Polynomial.C x * qR = pR := by
    by_contra hne_p
    have hdvd : g ∣ Polynomial.C x * qR - pR := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, hmul_mk, sub_self]
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd (sub_ne_zero.mpr hne_p))
      (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg_CqR hdeg_pR))
  have hex_j : ∃ j₀, φ' ⟨qR.coeff j₀, hqR_R j₀⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    have hq0 : polyMapSubring φ' qR hqR_R = 0 := by
      ext j; change (polyMapSubring φ' qR hqR_R).coeff j = 0
      rw [polyMapSubring_coeff]; exact hall j
    exact hqR_ne (by rw [hq0, Polynomial.eval_zero])
  obtain ⟨j₀, hj₀_ne⟩ := hex_j
  have hc_eq : x * qR.coeff j₀ = pR.coeff j₀ := by
    simpa [Polynomial.coeff_C_mul] using congr_arg (fun f : Polynomial F' => f.coeff j₀) hpoly_eq
  have hq0_nz : qR.coeff j₀ ≠ 0 := fun h0 => hj₀_ne (by
    rw [show (⟨qR.coeff j₀, hqR_R j₀⟩ : R') = 0 from Subtype.ext h0, map_zero])
  obtain ⟨hinv_R, _⟩ := hinv (hqR_R j₀) hj₀_ne
  have hx' : x ∈ R' := by
    have : x = pR.coeff j₀ * (qR.coeff j₀)⁻¹ := by rw [← hc_eq, mul_inv_cancel_right₀ hq0_nz]
    rw [this]; exact R'.mul_mem (hpR_R j₀) hinv_R
  obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg_mon hg_R hroot hx'
  obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_mon hg_R hroot) h_of_R
  refine ⟨hx', ?_⟩
  rw [← h_of_eq, ← h_loc_eq]
  have hsub : (⟨AdjoinRoot.of g x, h_loc_R⟩ : specLocSubring (adjoinRootSpecHom φ' hg_mon hg_R hroot)) =
      ⟨AdjoinRoot.of g x, hx_R⟩ := rfl
  rw [hsub]; exact hx_ne

lemma polyMapSubring_frobPow_eval {α : Type} {K_c : CompField α} {F K : Type*}
    [Field F] [Field K] {M : CompFieldModel K_c F} {R : Subring F} (φ : R →+* K)
    {p : ℕ} (hchar : p = 0 ∨ (p.Prime ∧ CharP K p)) (e : ℕ)
    {f : Poly α} (hf : M.PolyValid f)
    (hf_R : ∀ j, (M.polyToF f).coeff j ∈ R)
    (hfp_R : ∀ j, (M.polyToF (polyFrobPow K_c p e f)).coeff j ∈ R) (x : K) :
    (polyMapSubring φ (M.polyToF (polyFrobPow K_c p e f)) hfp_R).eval (frobPowK p e x) =
      frobPowK p e ((polyMapSubring φ (M.polyToF f) hf_R).eval x) := by
  have hfp_spec := (polyFrobPow_spec M p e hf).2
  have hpoly_eq : polyMapSubring φ (M.polyToF (polyFrobPow K_c p e f)) hfp_R =
      polyMapSubring ((frobPowHom hchar e).comp φ) (M.polyToF f) hf_R := by
    ext j
    change (polyMapSubring φ _ hfp_R).coeff j = (polyMapSubring _ _ hf_R).coeff j
    rw [polyMapSubring_coeff, polyMapSubring_coeff]
    have hc := hfp_spec j
    rcases hchar with rfl | ⟨hp, _⟩
    · simp only [true_or, ↓reduceIte] at hc
      have hsub : (⟨(M.polyToF (polyFrobPow K_c 0 e f)).coeff j, hfp_R j⟩ : R) =
          ⟨(M.polyToF f).coeff j, hf_R j⟩ := Subtype.ext hc
      rw [hsub]; simp [frobPowHom, frobPowK]
    · by_cases he0 : e = 0
      · subst he0
        simp only [or_true, ↓reduceIte] at hc
        have hsub : (⟨(M.polyToF (polyFrobPow K_c p 0 f)).coeff j, hfp_R j⟩ : R) =
            ⟨(M.polyToF f).coeff j, hf_R j⟩ := Subtype.ext hc
        rw [hsub]; simp [frobPowHom, frobPowK]
      · have hne : ¬(p = 0 ∨ e = 0) := not_or.mpr ⟨hp.ne_zero, he0⟩
        rw [if_neg hne] at hc
        have hsub : (⟨(M.polyToF (polyFrobPow K_c p e f)).coeff j, hfp_R j⟩ : R) =
            ⟨(M.polyToF f).coeff j, hf_R j⟩ ^ (p ^ e) := Subtype.ext hc
        rw [hsub, map_pow]; simp [frobPowHom, frobPowK, hp.ne_zero]
  rw [hpoly_eq, polyMapSubring_comp_frobPowHom φ p e hchar hf_R x]

lemma polyResultant_spec_subring_lc_ne {α : Type} {K_c : CompField α} {F K : Type*}
    [Field F] [Field K] {M : CompFieldModel K_c F} {R : Subring F} (φ : R →+* K)
    (hinv : ∀ {x : F} (hx : x ∈ R), φ ⟨x, hx⟩ ≠ 0 → ∃ hx' : x⁻¹ ∈ R, φ ⟨x⁻¹, hx'⟩ = (φ ⟨x, hx⟩)⁻¹)
    {p q : Poly α} (hp_v : M.PolyValid p) (hq_v : M.PolyValid q)
    (hp_deg : 1 ≤ (M.polyToF p).natDegree)
    (hp_R : ∀ j, (M.polyToF p).coeff j ∈ R) (hq_R : ∀ j, (M.polyToF q).coeff j ∈ R)
    (hlc_ne : φ ⟨(M.polyToF p).leadingCoeff, hp_R (M.polyToF p).natDegree⟩ ≠ 0) :
    M.valid (polyResultant K_c p q) ∧
    ∃ hres_R : M.toF (polyResultant K_c p q) ∈ R,
      (φ ⟨M.toF (polyResultant K_c p q), hres_R⟩ ≠ 0 ↔
        ∀ β : AlgebraicClosure K,
          ((polyMapSubring φ (M.polyToF p) hp_R).map (algebraMap K (AlgebraicClosure K))).eval β = 0 →
          ((polyMapSubring φ (M.polyToF q) hq_R).map (algebraMap K (AlgebraicClosure K))).eval β ≠ 0) := by
  let ΩF := AlgebraicClosure F
  let ιF : F →+* ΩF := algebraMap F ΩF
  obtain ⟨hres_v, hres_alg⟩ := M.polyResultant_spec ιF hp_v hq_v
  have hp_nz : M.polyToF p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hlc_nz : (M.polyToF p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_nz
  obtain ⟨hlc_inv_R, hlc_inv_eq⟩ := hinv (hp_R (M.polyToF p).natDegree) hlc_ne
  let lcE := polyLC K_c (polyTrim K_c p)
  obtain ⟨hlcE_v, hlcE_toF⟩ := polyLC_toF M hp_v hp_nz
  let invLcE := K_c.inv lcE
  have hinvLcE_v : M.valid invLcE := M.valid_inv hlcE_v
  have hinvLcE_toF : M.toF invLcE = (M.polyToF p).leadingCoeff⁻¹ := by
    rw [M.toF_inv hlcE_v, hlcE_toF]
  let pm := polyScale K_c invLcE p
  have hpm_v : M.PolyValid pm := M.polyValid_scale hinvLcE_v hp_v
  have hpm_toF : M.polyToF pm = Polynomial.C (M.polyToF p).leadingCoeff⁻¹ * M.polyToF p := by
    rw [M.polyToF_scale hinvLcE_v hp_v, hinvLcE_toF]
  have hpm_mon : (M.polyToF pm).Monic := by
    rw [hpm_toF, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_nz]
  have hpm_deg : 1 ≤ (M.polyToF pm).natDegree := by
    rw [hpm_toF, Polynomial.natDegree_C_mul (inv_ne_zero hlc_nz)]; exact hp_deg
  have hpm_R : ∀ j, (M.polyToF pm).coeff j ∈ R := fun j => by
    rw [hpm_toF, Polynomial.coeff_C_mul]; exact R.mul_mem hlc_inv_R (hp_R j)
  obtain ⟨_, hres_pm_R, hres_pm_iff⟩ :=
    polyResultant_spec_subring φ hpm_v hq_v hpm_mon hpm_deg hpm_R hq_R
  obtain ⟨_, hres_pm_alg⟩ := M.polyResultant_spec ιF hpm_v hq_v
  have hmul_eq : M.toF (polyResultant K_c p q) =
      (M.polyToF p).leadingCoeff ^ (M.polyToF q).natDegree * M.toF (polyResultant K_c pm q) := by
    apply ιF.injective
    rw [hres_alg, map_mul, map_pow, hres_pm_alg]
    unfold CompFieldModel.algResultant
    by_cases hq0 : M.polyToF q = 0
    · simp [hq0]
    · rw [if_neg (not_or.mpr ⟨hp_nz, hq0⟩), if_neg (not_or.mpr ⟨hpm_mon.ne_zero, hq0⟩),
        hpm_mon.leadingCoeff, map_one, one_pow, one_mul]
      have hroots_eq : ((M.polyToF pm).map ιF).roots = ((M.polyToF p).map ιF).roots := by
        rw [hpm_toF, Polynomial.map_mul, Polynomial.map_C]
        exact Polynomial.roots_C_mul _ (map_ne_zero_of_mem_nonZeroDivisors ιF ιF.injective
          (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hlc_nz)))
      rw [hroots_eq]
  have hres_R : M.toF (polyResultant K_c p q) ∈ R := by
    rw [hmul_eq]; exact R.mul_mem (R.pow_mem (hp_R (M.polyToF p).natDegree) _) hres_pm_R
  refine ⟨hres_v, hres_R, ?_⟩
  have hsub : (⟨M.toF (polyResultant K_c p q), hres_R⟩ : R) =
      ⟨(M.polyToF p).leadingCoeff, hp_R (M.polyToF p).natDegree⟩ ^ (M.polyToF q).natDegree *
      ⟨M.toF (polyResultant K_c pm q), hres_pm_R⟩ := Subtype.ext hmul_eq
  rw [hsub, map_mul, map_pow]
  have hpow_ne : (φ ⟨(M.polyToF p).leadingCoeff, hp_R (M.polyToF p).natDegree⟩) ^ (M.polyToF q).natDegree ≠ 0 :=
    pow_ne_zero _ hlc_ne
  rw [mul_ne_zero_iff, and_iff_right hpow_ne, hres_pm_iff]
  have hpm_map : polyMapSubring φ (M.polyToF pm) hpm_R =
      Polynomial.C (φ ⟨(M.polyToF p).leadingCoeff⁻¹, hlc_inv_R⟩) *
        polyMapSubring φ (M.polyToF p) hp_R := by
    ext j
    change (polyMapSubring φ (M.polyToF pm) hpm_R).coeff j = _
    rw [polyMapSubring_coeff, Polynomial.coeff_C_mul, polyMapSubring_coeff]
    have h1 : (M.polyToF pm).coeff j = (M.polyToF p).leadingCoeff⁻¹ * (M.polyToF p).coeff j := by
      rw [hpm_toF, Polynomial.coeff_C_mul]
    have hsub' : (⟨(M.polyToF pm).coeff j, hpm_R j⟩ : R) =
        ⟨(M.polyToF p).leadingCoeff⁻¹, hlc_inv_R⟩ * ⟨(M.polyToF p).coeff j, hp_R j⟩ := Subtype.ext h1
    rw [hsub', map_mul]
  have hinv_ne : φ ⟨(M.polyToF p).leadingCoeff⁻¹, hlc_inv_R⟩ ≠ 0 := by
    have hlc_inv_eq' : φ ⟨(M.polyToF p).leadingCoeff⁻¹, hlc_inv_R⟩ =
        (φ ⟨(M.polyToF p).leadingCoeff, hp_R (M.polyToF p).natDegree⟩)⁻¹ := hlc_inv_eq
    rw [hlc_inv_eq']; exact inv_ne_zero hlc_ne
  constructor <;> intro hall β hβ
  · apply hall β
    rw [hpm_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, hβ, mul_zero]
  · apply hall β
    rw [hpm_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hβ
    have hc_ne : (algebraMap K (AlgebraicClosure K)) (φ ⟨(M.polyToF p).leadingCoeff⁻¹, hlc_inv_R⟩) ≠ 0 :=
      mt (fun h => (algebraMap K (AlgebraicClosure K)).injective (h.trans (map_zero _).symm)) hinv_ne
    exact (mul_eq_zero.mp hβ).resolve_left hc_ne

/-! ## Section 2: `evalAncestorsNZ` and `refineEval2Fuel` -/

/-- Well-formedness of an ancestor list `List (Σ s_i, BaseTower α₀ s_i × List (s_i.Elem α₀))`. -/
def AncestorsWF {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    (M₀ : CompFieldModel eng.K₀ F₀) {n : ℕ}
    (ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))) : Prop :=
  ∀ anc ∈ ancestors,
    ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i),
      TowerWF M₀ anc.2.1 F_i M_i ∧ ∀ w ∈ anc.2.2, M_i.valid w

lemma ancestorsHeight_spec {α₀ : Type} {h₀ : α₀ → ℕ} {n : ℕ}
    {ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))}
    {anc : Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀)}
    (hanc : anc ∈ ancestors) {w : anc.1.Elem α₀} (hw : w ∈ anc.2.2) :
    elemHeightTower h₀ w ≤ ancestorsHeight h₀ ancestors := by
  have hfold : ∀ (l : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (listHeightTower h₀ x.2.2)) acc ∧
      ∀ x ∈ l, listHeightTower h₀ x.2.2 ≤ l.foldl (fun a y => max a (listHeightTower h₀ y.2.2)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by simp at h⟩
    | cons a rest ih =>
        intro acc
        have hrest := ih (max acc (listHeightTower h₀ a.2.2))
        refine ⟨le_trans (le_max_left _ _) hrest.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) hrest.1
        · exact hrest.2 x hx'
  exact le_trans (listHeightTower_spec hw) ((hfold ancestors 1).2 anc hanc)

lemma evalAncestorsNZ_valid_wf {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {n : ℕ}
    {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    (hB_dst : TowerWF M₀ B_dst F_dst M_dst) :
    ∀ {ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))},
      AncestorsWF M₀ ancestors →
      ∀ {ancD d4}, evalAncestorsNZ eng B_dst ancestors = some (ancD, d4) →
        (∀ x ∈ ancD, M_dst.valid x) ∧ (∀ d ∈ d4, M_dst.valid d ∧ M_dst.toF d ≠ 0)
  | [], _, _, _, h => by
      dsimp only [evalAncestorsNZ] at h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      exact ⟨fun _ hx => by simp at hx, fun _ hd => by simp at hd⟩
  | ⟨s_i, B_i, nz_i⟩ :: rest, hwf, ancD, d4, h => by
      dsimp only [evalAncestorsNZ] at h
      cases h1 : evalListInTower eng.K₀ B_dst (B_i.varsForSrc eng.K₀ eng.charP B_dst) nz_i with
      | none => rw [h1] at h; cases h
      | some a1 =>
        rcases a1 with ⟨nD, d1⟩
        cases h2 : evalAncestorsNZ eng B_dst rest with
        | none => rw [h1, h2] at h; cases h
        | some a2 =>
          rcases a2 with ⟨rD, d2⟩
          rw [h1, h2] at h
          rcases Option.some.inj h with ⟨rfl, rfl⟩
          obtain ⟨F_i, _, M_i, hB_i, hnz_i⟩ := hwf ⟨s_i, B_i, nz_i⟩ List.mem_cons_self
          have hwf1 := evalListInTower_valid_wf hB_dst hB_i (varsForSrc_valid eng.charP B_i hB_dst) hnz_i h1
          have hwf2 := evalAncestorsNZ_valid_wf hB_dst
            (fun a ha => hwf a (List.mem_cons_of_mem _ ha)) h2
          exact ⟨fun x hx => (List.mem_append.mp hx).elim (hwf1.1 x) (hwf2.1 x),
            fun d hd => (List.mem_append.mp hd).elim (hwf1.2 d) (hwf2.2 d)⟩

lemma evalAncestorsNZ_sound {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst} {a : Fin n → K}
    {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst) :
    ∀ {ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))},
      AncestorsWF M₀ ancestors →
      ancestorsHeight eng.elemHeight ancestors ≤ bound →
      ∀ {ancD d4}, evalAncestorsNZ eng B_dst ancestors = some (ancD, d4) →
        (∀ x ∈ ancD, ∃ hx : M_dst.toF x ∈ R_dst, φ_dst ⟨M_dst.toF x, hx⟩ ≠ 0) →
        (∀ d ∈ d4, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0) →
        ∀ anc ∈ ancestors,
          ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
            {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* K},
            TowerSpec engM hK hB_i a R_i φ_i →
            ∀ w ∈ anc.2.2, ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0
  | [], _, _, _, _, _, _, _, anc, hanc, _, _, _, _, _, _, _, _, _ => by simp at hanc
  | ⟨s_i, B_i, nz_i⟩ :: rest, hwf, hh, ancD, d4, h, hancD_nz, hd4_nz, anc, hanc, F_i, _, M_i, hB_i, R_i, φ_i, hsp_i, w, hw => by
      dsimp only [evalAncestorsNZ] at h
      cases h1 : evalListInTower eng.K₀ B_dst (B_i.varsForSrc eng.K₀ eng.charP B_dst) nz_i with
      | none => rw [h1] at h; cases h
      | some a1 =>
        rcases a1 with ⟨nD, d1⟩
        cases h2 : evalAncestorsNZ eng B_dst rest with
        | none => rw [h1, h2] at h; cases h
        | some a2 =>
          rcases a2 with ⟨rD, d2⟩
          rw [h1, h2] at h
          rcases Option.some.inj h with ⟨rfl, rfl⟩
          rcases List.mem_cons.mp hanc with rfl | hanc'
          · obtain ⟨F_i', _, M_i', hB_i', hnz_i'⟩ := hwf ⟨s_i, B_i, nz_i⟩ List.mem_cons_self
            obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_i hB_i'
            obtain ⟨hlen_i, hvars_i⟩ := varsForSrc_spec B_i hsp_dst
            have hM0 : eng.charP = 0 → (if eng.charP == 0 then 0 else B_dst.maxFrobPow) = 0 := fun h0 => by simp [h0]
            have hh_i : ∀ u ∈ nz_i, elemHeightTower eng.elemHeight u ≤ bound := fun u hu =>
              le_trans (ancestorsHeight_spec (anc := ⟨s_i, B_i, nz_i⟩) List.mem_cons_self hu) hh
            have hdef_i := evalListInTower_elemDefinedAt hsp_dst _ hM0 hsp_i hlen_i hvars_i
              hnz_i' hh_i h1 (fun d hd => hd4_nz d (List.mem_append_left _ hd))
            have hsd_i := evalListInTower_sound hsp_dst _ hM0 hsp_i hlen_i hvars_i
              nz_i hnz_i' nD d1 h1
            have hvals_i := hsd_i.2.2.2 (fun d hd => hd4_nz d (List.mem_append_left _ hd)) hdef_i
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            obtain ⟨hx_R, hw_R, hval_eq⟩ := hvals_i j hj
            obtain ⟨hx_R', hx_ne⟩ := hancD_nz _ (List.mem_append_left _ (List.getElem_mem (hsd_i.2.2.1.symm ▸ hj)))
            refine ⟨hw_R, fun hw0 => hx_ne ?_⟩
            rw [show (⟨M_dst.toF (nD[j]'(hsd_i.2.2.1.symm ▸ hj)), hx_R'⟩ : R_dst) = ⟨_, hx_R⟩ from rfl,
              hval_eq, hw0, (frobPowK_eq_zero_iff (engM.charP_K hK) _ 0).mpr rfl]
          · have hhh_rest : ancestorsHeight eng.elemHeight rest ≤ bound := by
              have hle : ∀ (l : List (Σ s_j : TowerShape n, BaseTower α₀ s_j × List (s_j.Elem α₀))) (a b : ℕ),
                  a ≤ b → l.foldl (fun acc x => max acc (listHeightTower eng.elemHeight x.2.2)) a ≤
                    l.foldl (fun acc x => max acc (listHeightTower eng.elemHeight x.2.2)) b := by
                intro l; induction l with
                | nil => intro a b hab; exact hab
                | cons x xs ih => intro a b hab; exact ih _ _ (max_le_max_right _ hab)
              exact le_trans (hle rest 1 (max 1 (listHeightTower eng.elemHeight nz_i)) (le_max_left _ _)) hh
            exact evalAncestorsNZ_sound hsp_dst
              (fun a ha => hwf a (List.mem_cons_of_mem _ ha)) hhh_rest h2
              (fun x hx => hancD_nz x (List.mem_append_right _ hx))
              (fun d hd => hd4_nz d (List.mem_append_right _ hd))
              anc hanc' hsp_i w hw

lemma evalAncestorsNZ_complete {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s_dst : TowerShape n} {B_dst : BaseTower α₀ s_dst}
    {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
    {hB_dst : TowerWF M₀ B_dst F_dst M_dst} {a : Fin n → K}
    {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
    (hsp_dst : TowerSpec engM hK hB_dst a R_dst φ_dst) :
    ∀ {ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))},
      (∀ anc ∈ ancestors,
        ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i)
          (hB_i : TowerWF M₀ anc.2.1 F_i M_i) (R_i : Subring F_i) (φ_i : R_i →+* K),
          TowerSpec engM hK hB_i a R_i φ_i ∧
          ∀ w ∈ anc.2.2, M_i.valid w ∧ ElemDefinedAt engM hK anc.2.1 a w ∧
            ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0) →
      ∃ ancD d4, evalAncestorsNZ eng B_dst ancestors = some (ancD, d4) ∧
        (∀ x ∈ ancD, ∃ hx : M_dst.toF x ∈ R_dst, φ_dst ⟨M_dst.toF x, hx⟩ ≠ 0) ∧
        (∀ d ∈ d4, ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0)
  | [], _ => ⟨[], [], rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | ⟨s_i, B_i, nz_i⟩ :: rest, hok => by
      obtain ⟨F_i, _, M_i, hB_i, R_i, φ_i, hsp_i, hnz_i⟩ := hok ⟨s_i, B_i, nz_i⟩ List.mem_cons_self
      obtain ⟨hlen_i, hvars_i⟩ := varsForSrc_spec B_i hsp_dst
      have hM0 : eng.charP = 0 → (if eng.charP == 0 then 0 else B_dst.maxFrobPow) = 0 := fun h0 => by simp [h0]
      obtain ⟨nD, d1, h1, hlen1, _, hd1_nz, hvals1⟩ := evalListInTower_complete hsp_dst _ hM0 hsp_i
        _ hlen_i hvars_i nz_i (fun w hw => (hnz_i w hw).1) (fun w hw => (hnz_i w hw).2.1)
      obtain ⟨rD, d2, h2, hrD_nz, hd2_nz⟩ := evalAncestorsNZ_complete hsp_dst
        (fun anc hanc => hok anc (List.mem_cons_of_mem _ hanc))
      refine ⟨nD ++ rD, d1 ++ d2, ?_, ?_, ?_⟩
      · dsimp only [evalAncestorsNZ]; rw [h1, h2]
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx1
          obtain ⟨hx_R, hw_R, hval_eq⟩ := hvals1 j (hlen1.symm ▸ hj) hj
          obtain ⟨_, _, hw_R', hw_ne⟩ := hnz_i _ (List.getElem_mem (hlen1.symm ▸ hj))
          refine ⟨hx_R, fun hx0 => hw_ne ?_⟩
          have h0 : frobPowK eng.charP _ (φ_i ⟨M_i.toF (nz_i[j]'(hlen1.symm ▸ hj)), hw_R⟩) = 0 :=
            hval_eq.symm.trans hx0
          exact (frobPowK_eq_zero_iff (engM.charP_K hK) _ _).mp h0
        · exact hrD_nz x hx2
      · intro d hd
        exact (List.mem_append.mp hd).elim (fun h => (hd1_nz d h).2) (hd2_nz d)

/-- A tower `B` is structurally defined at `a` if every `.alg` defining polynomial `g` along `B`
has all its coefficients `ElemDefinedAt` on the underlying tower `B'`. -/
def TowerDefinedAt {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (hK : engM.validFinField K bound) :
    {n : ℕ} → {s : TowerShape n} → BaseTower α₀ s → (Fin n → K) → Prop
  | _, .base, .base, _ => True
  | _, .free _, .free B', a => TowerDefinedAt engM hK B' (a ∘ Fin.succ)
  | _, .alg _, .alg B' g _, a =>
      TowerDefinedAt engM hK B' (a ∘ Fin.succ) ∧
      ∀ c ∈ g, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c

/-- Specification predicate for a recursive base-tower restriction function `recBase` at height `n`. -/
def RecBaseSpec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀) {n : ℕ}
    (recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))) : Prop :=
  ∀ {s' : TowerShape n} (B' : BaseTower α₀ s') {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} (hB' : TowerWF M₀ B' F' M')
    (u : s'.Elem α₀) (hu_v : M'.valid u),
    (∀ br ∈ (recBase B' u).2,
      br.1.dim ≤ s'.dim ∧
      (M'.toF u ≠ 0 → br.1.dim < s'.dim) ∧
      ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F''),
        TowerWF M₀ br.2.1 F'' M'' ∧ ∀ v ∈ br.2.2, M''.valid v ∧ M''.toF v ≠ 0) ∧
    (∀ (K : Type) [Field K] [Fintype K] (bound : ℕ) (hK : engM.validFinField K bound),
      (recBase B' u).1 ≤ bound →
      ∀ (a : Fin n → K),
        (∀ br ∈ (recBase B' u).2,
          ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
            {hB'' : TowerWF M₀ br.2.1 F'' M''} {R'' : Subring F''} {φ'' : R'' →+* K},
            TowerSpec engM hK hB'' a R'' φ'' →
            (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
            ∃ (R' : Subring F') (φ' : R' →+* K),
              TowerSpec engM hK hB' a R' φ' ∧
              (ElemDefinedAt engM hK B' a u → ∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ = 0)) ∧
        (∀ {R' : Subring F'} {φ' : R' →+* K},
          TowerSpec engM hK hB' a R' φ' →
          TowerDefinedAt engM hK B' a →
          ElemDefinedAt engM hK B' a u →
          (∃ hu : M'.toF u ∈ R', φ' ⟨M'.toF u, hu⟩ = 0) →
          ∃ br ∈ (recBase B' u).2,
            ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F'')
              (hB'' : TowerWF M₀ br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
              TowerSpec engM hK hB'' a R'' φ'' ∧
              TowerDefinedAt engM hK br.2.1 a ∧
              ∀ v ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a v ∧
                ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0))

set_option maxHeartbeats 1600000 in
lemma refineEval2Fuel_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀} {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase)
    {s_src : TowerShape n}
    (B_src : BaseTower α₀ s_src) {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} (hB_src : TowerWF M₀ B_src F_src M_src)
    (p₁ p₂ : Poly (s_src.Elem α₀)) (ls : List (s_src.Elem α₀))
    (hp₁_v : M_src.PolyValid p₁) (hp₂_v : M_src.PolyValid p₂)
    (hls_v : ∀ w ∈ ls, M_src.valid w) :
    ∀ (dimFuel : ℕ) {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
      {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
      (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
      (ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))),
      AncestorsWF M₀ ancestors →
      let out := refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B_dst ancestors
      -- (1) Well-formedness and dimension bound:
      (∀ br ∈ out.2,
        br.1.dim ≤ s_dst.dim ∧
        br.2.2.2.1.length = p₁.length ∧
        br.2.2.2.2.length = p₂.length ∧
        ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F''),
          TowerWF M₀ br.2.1 F'' M'' ∧
          (∀ v ∈ br.2.2.1, M''.valid v ∧ M''.toF v ≠ 0) ∧
          M''.PolyValid br.2.2.2.1 ∧ M''.PolyValid br.2.2.2.2) ∧
      -- (2) Soundness & Completeness:
      (∀ (K : Type) [Field K] [Fintype K] (bound : ℕ) (hK : engM.validFinField K bound),
        out.1 ≤ bound →
        ∀ (a : Fin n → K),
          -- Soundness:
          (∀ br ∈ out.2,
            ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
              {hB'' : TowerWF M₀ br.2.1 F'' M''} {R'' : Subring F''} {φ'' : R'' →+* K},
              TowerSpec engM hK hB'' a R'' φ'' →
              (∀ v ∈ br.2.2.1, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
              ∃ (R_dst : Subring F_dst) (φ_dst : R_dst →+* K),
                TowerSpec engM hK hB_dst a R_dst φ_dst ∧
                (∀ anc ∈ ancestors,
                  ∀ {F_i : Type} [Field F_i] {M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i}
                    {hB_i : TowerWF M₀ anc.2.1 F_i M_i} {R_i : Subring F_i} {φ_i : R_i →+* K},
                    TowerSpec engM hK hB_i a R_i φ_i →
                    ∀ w ∈ anc.2.2, ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0) ∧
                (∀ {R_src : Subring F_src} {φ_src : R_src →+* K},
                  TowerSpec engM hK hB_src a R_src φ_src →
                  (∀ w ∈ ls, ∃ hw : M_src.toF w ∈ R_src, φ_src ⟨M_src.toF w, hw⟩ ≠ 0) ∧
                  ∃ (hp₁D_R : ∀ j, (M''.polyToF br.2.2.2.1).coeff j ∈ R'')
                    (hp₁_R : ∀ j, (M_src.polyToF p₁).coeff j ∈ R_src)
                    (hp₂D_R : ∀ j, (M''.polyToF br.2.2.2.2).coeff j ∈ R'')
                    (hp₂_R : ∀ j, (M_src.polyToF p₂).coeff j ∈ R_src),
                    let M_exp := if eng.charP == 0 then 0 else br.2.1.maxFrobPow
                    polyMapSubring φ'' (M''.polyToF br.2.2.2.1) hp₁D_R =
                      polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src) (M_src.polyToF p₁) hp₁_R ∧
                    polyMapSubring φ'' (M''.polyToF br.2.2.2.2) hp₂D_R =
                      polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src) (M_src.polyToF p₂) hp₂_R)) ∧
          -- Completeness:
          (s_dst.dim + 1 ≤ dimFuel →
            ∀ {R_dst : Subring F_dst} {φ_dst : R_dst →+* K}
              {R_src : Subring F_src} {φ_src : R_src →+* K},
              TowerSpec engM hK hB_dst a R_dst φ_dst →
              TowerDefinedAt engM hK B_dst a →
              TowerSpec engM hK hB_src a R_src φ_src →
              (∀ anc ∈ ancestors,
                ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i)
                  (hB_i : TowerWF M₀ anc.2.1 F_i M_i) (R_i : Subring F_i) (φ_i : R_i →+* K),
                  TowerSpec engM hK hB_i a R_i φ_i ∧
                  ∀ w ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a w ∧
                    ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0) →
              (∀ c ∈ p₁, ElemDefinedAt engM hK B_src a c) →
              (∀ c ∈ p₂, ElemDefinedAt engM hK B_src a c) →
              (∀ w ∈ ls, ElemDefinedAt engM hK B_src a w ∧ ∃ hw : M_src.toF w ∈ R_src, φ_src ⟨M_src.toF w, hw⟩ ≠ 0) →
              ∃ br ∈ out.2,
                ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F'')
                  (hB'' : TowerWF M₀ br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                  TowerSpec engM hK hB'' a R'' φ'' ∧
                  TowerDefinedAt engM hK br.2.1 a ∧
                  (∀ v ∈ br.2.2.1, ElemDefinedAt engM hK br.2.1 a v ∧ ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) ∧
                  (∀ c ∈ br.2.2.2.1, ElemDefinedAt engM hK br.2.1 a c) ∧
                  (∀ c ∈ br.2.2.2.2, ElemDefinedAt engM hK br.2.1 a c) ∧
                  ∃ (hp₁D_R : ∀ j, (M''.polyToF br.2.2.2.1).coeff j ∈ R'')
                    (hp₁_R : ∀ j, (M_src.polyToF p₁).coeff j ∈ R_src)
                    (hp₂D_R : ∀ j, (M''.polyToF br.2.2.2.2).coeff j ∈ R'')
                    (hp₂_R : ∀ j, (M_src.polyToF p₂).coeff j ∈ R_src),
                    let M_exp := if eng.charP == 0 then 0 else br.2.1.maxFrobPow
                    polyMapSubring φ'' (M''.polyToF br.2.2.2.1) hp₁D_R =
                      polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src) (M_src.polyToF p₁) hp₁_R ∧
                    polyMapSubring φ'' (M''.polyToF br.2.2.2.2) hp₂D_R =
                      polyMapSubring ((frobPowHom (engM.charP_K hK) M_exp).comp φ_src) (M_src.polyToF p₂) hp₂_R)) := by
  intro dimFuel
  induction dimFuel with
  | zero =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors _
      exact ⟨fun _ h => by simp [refineEval2Fuel] at h,
        fun K _ _ bound hK _ a => ⟨fun _ h => by simp [refineEval2Fuel] at h, fun hdim => by omega⟩⟩
  | succ dimFuel ih =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf
      let K_dst := B_dst.field eng.K₀
      let varsSrc := B_src.varsForSrc eng.K₀ eng.charP B_dst
      have hvarsSrc_v := varsForSrc_valid eng.charP B_src hB_dst
      cases he1 : evalPolyInTower eng.K₀ B_dst varsSrc p₁ with
      | none =>
          have hout : refineEval2Fuel eng recBase B_src p₁ p₂ ls (dimFuel + 1) B_dst ancestors = (1, []) := by
            unfold refineEval2Fuel; dsimp only; rw [he1]
          dsimp only; rw [hout]
          refine ⟨fun _ h => by simp at h, fun K _ _ bound hK _ a => ⟨fun _ h => by simp at h, ?_⟩⟩
          intro _ R_dst φ_dst R_src φ_src hsp_dst _ hsp_src _ hp₁_def _ _
          obtain ⟨hlen_s, hvars_s⟩ := varsForSrc_spec B_src hsp_dst
          obtain ⟨p₁D, d1, h1', _⟩ := evalPolyInTower_complete hsp_dst _ (fun h0 => by simp [h0]) hsp_src
            varsSrc hlen_s hvars_s p₁ hp₁_v hp₁_def
          rw [he1] at h1'; cases h1'
      | some ev1 =>
        rcases ev1 with ⟨p₁D, d1⟩
        cases he2 : evalPolyInTower eng.K₀ B_dst varsSrc p₂ with
        | none =>
            have hout : refineEval2Fuel eng recBase B_src p₁ p₂ ls (dimFuel + 1) B_dst ancestors = (1, []) := by
              unfold refineEval2Fuel; dsimp only; rw [he1, he2]
            dsimp only; rw [hout]
            refine ⟨fun _ h => by simp at h, fun K _ _ bound hK _ a => ⟨fun _ h => by simp at h, ?_⟩⟩
            intro _ R_dst φ_dst R_src φ_src hsp_dst _ hsp_src _ _ hp₂_def _
            obtain ⟨hlen_s, hvars_s⟩ := varsForSrc_spec B_src hsp_dst
            obtain ⟨p₂D, d2, h2', _⟩ := evalPolyInTower_complete hsp_dst _ (fun h0 => by simp [h0]) hsp_src
              varsSrc hlen_s hvars_s p₂ hp₂_v hp₂_def
            rw [he2] at h2'; cases h2'
        | some ev2 =>
          rcases ev2 with ⟨p₂D, d2⟩
          cases he3 : evalListInTower eng.K₀ B_dst varsSrc ls with
          | none =>
              have hout : refineEval2Fuel eng recBase B_src p₁ p₂ ls (dimFuel + 1) B_dst ancestors = (1, []) := by
                unfold refineEval2Fuel; dsimp only; rw [he1, he2, he3]
              dsimp only; rw [hout]
              refine ⟨fun _ h => by simp at h, fun K _ _ bound hK _ a => ⟨fun _ h => by simp at h, ?_⟩⟩
              intro _ R_dst φ_dst R_src φ_src hsp_dst _ hsp_src _ _ _ hls_ok
              obtain ⟨hlen_s, hvars_s⟩ := varsForSrc_spec B_src hsp_dst
              obtain ⟨lsD, d3, h3', _⟩ := evalListInTower_complete hsp_dst _ (fun h0 => by simp [h0]) hsp_src
                varsSrc hlen_s hvars_s ls hls_v (fun w hw => (hls_ok w hw).1)
              rw [he3] at h3'; cases h3'
          | some ev3 =>
            rcases ev3 with ⟨lsD, d3⟩
            cases he4 : evalAncestorsNZ eng B_dst ancestors with
            | none =>
                have hout : refineEval2Fuel eng recBase B_src p₁ p₂ ls (dimFuel + 1) B_dst ancestors = (1, []) := by
                  unfold refineEval2Fuel; dsimp only; rw [he1, he2, he3, he4]
                dsimp only; rw [hout]
                refine ⟨fun _ h => by simp at h, fun K _ _ bound hK _ a => ⟨fun _ h => by simp at h, ?_⟩⟩
                intro _ R_dst φ_dst _ _ hsp_dst _ _ hanc_ok _ _ _
                have hanc_ok' : ∀ anc ∈ ancestors,
                    ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i)
                      (hB_i : TowerWF M₀ anc.2.1 F_i M_i) (R_i : Subring F_i) (φ_i : R_i →+* K),
                      TowerSpec engM hK hB_i a R_i φ_i ∧
                      ∀ w ∈ anc.2.2, M_i.valid w ∧ ElemDefinedAt engM hK anc.2.1 a w ∧
                        ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0 := by
                  intro anc hanc
                  obtain ⟨F_i, _, M_i, hB_i, R_i, φ_i, hsp_i, hnz_i⟩ := hanc_ok anc hanc
                  obtain ⟨F_i', _, M_i', hB_i', hnz_v⟩ := hanc_wf anc hanc
                  obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_i hB_i'
                  exact ⟨F_i, inferInstance, M_i, hB_i, R_i, φ_i, hsp_i, fun w hw => ⟨hnz_v w hw, hnz_i w hw⟩⟩
                obtain ⟨ancD, d4, h4', _⟩ := evalAncestorsNZ_complete hsp_dst hanc_ok'
                rw [he4] at h4'; cases h4'
            | some ev4 =>
              rcases ev4 with ⟨ancD, d4⟩
              have hp1_wf := evalPolyInTower_valid_wf hB_dst hB_src hvarsSrc_v hp₁_v he1
              have hp2_wf := evalPolyInTower_valid_wf hB_dst hB_src hvarsSrc_v hp₂_v he2
              have hp3_wf := evalListInTower_valid_wf hB_dst hB_src hvarsSrc_v hls_v he3
              have hp4_wf := evalAncestorsNZ_valid_wf hB_dst hanc_wf he4
              have hlen1 : p₁D.length = p₁.length := by
                have haux : ∀ (q : Poly (s_src.Elem α₀)) {qD dq}, evalPolyInTower eng.K₀ B_dst varsSrc q = some (qD, dq) → qD.length = q.length := by
                  intro q; induction q with
                  | nil => intro qD dq h; dsimp only [evalPolyInTower] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩; rfl
                  | cons c cs ihq =>
                      intro qD dq h; dsimp only [evalPolyInTower] at h
                      cases h1 : evalInTower eng.K₀ B_dst varsSrc c with
                      | none => rw [h1] at h; cases h
                      | some a1 => cases h2 : evalPolyInTower eng.K₀ B_dst varsSrc cs with
                        | none => rw [h1, h2] at h; cases h
                        | some a2 => rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩; simp [ihq h2]
                exact haux p₁ he1
              have hlen2 : p₂D.length = p₂.length := by
                have haux : ∀ (q : Poly (s_src.Elem α₀)) {qD dq}, evalPolyInTower eng.K₀ B_dst varsSrc q = some (qD, dq) → qD.length = q.length := by
                  intro q; induction q with
                  | nil => intro qD dq h; dsimp only [evalPolyInTower] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩; rfl
                  | cons c cs ihq =>
                      intro qD dq h; dsimp only [evalPolyInTower] at h
                      cases h1 : evalInTower eng.K₀ B_dst varsSrc c with
                      | none => rw [h1] at h; cases h
                      | some a1 => cases h2 : evalPolyInTower eng.K₀ B_dst varsSrc cs with
                        | none => rw [h1, h2] at h; cases h
                        | some a2 => rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩; simp [ihq h2]
                exact haux p₂ he2
              by_cases hany0 : (lsD.any K_dst.isZero || ancD.any K_dst.isZero) = true
              · have hout : refineEval2Fuel eng recBase B_src p₁ p₂ ls (dimFuel + 1) B_dst ancestors = (1, []) := by
                  unfold refineEval2Fuel; dsimp only; rw [he1, he2, he3, he4]
                  have hcond : (lsD.any (B_dst.field eng.K₀).isZero || ancD.any (B_dst.field eng.K₀).isZero) = true := hany0
                  simp only [hcond, ↓reduceIte]
                dsimp only; rw [hout]
                refine ⟨fun _ h => by simp at h, fun K _ _ bound hK _ a => ⟨fun _ h => by simp at h, ?_⟩⟩
                intro _ R_dst φ_dst R_src φ_src hsp_dst _ hsp_src hanc_ok _ _ hls_ok
                exfalso
                have hcharK := engM.charP_K hK
                rcases Bool.or_eq_true_iff.mp hany0 with hls0 | hanc0
                · obtain ⟨x, hx_mem, hx_z⟩ := List.any_eq_true.mp hls0
                  obtain ⟨hlen_s, hvars_s⟩ := varsForSrc_spec B_src hsp_dst
                  obtain ⟨lsD', d3', h3', hlen3', _, _, hvals3'⟩ :=
                    evalListInTower_complete hsp_dst _ (fun h0 => by simp [h0]) hsp_src
                      varsSrc hlen_s hvars_s ls hls_v (fun w hw => (hls_ok w hw).1)
                  rcases Option.some.inj (he3.symm.trans h3') with ⟨rfl, rfl⟩
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_mem
                  obtain ⟨hx_R, hw_R, hval_eq⟩ := hvals3' j (hlen3'.symm ▸ hj) hj
                  have hx0 : M_dst.toF lsD[j] = 0 := (M_dst.isZero_iff (hp3_wf.1 _ hx_mem)).mp hx_z
                  have hw0 : φ_src ⟨M_src.toF (ls[j]'(hlen3'.symm ▸ hj)), hw_R⟩ = 0 := by
                    apply (frobPowK_eq_zero_iff hcharK _ _).mp
                    rw [← hval_eq, show (⟨M_dst.toF lsD[j], hx_R⟩ : R_dst) = 0 from Subtype.ext hx0, map_zero]
                  obtain ⟨_, hw_R', hw_ne⟩ := hls_ok _ (List.getElem_mem (hlen3'.symm ▸ hj))
                  exact hw_ne hw0
                · obtain ⟨x, hx_mem, hx_z⟩ := List.any_eq_true.mp hanc0
                  have hanc_ok' : ∀ anc ∈ ancestors,
                      ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i)
                        (hB_i : TowerWF M₀ anc.2.1 F_i M_i) (R_i : Subring F_i) (φ_i : R_i →+* K),
                        TowerSpec engM hK hB_i a R_i φ_i ∧
                        ∀ w ∈ anc.2.2, M_i.valid w ∧ ElemDefinedAt engM hK anc.2.1 a w ∧
                          ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0 := by
                    intro anc hanc
                    obtain ⟨F_i, _, M_i, hB_i, R_i, φ_i, hsp_i, hnz_i⟩ := hanc_ok anc hanc
                    obtain ⟨F_i', _, M_i', hB_i', hnz_v⟩ := hanc_wf anc hanc
                    obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_i hB_i'
                    exact ⟨F_i, inferInstance, M_i, hB_i, R_i, φ_i, hsp_i, fun w hw => ⟨hnz_v w hw, hnz_i w hw⟩⟩
                  obtain ⟨ancD', d4', h4', hancD_nz, _⟩ := evalAncestorsNZ_complete hsp_dst hanc_ok'
                  rcases Option.some.inj (he4.symm.trans h4') with ⟨rfl, rfl⟩
                  obtain ⟨hx_R, hx_ne⟩ := hancD_nz x hx_mem
                  have hx0 : M_dst.toF x = 0 := (M_dst.isZero_iff (hp4_wf.1 x hx_mem)).mp hx_z
                  exact hx_ne (by rw [show (⟨M_dst.toF x, hx_R⟩ : R_dst) = 0 from Subtype.ext hx0, map_zero])
              · -- Main case: `lsD` and `ancD` have no zero elements!
                have hany0_f : (lsD.any K_dst.isZero || ancD.any K_dst.isZero) = false := Bool.eq_false_iff.mpr hany0
                have hlsD_nz : ∀ x ∈ lsD, M_dst.valid x ∧ M_dst.toF x ≠ 0 := fun x hx =>
                  ⟨hp3_wf.1 x hx, fun h0 => hany0 (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨x, hx, (M_dst.isZero_iff (hp3_wf.1 x hx)).mpr h0⟩)))⟩
                have hancD_nz_v : ∀ x ∈ ancD, M_dst.valid x ∧ M_dst.toF x ≠ 0 := fun x hx =>
                  ⟨hp4_wf.1 x hx, fun h0 => hany0 (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨x, hx, (M_dst.isZero_iff (hp4_wf.1 x hx)).mpr h0⟩)))⟩
                set coreNZ := ancD ++ lsD ++ d1 ++ d2 ++ d3 ++ d4
                have hcore_v : ∀ v ∈ coreNZ, M_dst.valid v ∧ M_dst.toF v ≠ 0 := by
                  intro v hv; simp only [coreNZ, List.mem_append] at hv
                  rcases hv with ((((h | h) | h) | h) | h) | h
                  · exact hancD_nz_v v h
                  · exact hlsD_nz v h
                  · exact hp1_wf.2 v h
                  · exact hp2_wf.2 v h
                  · exact hp3_wf.2 v h
                  · exact hp4_wf.2 v h
                set allDens := (polyDenoms eng.K₀ B_dst p₁D ++ polyDenoms eng.K₀ B_dst p₂D ++
                  coreNZ.flatMap (elemDenoms eng.K₀ B_dst)).filter fun d => !K_dst.isZero d
                have hallDens_v : ∀ d ∈ allDens, M_dst.valid d ∧ M_dst.toF d ≠ 0 := by
                  intro d hd
                  have hd1 := (List.mem_filter.mp hd).1
                  simp only [List.mem_append, polyDenoms, List.mem_flatMap] at hd1
                  rcases hd1 with (⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩
                  · exact elemDenoms_valid hB_dst c (hp1_wf.1 c hc) d hd'
                  · exact elemDenoms_valid hB_dst c (hp2_wf.1 c hc) d hd'
                  · exact elemDenoms_valid hB_dst c (hcore_v c hc).1 d hd'
                set allNZ := allDens ++ coreNZ
                have hallNZ_v : ∀ v ∈ allNZ, M_dst.valid v ∧ M_dst.toF v ≠ 0 := fun v hv =>
                  (List.mem_append.mp hv).elim (hallDens_v v) (hcore_v v)
                set hMain := max (max (towerHeight eng.elemHeight B_dst) (listHeightTower eng.elemHeight allNZ))
                  (max (max (polyHeightTower eng.elemHeight p₁D) (polyHeightTower eng.elemHeight p₂D))
                       (max (max (polyHeightTower eng.elemHeight p₁) (polyHeightTower eng.elemHeight p₂))
                            (max (listHeightTower eng.elemHeight ls) (ancestorsHeight eng.elemHeight ancestors))))
                set mainBr : Σ s'' : TowerShape n, BaseTower α₀ s'' ×
                    List (s''.Elem α₀) × Poly (s''.Elem α₀) × Poly (s''.Elem α₀) :=
                  ⟨s_dst, B_dst, allNZ, p₁D, p₂D⟩
                set badPair := concatWithH <|
                  allDens.map fun d =>
                    let recD := recBase B_dst d
                    let sub := concatWithH <|
                      recD.2.map fun ⟨s'', B'', nz''⟩ =>
                        refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors)
                    (max recD.1 sub.1, sub.2)
                have hout : refineEval2Fuel eng recBase B_src p₁ p₂ ls (dimFuel + 1) B_dst ancestors =
                    (max hMain badPair.1, mainBr :: badPair.2) := by
                  unfold refineEval2Fuel; dsimp only; rw [he1, he2, he3, he4]
                  have hcond : (lsD.any (B_dst.field eng.K₀).isZero || ancD.any (B_dst.field eng.K₀).isZero) = false := hany0_f
                  simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rfl
                dsimp only; rw [hout]
                refine ⟨?_, ?_⟩
                · -- PART 1 (WF & dim):
                  intro br hbr
                  rcases List.mem_cons.mp hbr with rfl | hbad
                  · exact ⟨le_refl _, hlen1, hlen2, F_dst, inferInstance, M_dst, hB_dst, hallNZ_v, hp1_wf.1, hp2_wf.1⟩
                  · obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbad
                    obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
                    have hd_ok := hallDens_v d hd_mem
                    have hrecD := hrec B_dst hB_dst d hd_ok.1
                    obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                    obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
                    obtain ⟨hdim_le, _, F'', _, M'', hB''_wf, hnz''_v⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
                    have hanc_wf' : AncestorsWF M₀ (⟨s'', B'', nz''⟩ :: ancestors) := by
                      intro anc hanc
                      rcases List.mem_cons.mp hanc with rfl | hanc'
                      · exact ⟨F'', inferInstance, M'', hB''_wf, fun w hw => (hnz''_v w hw).1⟩
                      · exact hanc_wf anc hanc'
                    have hih := (ih B'' hB''_wf (⟨s'', B'', nz''⟩ :: ancestors) hanc_wf').1 br hbr_q
                    exact ⟨le_trans hih.1 hdim_le, hih.2⟩
                · -- PART 2 (Soundness & Completeness):
                  intro K _ _ bound hK hbound a
                  have hcharK := engM.charP_K hK
                  have hhMain_le : hMain ≤ bound := le_trans (le_max_left _ _) hbound
                  have hbad_le : badPair.1 ≤ bound := le_trans (le_max_right _ _) hbound
                  have hallNZ_h_le : ∀ v ∈ allNZ, elemHeightTower eng.elemHeight v ≤ bound := fun v hv =>
                    le_trans (listHeightTower_spec hv) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhMain_le))
                  have hp₁D_h_le : ∀ c ∈ p₁D, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                    le_trans (polyHeightTower_spec hc) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hhMain_le)))
                  have hp₂D_h_le : ∀ c ∈ p₂D, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                    le_trans (polyHeightTower_spec hc) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hhMain_le)))
                  have hp₁_h_le : ∀ c ∈ p₁, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                    le_trans (polyHeightTower_spec hc) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhMain_le))))
                  have hp₂_h_le : ∀ c ∈ p₂, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                    le_trans (polyHeightTower_spec hc) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhMain_le))))
                  have hls_h_le : ∀ w ∈ ls, elemHeightTower eng.elemHeight w ≤ bound := fun w hw =>
                    le_trans (listHeightTower_spec hw) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhMain_le))))
                  have hanc_h_le : ancestorsHeight eng.elemHeight ancestors ≤ bound :=
                    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhMain_le)))
                  refine ⟨?_, ?_⟩
                  · -- SOUNDNESS:
                    intro br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
                    rcases List.mem_cons.mp hbr with rfl | hbad
                    · obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' hB_dst
                      have hnz_core : ∀ x ∈ coreNZ, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz'' x (List.mem_append_right _ hx)
                      have hnz_ancD : ∀ x ∈ ancD, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz_core x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))))
                      have hnz_lsD : ∀ x ∈ lsD, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz_core x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))))
                      have hnz_d1 : ∀ x ∈ d1, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz_core x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
                      have hnz_d2 : ∀ x ∈ d2, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz_core x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
                      have hnz_d3 : ∀ x ∈ d3, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz_core x (List.mem_append_left _ (List.mem_append_right _ hx))
                      have hnz_d4 : ∀ x ∈ d4, ∃ hx : M''.toF x ∈ R'', φ'' ⟨M''.toF x, hx⟩ ≠ 0 :=
                        fun x hx => hnz_core x (List.mem_append_right _ hx)
                      refine ⟨R'', φ'', hsp'', ?_, ?_⟩
                      · intro anc hanc F_i _ M_i hB_i R_i φ_i hsp_i w hw
                        exact evalAncestorsNZ_sound hsp'' hanc_wf hanc_h_le he4
                          hnz_ancD hnz_d4 anc hanc hsp_i w hw
                      · intro R_src φ_src hsp_src
                        obtain ⟨hlen_s, hvars_s⟩ := varsForSrc_spec B_src hsp''
                        have hM0 : eng.charP = 0 → (if eng.charP == 0 then 0 else B_dst.maxFrobPow) = 0 := fun h0 => by simp [h0]
                        have hdef_ls := evalListInTower_elemDefinedAt hsp'' _ hM0 hsp_src hlen_s hvars_s
                          hls_v hls_h_le he3 hnz_d3
                        have hsd_ls := evalListInTower_sound hsp'' _ hM0 hsp_src hlen_s hvars_s ls hls_v lsD d3 he3
                        have hvals_ls := hsd_ls.2.2.2 hnz_d3 hdef_ls
                        have hdef_p1 := evalPolyInTower_elemDefinedAt hsp'' _ hM0 hsp_src hlen_s hvars_s
                          hp₁_v hp₁_h_le he1 hnz_d1
                        have hdef_p2 := evalPolyInTower_elemDefinedAt hsp'' _ hM0 hsp_src hlen_s hvars_s
                          hp₂_v hp₂_h_le he2 hnz_d2
                        have hsd_p1 := evalPolyInTower_sound hsp'' _ hM0 hsp_src hlen_s hvars_s p₁ hp₁_v p₁D d1 he1
                        have hsd_p2 := evalPolyInTower_sound hsp'' _ hM0 hsp_src hlen_s hvars_s p₂ hp₂_v p₂D d2 he2
                        obtain ⟨hp1D_R, hp1_R, hp1_eq⟩ := hsd_p1.2.2.2 hnz_d1 hdef_p1
                        obtain ⟨hp2D_R, hp2_R, hp2_eq⟩ := hsd_p2.2.2.2 hnz_d2 hdef_p2
                        refine ⟨fun w hw => ?_, hp1D_R, hp1_R, hp2D_R, hp2_R, hp1_eq, hp2_eq⟩
                        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
                        obtain ⟨hx_R, hw_R, hval_eq⟩ := hvals_ls j hj
                        obtain ⟨hx_R', hx_ne⟩ := hnz_lsD _ (List.getElem_mem (hsd_ls.2.2.1.symm ▸ hj))
                        refine ⟨hw_R, fun hw0 => hx_ne ?_⟩
                        rw [show (⟨M''.toF (lsD[j]'(hsd_ls.2.2.1.symm ▸ hj)), hx_R'⟩ : R'') = ⟨_, hx_R⟩ from rfl,
                          hval_eq, hw0, (frobPowK_eq_zero_iff hcharK _ 0).mpr rfl]
                    · -- Bad branch:
                      obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbad
                      obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
                      have hp_le : (max (recBase B_dst d).1 _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hbad_le
                      have hrecD_le : (recBase B_dst d).1 ≤ bound := le_trans (le_max_left _ _) hp_le
                      have hsub_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
                      have hd_ok := hallDens_v d hd_mem
                      have hrecD := hrec B_dst hB_dst d hd_ok.1
                      obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                      obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
                      have hq_le : (refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors)).1 ≤ bound :=
                        le_trans (concatWithH_le hq_mem) hsub_le
                      obtain ⟨_, _, F_b, _, M_b, hB_b, hnz_b⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
                      have hanc_wf' : AncestorsWF M₀ (⟨s'', B'', nz''⟩ :: ancestors) := by
                        intro anc hanc
                        rcases List.mem_cons.mp hanc with rfl | hanc'
                        · exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b w hw).1⟩
                        · exact hanc_wf anc hanc'
                      have hih := (ih B'' hB_b (⟨s'', B'', nz''⟩ :: ancestors) hanc_wf').2 K bound hK hq_le a
                      obtain ⟨R_b, φ_b, hsp_b, hanc_ok', hsrc_ok⟩ := hih.1 br hbr_q hsp'' hnz''
                      have hnz_b_ok : ∀ v ∈ nz'', ∃ hv : M_b.toF v ∈ R_b, φ_b ⟨M_b.toF v, hv⟩ ≠ 0 :=
                        hanc_ok' ⟨s'', B'', nz''⟩ List.mem_cons_self hsp_b
                      obtain ⟨R_dst, φ_dst, hsp_dst, _⟩ := (hrecD.2 K bound hK hrecD_le a).1 ⟨s'', B'', nz''⟩ hB''_mem hsp_b hnz_b_ok
                      exact ⟨R_dst, φ_dst, hsp_dst,
                        fun anc hanc => hanc_ok' anc (List.mem_cons_of_mem _ hanc), hsrc_ok⟩
                  · -- COMPLETENESS:
                    intro hdim_fuel R_dst φ_dst R_src φ_src hsp_dst htdef_dst hsp_src hanc_ok hp₁_def hp₂_def hls_ok
                    by_cases hbad_exists : ∃ d ∈ allDens, ElemDefinedAt engM hK B_dst a d ∧
                        ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ = 0
                    · -- Case A: some `d ∈ allDens` is defined and vanishes at `a`!
                      obtain ⟨d, hd_mem, hd_def, hd_zero⟩ := hbad_exists
                      have hd_ok := hallDens_v d hd_mem
                      have hrecD := hrec B_dst hB_dst d hd_ok.1
                      have hp_mem : (max (recBase B_dst d).1
                          (concatWithH ((recBase B_dst d).2.map fun ⟨s'', B'', nz''⟩ =>
                            refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors))).1,
                          (concatWithH ((recBase B_dst d).2.map fun ⟨s'', B'', nz''⟩ =>
                            refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors))).2) ∈
                          allDens.map (fun d =>
                            let recD := recBase B_dst d
                            let sub := concatWithH <| recD.2.map fun ⟨s'', B'', nz''⟩ =>
                              refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors)
                            (max recD.1 sub.1, sub.2)) :=
                        List.mem_map.mpr ⟨d, hd_mem, rfl⟩
                      have hp_le : (max (recBase B_dst d).1 _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hbad_le
                      have hrecD_le : (recBase B_dst d).1 ≤ bound := le_trans (le_max_left _ _) hp_le
                      have hsub_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
                      obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, F_b, _, M_b, hB_b, R_b, φ_b, hsp_b, htdef_b, hnz_b_ok⟩ :=
                        (hrecD.2 K bound hK hrecD_le a).2 hsp_dst htdef_dst hd_def hd_zero
                      obtain ⟨_, hdim_lt, F_b', _, M_b', hB_b', hnz_b_v⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
                      obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_b hB_b'
                      have hdim_lt' : s''.dim < s_dst.dim := hdim_lt hd_ok.2
                      have hq_mem : refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors) ∈
                          (recBase B_dst d).2.map (fun ⟨s'', B'', nz''⟩ =>
                            refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors)) :=
                        List.mem_map.mpr ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩
                      have hq_le : (refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B'' (⟨s'', B'', nz''⟩ :: ancestors)).1 ≤ bound :=
                        le_trans (concatWithH_le hq_mem) hsub_le
                      have hanc_wf' : AncestorsWF M₀ (⟨s'', B'', nz''⟩ :: ancestors) := by
                        intro anc hanc
                        rcases List.mem_cons.mp hanc with rfl | hanc'
                        · exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b_v w hw).1⟩
                        · exact hanc_wf anc hanc'
                      have hanc_ok' : ∀ anc ∈ (⟨s'', B'', nz''⟩ :: ancestors),
                          ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i)
                            (hB_i : TowerWF M₀ anc.2.1 F_i M_i) (R_i : Subring F_i) (φ_i : R_i →+* K),
                            TowerSpec engM hK hB_i a R_i φ_i ∧
                            ∀ w ∈ anc.2.2, ElemDefinedAt engM hK anc.2.1 a w ∧
                              ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0 := by
                        intro anc hanc
                        rcases List.mem_cons.mp hanc with rfl | hanc'
                        · exact ⟨F_b, inferInstance, M_b, hB_b, R_b, φ_b, hsp_b, hnz_b_ok⟩
                        · exact hanc_ok anc hanc'
                      have hih := (ih B'' hB_b (⟨s'', B'', nz''⟩ :: ancestors) hanc_wf').2 K bound hK hq_le a
                      obtain ⟨br, hbr_mem, rest⟩ := hih.2 (by omega) hsp_b htdef_b hsp_src hanc_ok' hp₁_def hp₂_def hls_ok
                      refine ⟨br, List.mem_cons_of_mem _ ?_, rest⟩
                      exact concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, hbr_mem⟩⟩
                    · -- Case B: no `d ∈ allDens` is defined and vanishes at `a` → take `mainBr`!
                      push_neg at hbad_exists
                      have hno_denom_zero : ∀ (x : s_dst.Elem α₀), M_dst.valid x →
                          elemHeightTower eng.elemHeight x ≤ bound →
                          (∀ d ∈ elemDenoms eng.K₀ B_dst x, d ∈ allDens) →
                          ElemDefinedAt engM hK B_dst a x := by
                        intro x hx_v hx_h hsub
                        rcases elemDefinedAt_or_exists_denom_zero hsp_dst x hx_v hx_h with hdef | ⟨d, hd_mem, hd_def, hd_R, hd_z⟩
                        · exact hdef
                        · exfalso; exact hbad_exists d (hsub d hd_mem) hd_def hd_R hd_z
                      have hp₁D_def : ∀ c ∈ p₁D, ElemDefinedAt engM hK B_dst a c := fun c hc =>
                        hno_denom_zero c (hp1_wf.1 c hc) (hp₁D_h_le c hc) fun d hd => by
                          have hd_v := elemDenoms_valid hB_dst c (hp1_wf.1 c hc) d hd
                          refine List.mem_filter.mpr ⟨?_, by rw [Bool.eq_false_iff.mpr ((M_dst.isZero_iff hd_v.1).not.mpr hd_v.2)]; rfl⟩
                          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩))
                      have hp₂D_def : ∀ c ∈ p₂D, ElemDefinedAt engM hK B_dst a c := fun c hc =>
                        hno_denom_zero c (hp2_wf.1 c hc) (hp₂D_h_le c hc) fun d hd => by
                          have hd_v := elemDenoms_valid hB_dst c (hp2_wf.1 c hc) d hd
                          refine List.mem_filter.mpr ⟨?_, by rw [Bool.eq_false_iff.mpr ((M_dst.isZero_iff hd_v.1).not.mpr hd_v.2)]; rfl⟩
                          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩))
                      have hcore_def : ∀ v ∈ coreNZ, ElemDefinedAt engM hK B_dst a v := fun v hv =>
                        hno_denom_zero v (hcore_v v hv).1 (hallNZ_h_le v (List.mem_append_right _ hv)) fun d hd => by
                          have hd_v := elemDenoms_valid hB_dst v (hcore_v v hv).1 d hd
                          refine List.mem_filter.mpr ⟨?_, by rw [Bool.eq_false_iff.mpr ((M_dst.isZero_iff hd_v.1).not.mpr hd_v.2)]; rfl⟩
                          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hd⟩)
                      have hallDens_ok : ∀ d ∈ allDens, ElemDefinedAt engM hK B_dst a d ∧
                          ∃ hd : M_dst.toF d ∈ R_dst, φ_dst ⟨M_dst.toF d, hd⟩ ≠ 0 := by
                        intro d hd
                        have hd1 := (List.mem_filter.mp hd).1
                        simp only [List.mem_append, polyDenoms, List.mem_flatMap] at hd1
                        rcases hd1 with (⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩
                        · exact elemDenoms_of_elemDefinedAt hsp_dst c (hp1_wf.1 c hc) (hp₁D_def c hc) d hd'
                        · exact elemDenoms_of_elemDefinedAt hsp_dst c (hp2_wf.1 c hc) (hp₂D_def c hc) d hd'
                        · exact elemDenoms_of_elemDefinedAt hsp_dst c (hcore_v c hc).1 (hcore_def c hc) d hd'
                      -- Now get nonzero specialization of `coreNZ` and `polyMapSubring` equalities via `_complete`:
                      obtain ⟨hlen_s, hvars_s⟩ := varsForSrc_spec B_src hsp_dst
                      have hM0 : eng.charP = 0 → (if eng.charP == 0 then 0 else B_dst.maxFrobPow) = 0 := fun h0 => by simp [h0]
                      obtain ⟨p₁D', d1', h1', _, hd1_nz, hp₁D_R, hp₁_R, hp₁_eq⟩ :=
                        evalPolyInTower_complete hsp_dst _ hM0 hsp_src varsSrc hlen_s hvars_s p₁ hp₁_v hp₁_def
                      rcases Option.some.inj (he1.symm.trans h1') with ⟨rfl, rfl⟩
                      obtain ⟨p₂D', d2', h2', _, hd2_nz, hp₂D_R, hp₂_R, hp₂_eq⟩ :=
                        evalPolyInTower_complete hsp_dst _ hM0 hsp_src varsSrc hlen_s hvars_s p₂ hp₂_v hp₂_def
                      rcases Option.some.inj (he2.symm.trans h2') with ⟨rfl, rfl⟩
                      obtain ⟨lsD', d3', h3', hlen3', _, hd3_nz, hvals3⟩ :=
                        evalListInTower_complete hsp_dst _ hM0 hsp_src varsSrc hlen_s hvars_s ls hls_v (fun w hw => (hls_ok w hw).1)
                      rcases Option.some.inj (he3.symm.trans h3') with ⟨rfl, rfl⟩
                      have hanc_ok' : ∀ anc ∈ ancestors,
                          ∃ (F_i : Type) (_ : Field F_i) (M_i : CompFieldModel (anc.2.1.field eng.K₀) F_i)
                            (hB_i : TowerWF M₀ anc.2.1 F_i M_i) (R_i : Subring F_i) (φ_i : R_i →+* K),
                            TowerSpec engM hK hB_i a R_i φ_i ∧
                            ∀ w ∈ anc.2.2, M_i.valid w ∧ ElemDefinedAt engM hK anc.2.1 a w ∧
                              ∃ hw : M_i.toF w ∈ R_i, φ_i ⟨M_i.toF w, hw⟩ ≠ 0 := by
                        intro anc hanc
                        obtain ⟨F_i, _, M_i, hB_i, R_i, φ_i, hsp_i, hnz_i⟩ := hanc_ok anc hanc
                        obtain ⟨F_i', _, M_i', hB_i', hnz_v⟩ := hanc_wf anc hanc
                        obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_i hB_i'
                        exact ⟨F_i, inferInstance, M_i, hB_i, R_i, φ_i, hsp_i, fun w hw => ⟨hnz_v w hw, hnz_i w hw⟩⟩
                      obtain ⟨ancD', d4', h4', hancD_nz, hd4_nz⟩ := evalAncestorsNZ_complete hsp_dst hanc_ok'
                      rcases Option.some.inj (he4.symm.trans h4') with ⟨rfl, rfl⟩
                      have hlsD_ok : ∀ x ∈ lsD, ∃ hx : M_dst.toF x ∈ R_dst, φ_dst ⟨M_dst.toF x, hx⟩ ≠ 0 := by
                        intro x hx
                        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                        obtain ⟨hx_R, hw_R, hval_eq⟩ := hvals3 j (hlen3'.symm ▸ hj) hj
                        obtain ⟨_, hw_R', hw_ne⟩ := hls_ok _ (List.getElem_mem (hlen3'.symm ▸ hj))
                        refine ⟨hx_R, fun hx0 => hw_ne ?_⟩
                        exact (frobPowK_eq_zero_iff hcharK _ _).mp (hval_eq.symm.trans hx0)
                      refine ⟨mainBr, List.mem_cons_self, F_dst, inferInstance, M_dst, hB_dst, R_dst, φ_dst, hsp_dst, htdef_dst, ?_, hp₁D_def, hp₂D_def,
                        hp₁D_R, hp₁_R, hp₂D_R, hp₂_R, hp₁_eq, hp₂_eq⟩
                      intro v hv
                      rcases List.mem_append.mp hv with hv1 | hv2
                      · exact hallDens_ok v hv1
                      · refine ⟨hcore_def v hv2, ?_⟩
                        simp only [coreNZ, List.mem_append] at hv2
                        rcases hv2 with ((((h | h) | h) | h) | h) | h
                        · exact hancD_nz v h
                        · exact hlsD_ok v h
                        · exact (hd1_nz v h).2
                        · exact (hd2_nz v h).2
                        · exact (hd3_nz v h).2
                        · exact hd4_nz v h

/-! ## Section 3: Helper Lemmas and `restrictFreePolyZero_spec` -/

lemma BaseTower.const_toF_zero {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀} :
    ∀ {n : ℕ} {s : TowerShape n} {B : BaseTower α₀ s} {F : Type} [Field F]
      {M : CompFieldModel (B.field K₀) F}, TowerWF M₀ B F M →
      ∀ c, M₀.valid c → M₀.toF c = 0 → M.toF (B.const K₀ c) = 0 := by
  intro n s B F _ M hB
  induction hB with
  | base => intro c _ h0; exact h0
  | @free k' s' B' F' _ M' hB' ih =>
      intro c hc h0
      have hspec := (rfC_spec M' (BaseTower.const_valid hB' c hc)).2
      dsimp only [BaseTower.const, BaseTower.liftFree]
      change (ratFuncModel M').toF (rfC (B'.field K₀) (B'.const K₀ c)) = 0
      rw [hspec, ih c hc h0, map_zero, map_zero]
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred _ fpow ih =>
      intro c hc h0
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      dsimp only [BaseTower.const, BaseTower.liftAlg]
      change AdjoinRoot.mk (M'.polyToF g) (M'.polyToF (polyC (B'.field K₀) (B'.const K₀ c))) = 0
      rw [M'.polyToF_C (BaseTower.const_valid hB' c hc), ih c hc h0, map_zero, map_zero]

private lemma polyEval_toF_zero {α : Type} {K_c : CompField α} {F : Type*} [Field F]
    (M : CompFieldModel K_c F) :
    ∀ {p : Poly α} {x : α}, M.PolyValid p → M.valid x →
      (∀ c ∈ p, M.toF c = 0) → M.toF (polyEval K_c p x) = 0
  | [], _, _, _, _ => M.toF_zero
  | c :: cs, x, hp, hx, h0 => by
      change M.toF (K_c.add c (K_c.mul x (polyEval K_c cs x))) = 0
      have hcv := hp c List.mem_cons_self
      have hcsv : M.PolyValid cs := fun y hy => hp y (List.mem_cons_of_mem c hy)
      have hrec := polyEval_toF_zero M hcsv hx (fun y hy => h0 y (List.mem_cons_of_mem c hy))
      rw [M.toF_add hcv (M.valid_mul hx (polyEval_valid M hcsv hx)),
        M.toF_mul hx (polyEval_valid M hcsv hx), h0 c List.mem_cons_self, hrec, mul_zero, add_zero]

lemma evalInTower_toF_zero {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst) :
    ∀ {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
      {M_src : CompFieldModel (B_src.field K₀) F_src} (_hB_src : TowerWF M₀ B_src F_src M_src)
      (vars : List (s_dst.Elem α₀)), (∀ v ∈ vars, M_dst.valid v) →
      ∀ (e : s_src.Elem α₀), M_src.valid e → M_src.toF e = 0 →
        ∀ res dens, evalInTower K₀ B_dst vars e = some (res, dens) → M_dst.toF res = 0 := by
  intro k s_src B_src F_src _ M_src hB_src
  induction hB_src with
  | base =>
      intro vars _ e he h0 res dens heq
      dsimp only [evalInTower] at heq
      rcases Option.some.inj heq with ⟨rfl, rfl⟩
      exact BaseTower.const_toF_zero hB_dst e he h0
  | @free k' s' B' F' _ M' hB' ih =>
      intro vars hvars e he h0 res dens heq
      cases vars with
      | nil => dsimp only [evalInTower] at heq; cases heq
      | cons v₀ vs =>
          have hv₀ : M_dst.valid v₀ := hvars v₀ List.mem_cons_self
          have hvs : ∀ v ∈ vs, M_dst.valid v := fun v hv => hvars v (List.mem_cons_of_mem v₀ hv)
          have hnum0 : M'.polyToF e.num = 0 := by
            have hrf0 : polyToRF F' (M'.polyToF e.num) / polyToRF F' (M'.polyToF e.den) = 0 := h0
            have hden_rf_nz : polyToRF F' (M'.polyToF e.den) ≠ 0 := fun hd0 =>
              he.2.2 (RatFunc.algebraMap_injective F' (by simpa [polyToRF] using hd0))
            have hn_rf0 : polyToRF F' (M'.polyToF e.num) = 0 := (div_eq_zero_iff.mp hrf0).resolve_right hden_rf_nz
            exact RatFunc.algebraMap_injective F' (by simpa [polyToRF] using hn_rf0)
          have hnum_all0 : ∀ c ∈ e.num, M'.toF c = 0 := by
            intro c hc
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
            have hj0 := congr_arg (fun p : Polynomial F' => p.coeff j) hnum0
            rwa [M'.polyToF_coeff, List.getElem?_eq_getElem hj, Polynomial.coeff_zero] at hj0
          have hmap0 : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) → (∀ c ∈ l, M'.toF c = 0) →
              ∀ cs ds, mapOptWithDens (evalInTower K₀ B_dst vs) l = some (cs, ds) →
                (∀ c ∈ cs, M_dst.valid c) ∧ ∀ c ∈ cs, M_dst.toF c = 0 := by
            intro l; induction l with
            | nil =>
                intro _ _ cs ds h; dsimp only [mapOptWithDens] at h
                rcases Option.some.inj h with ⟨rfl, rfl⟩
                exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
            | cons c rest ihr =>
                intro hl_v hl_0 cs ds h; dsimp only [mapOptWithDens] at h
                cases h1 : evalInTower K₀ B_dst vs c with
                | none => rw [h1] at h; cases h
                | some p1 =>
                    cases h2 : mapOptWithDens (evalInTower K₀ B_dst vs) rest with
                    | none => rw [h1, h2] at h; cases h
                    | some p2 =>
                        rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
                        have ha_v := (evalInTower_valid_wf hB_dst hB' vs hvs c (hl_v c List.mem_cons_self) p1.1 p1.2 h1).1
                        have ha_0 := ih vs hvs c (hl_v c List.mem_cons_self) (hl_0 c List.mem_cons_self) p1.1 p1.2 h1
                        have hb := ihr (fun x hx => hl_v x (List.mem_cons_of_mem c hx))
                          (fun x hx => hl_0 x (List.mem_cons_of_mem c hx)) p2.1 p2.2 h2
                        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha_v) (hb.1 x),
                          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha_0) (hb.2 x)⟩
          dsimp only [evalInTower] at heq
          cases h1 : mapOptWithDens (evalInTower K₀ B_dst vs) e.num with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
              rcases p1 with ⟨numD, d1⟩
              cases h2 : mapOptWithDens (evalInTower K₀ B_dst vs) e.den with
              | none => rw [h1, h2] at heq; cases heq
              | some p2 =>
                  rcases p2 with ⟨denD, d2⟩
                  rw [h1, h2] at heq; dsimp only at heq
                  split_ifs at heq with hdv0
                  rcases Option.some.inj heq with ⟨rfl, rfl⟩
                  have hnumD := hmap0 e.num he.1 hnum_all0 numD d1 h1
                  have hdenD_v := (evalListInTower_valid_wf hB_dst hB' hvs he.2.1
                    (by rw [evalListInTower_eq_mapOptWithDens]; exact h2)).1
                  have hnv_v := polyEval_valid M_dst hnumD.1 hv₀
                  have hdv_v := polyEval_valid M_dst hdenD_v hv₀
                  rw [M_dst.toF_mul hnv_v (M_dst.valid_inv hdv_v),
                    polyEval_toF_zero M_dst hnumD.1 hv₀ hnumD.2, zero_mul]
  | @alg k' s' B' F' _ M' hB' g hg_v hg_mon hg_irred _ fpow ih =>
      intro vars hvars e he h0 res dens heq
      have : Fact (Irreducible (M'.polyToF g)) := ⟨hg_irred⟩
      cases vars with
      | nil => dsimp only [evalInTower] at heq; cases heq
      | cons v₀ vs =>
          have hv₀ : M_dst.valid v₀ := hvars v₀ List.mem_cons_self
          have hvs : ∀ v ∈ vs, M_dst.valid v := fun v hv => hvars v (List.mem_cons_of_mem v₀ hv)
          have he0 : M'.polyToF e = 0 := by
            rcases he.2 with hzero | hlt
            · exact hzero
            · by_contra hne
              have hdvd : M'.polyToF g ∣ M'.polyToF e := by
                have hmk : AdjoinRoot.mk (M'.polyToF g) (M'.polyToF e) = 0 := h0
                exact AdjoinRoot.mk_eq_zero.mp hmk
              have hle := Polynomial.natDegree_le_of_dvd hdvd hne
              omega
          let eL : List (s'.Elem α₀) := e
          have he_all0 : ∀ c ∈ eL, M'.toF c = 0 := by
            intro c hc
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
            have hj0 : (M'.polyToF eL).coeff j = 0 := by
              simpa [eL] using congr_arg (fun p : Polynomial F' => p.coeff j) he0
            rwa [M'.polyToF_coeff, List.getElem?_eq_getElem hj] at hj0
          have hmap0 : ∀ (l : List (s'.Elem α₀)), (∀ c ∈ l, M'.valid c) → (∀ c ∈ l, M'.toF c = 0) →
              ∀ cs ds, mapOptWithDens (evalInTower K₀ B_dst vs) l = some (cs, ds) →
                (∀ c ∈ cs, M_dst.valid c) ∧ ∀ c ∈ cs, M_dst.toF c = 0 := by
            intro l; induction l with
            | nil =>
                intro _ _ cs ds h; dsimp only [mapOptWithDens] at h
                rcases Option.some.inj h with ⟨rfl, rfl⟩
                exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
            | cons c rest ihr =>
                intro hl_v hl_0 cs ds h; dsimp only [mapOptWithDens] at h
                cases h1 : evalInTower K₀ B_dst vs c with
                | none => rw [h1] at h; cases h
                | some p1 =>
                    cases h2 : mapOptWithDens (evalInTower K₀ B_dst vs) rest with
                    | none => rw [h1, h2] at h; cases h
                    | some p2 =>
                        rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
                        have ha_v := (evalInTower_valid_wf hB_dst hB' vs hvs c (hl_v c List.mem_cons_self) p1.1 p1.2 h1).1
                        have ha_0 := ih vs hvs c (hl_v c List.mem_cons_self) (hl_0 c List.mem_cons_self) p1.1 p1.2 h1
                        have hb := ihr (fun x hx => hl_v x (List.mem_cons_of_mem c hx))
                          (fun x hx => hl_0 x (List.mem_cons_of_mem c hx)) p2.1 p2.2 h2
                        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha_v) (hb.1 x),
                          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha_0) (hb.2 x)⟩
          dsimp only [evalInTower] at heq
          cases h1 : mapOptWithDens (evalInTower K₀ B_dst vs) e with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
              rcases p1 with ⟨pD, d1⟩
              rw [h1] at heq; rcases Option.some.inj heq with ⟨rfl, rfl⟩
              have hpD := hmap0 e he.1 he_all0 pD dens h1
              exact polyEval_toF_zero M_dst hpD.1 hv₀ hpD.2

lemma evalPolyInTower_natDegree_le {α₀ : Type} {K₀ : CompField α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel K₀ F₀}
    {m : ℕ} {s_dst : TowerShape m} {B_dst : BaseTower α₀ s_dst} {F_dst : Type} [Field F_dst]
    {M_dst : CompFieldModel (B_dst.field K₀) F_dst} (hB_dst : TowerWF M₀ B_dst F_dst M_dst)
    {k : ℕ} {s_src : TowerShape k} {B_src : BaseTower α₀ s_src} {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field K₀) F_src} (hB_src : TowerWF M₀ B_src F_src M_src)
    {vars : List (s_dst.Elem α₀)} (hvars : ∀ v ∈ vars, M_dst.valid v)
    {p : Poly (s_src.Elem α₀)} (hp : M_src.PolyValid p)
    {pD dens} (heq : evalPolyInTower K₀ B_dst vars p = some (pD, dens)) :
    (M_dst.polyToF pD).natDegree ≤ (M_src.polyToF p).natDegree := by
  have hcoeff : ∀ j, (M_src.polyToF p).coeff j = 0 → (M_dst.polyToF pD).coeff j = 0 := by
    have haux : ∀ (q : Poly (s_src.Elem α₀)), M_src.PolyValid q →
        ∀ {qD dq}, evalPolyInTower K₀ B_dst vars q = some (qD, dq) →
          ∀ j, (M_src.polyToF q).coeff j = 0 → (M_dst.polyToF qD).coeff j = 0 := by
      intro q; induction q with
      | nil =>
          intro _ qD dq h j _; dsimp only [evalPolyInTower] at h
          rcases Option.some.inj h with ⟨rfl, rfl⟩; simp [M_dst.polyToF_nil]
      | cons c cs ihq =>
          intro hq qD dq h j hj; dsimp only [evalPolyInTower] at h
          cases h1 : evalInTower K₀ B_dst vars c with
          | none => rw [h1] at h; cases h
          | some a1 =>
              rcases a1 with ⟨vc, dc⟩
              cases h2 : evalPolyInTower K₀ B_dst vars cs with
              | none => rw [h1, h2] at h; cases h
              | some a2 =>
                  rcases a2 with ⟨vcs, dcs⟩
                  rw [h1, h2] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
                  cases j with
                  | zero =>
                      rw [M_src.polyToF_coeff] at hj; simp only [List.getElem?_cons_zero] at hj
                      rw [M_dst.polyToF_coeff]; simp only [List.getElem?_cons_zero]
                      exact evalInTower_toF_zero hB_dst hB_src vars hvars c (hq c List.mem_cons_self) hj vc dc h1
                  | succ j =>
                      rw [M_src.polyToF_coeff, List.getElem?_cons_succ, ← M_src.polyToF_coeff] at hj
                      rw [M_dst.polyToF_coeff, List.getElem?_cons_succ, ← M_dst.polyToF_coeff]
                      exact ihq (fun x hx => hq x (List.mem_cons_of_mem c hx)) h2 j hj
    exact haux p hp heq
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  exact hcoeff j (Polynomial.coeff_eq_zero_of_natDegree_lt hj)

lemma sepDecompTower_fpow_char0 {α₀ : Type} {eng : TowerEngine α₀}
    {n : ℕ} {s : TowerShape n} (B : BaseTower α₀ s) (f : Poly (s.Elem α₀))
    (h0 : eng.charP = 0) :
    ∀ ge ∈ sepDecompTower eng B f, ge.2 = 0 := by
  intro ge hge
  unfold sepDecompTower at hge
  simp only [h0, beq_self_eq_true, ↓reduceIte, List.mem_map] at hge
  obtain ⟨_, _, rfl⟩ := hge; rfl

/-- Soundness direction of `sepDecompTower` for a single factor `(g, fpow)` dividing `f`,
needing ONLY `hg_R` and `hf_R` (no `lc ≠ 0` or other factors!). -/
lemma sepDecompTower_factor_root_imp_root {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀)
    {K : Type} [Field K] [Fintype K] {bound : ℕ} (_hK : engM.validFinField K bound)
    {F : Type} [Field F] {R : Subring F} (φ : R →+* K)
    {g f : Polynomial F} (hg_mon : g.Monic) (fpow : ℕ)
    (hdvd : g.comp (Polynomial.X ^ (if eng.charP = 0 then 1 else eng.charP ^ fpow)) ∣ f)
    (hg_R : ∀ j, g.coeff j ∈ R) (hf_R : ∀ j, f.coeff j ∈ R) {x : K}
    (hroot : (polyMapSubring φ g hg_R).eval (frobPowK eng.charP fpow x) = 0) :
    (polyMapSubring φ f hf_R).eval x = 0 := by
  let m : ℕ := if eng.charP = 0 then 1 else eng.charP ^ fpow
  have hm_pos : 0 < m := by
    dsimp only [m]
    rcases engM.charP_spec with ⟨h0, _⟩ | ⟨hp_pr, _, _⟩
    · simp [h0]
    · simp [hp_pr.ne_zero, pow_pos hp_pr.pos]
  set gc := g.comp (Polynomial.X ^ m)
  have hgc_mon : gc.Monic := hg_mon.comp (Polynomial.monic_X_pow m) (by rw [Polynomial.natDegree_X_pow]; exact hm_pos.ne')
  have hgc_R : ∀ j, gc.coeff j ∈ R := fun j => by
    have heq : gc = ((polyLiftSubring g hg_R).comp (Polynomial.X ^ m)).map R.subtype := by
      rw [Polynomial.map_comp, polyLiftSubring_map_subtype, Polynomial.map_pow, Polynomial.map_X]
    rw [heq, Polynomial.coeff_map]; exact (((polyLiftSubring g hg_R).comp (Polynomial.X ^ m)).coeff j).2
  have hgc_lift_mon : (polyLiftSubring gc hgc_R).Monic := by
    have h1 := polyLiftSubring_map_subtype gc hgc_R
    have hdeg : (polyLiftSubring gc hgc_R).natDegree = gc.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (f := R.subtype) Subtype.val_injective, h1]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext; change R.subtype ((polyLiftSubring gc hgc_R).coeff gc.natDegree) = 1
    rw [← Polynomial.coeff_map, h1]; exact hgc_mon.leadingCoeff
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq_R : ∀ j, q.coeff j ∈ R := by
    have hdiv_map : (polyLiftSubring f hf_R /ₘ polyLiftSubring gc hgc_R).map R.subtype = q := by
      have hmod0 : (polyLiftSubring f hf_R %ₘ polyLiftSubring gc hgc_R).map R.subtype = 0 := by
        rw [Polynomial.map_modByMonic R.subtype hgc_lift_mon,
          polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
          Polynomial.modByMonic_eq_zero_iff_dvd hgc_mon]
        exact ⟨q, hq_eq⟩
      have h1 := congr_arg (Polynomial.map R.subtype) (Polynomial.modByMonic_add_div (polyLiftSubring f hf_R) (polyLiftSubring gc hgc_R))
      rw [Polynomial.map_add, Polynomial.map_mul, hmod0, zero_add,
        polyLiftSubring_map_subtype, polyLiftSubring_map_subtype] at h1
      have h2 : gc * ((polyLiftSubring f hf_R /ₘ polyLiftSubring gc hgc_R).map R.subtype - q) = 0 := by
        rw [mul_sub, h1, ← hq_eq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hgc_mon.ne_zero)
    intro j; rw [← hdiv_map, Polynomial.coeff_map]
    exact ((polyLiftSubring f hf_R /ₘ polyLiftSubring gc hgc_R).coeff j).2
  have hmap_mul : polyMapSubring φ f hf_R = polyMapSubring φ gc hgc_R * polyMapSubring φ q hq_R := by
    have hlift : polyLiftSubring f hf_R = polyLiftSubring gc hgc_R * polyLiftSubring q hq_R := by
      apply Polynomial.map_injective R.subtype Subtype.val_injective
      rw [Polynomial.map_mul, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
        polyLiftSubring_map_subtype, hq_eq]
    unfold polyMapSubring; rw [hlift, Polynomial.map_mul]
  have hgc_map : polyMapSubring φ gc hgc_R = (polyMapSubring φ g hg_R).comp (Polynomial.X ^ m) := by
    have hlift : polyLiftSubring gc hgc_R = (polyLiftSubring g hg_R).comp (Polynomial.X ^ m) := by
      apply Polynomial.map_injective R.subtype Subtype.val_injective
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
        polyLiftSubring_map_subtype, polyLiftSubring_map_subtype]
    unfold polyMapSubring; rw [hlift, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  rw [hmap_mul, Polynomial.eval_mul, hgc_map, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
  have hxm : x ^ m = frobPowK eng.charP fpow x := by
    dsimp only [m, frobPowK]; split_ifs <;> simp
  rw [hxm, hroot, zero_mul]

private lemma towerSpec_free_inv {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} {hB' : TowerWF M₀ B' F' M'}
    {a : Fin (n + 1) → K} {R : Subring (RatFunc F')} {φ : R →+* K}
    (hsp : TowerSpec engM hK (TowerWF.free hB') a R φ) :
    ∃ (R' : Subring F') (φ' : R' →+* K),
      TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
      ∀ (w : s'.Elem α₀), M'.valid w →
        (∃ hv : (ratFuncModel M').toF (B'.liftFree eng.K₀ w) ∈ R, φ ⟨_, hv⟩ ≠ 0) →
        ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0 := by
  have haux : ∀ {B0 : BaseTower α₀ (.free s')} {F0 : Type} [Field F0]
      {M0 : CompFieldModel (B0.field eng.K₀) F0} {hB0 : TowerWF M₀ B0 F0 M0}
      {R0 : Subring F0} {φ0 : R0 →+* K},
      TowerSpec engM hK hB0 a R0 φ0 → B0 = .free B' →
      ∃ (R' : Subring F') (φ' : R' →+* K),
        TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
        ∀ (w : s'.Elem α₀), M'.valid w →
          (∃ hv : M0.toF (B'.liftFree eng.K₀ w) ∈ R0, φ0 ⟨_, hv⟩ ≠ 0) →
          ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0 := by
    intro B0 F0 _ M0 hB0 R0 φ0 hsp0 hBeq
    cases hsp0 with
    | @free _ _ B1 F1 _ M1 hB1 _ R1 φ1 hsp1 =>
        cases hBeq
        obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB1 hB'
        refine ⟨R1, φ1, hsp1, fun w hw ⟨hv_R, hv_ne⟩ => ?_⟩
        have hwf_w : (ratFuncModel M1).toF (B'.liftFree eng.K₀ w) = polyToRF F1 (Polynomial.C (M1.toF w)) :=
          (rfC_spec M1 hw).2
        have hv_R' : polyToRF F1 (Polynomial.C (M1.toF w)) ∈ ratFuncSpecSubring φ1 (a 0) :=
          hwf_w ▸ hv_R
        have hv_ne' : ratFuncSpecHom φ1 (a 0) ⟨polyToRF F1 (Polynomial.C (M1.toF w)), hv_R'⟩ ≠ 0 := by
          have hsub : (⟨polyToRF F1 (Polynomial.C (M1.toF w)), hv_R'⟩ : ratFuncSpecSubring φ1 (a 0)) =
              ⟨(ratFuncModel M1).toF (B'.liftFree eng.K₀ w), hv_R⟩ := Subtype.ext hwf_w.symm
          rw [hsub]; exact hv_ne
        exact ratFuncSpecSubring_C_extract φ1 hsp1.inv_mem (a 0) hv_R' hv_ne'
  exact haux hsp rfl

set_option maxHeartbeats 600000 in
private lemma towerSpec_alg_inv {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀}
    {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
    {n : ℕ} {s' : TowerShape n} {B' : BaseTower α₀ s'} {F' : Type} [Field F']
    {M' : CompFieldModel (B'.field eng.K₀) F'} {hB' : TowerWF M₀ B' F' M'}
    {g : Poly (s'.Elem α₀)} {hg_v : M'.PolyValid g} {hg_mon : (M'.polyToF g).Monic}
    {hg_irred : Irreducible (M'.polyToF g)} [Fact (Irreducible (M'.polyToF g))]
    {hg_sep : (M'.polyToF g).Separable} {fpow : ℕ}
    {a : Fin (n + 1) → K} {R : Subring (AdjoinRoot (M'.polyToF g))} {φ : R →+* K}
    (hsp : TowerSpec engM hK (TowerWF.alg hB' hg_v hg_mon hg_irred hg_sep fpow) a R φ) :
    ∃ (R' : Subring F') (φ' : R' →+* K) (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R')
      (_hroot : (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP fpow (a 0)) = 0),
      TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
      ∀ (w : s'.Elem α₀), M'.valid w →
        (∃ hv : (M'.extFieldModel g hg_v).toF (B'.liftAlg eng.K₀ w) ∈ R, φ ⟨_, hv⟩ ≠ 0) →
        ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0 := by
  have haux : ∀ {B0 : BaseTower α₀ (.alg s')} {F0 : Type} [Field F0]
      {M0 : CompFieldModel (B0.field eng.K₀) F0} {hB0 : TowerWF M₀ B0 F0 M0}
      {R0 : Subring F0} {φ0 : R0 →+* K},
      TowerSpec engM hK hB0 a R0 φ0 → B0 = .alg B' g fpow →
      ∃ (R' : Subring F') (φ' : R' →+* K) (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R')
        (_hroot : (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP fpow (a 0)) = 0),
        TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
        ∀ (w : s'.Elem α₀), M'.valid w →
          (∃ hv : M0.toF (B'.liftAlg eng.K₀ w) ∈ R0, φ0 ⟨_, hv⟩ ≠ 0) →
          ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0 := by
    intro B0 F0 _ M0 hB0 R0 φ0 hsp0 hBeq
    cases hsp0 with
    | @alg _ _ B1 F1 _ M1 hB1 g1 hg1_v hg1_mon hg1_irred _ _ _ R1 φ1 hsp1 hg1_R hroot1 =>
        cases hBeq
        obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB1 hB'
        refine ⟨R1, φ1, hg1_R, hroot1, hsp1, fun w hw ⟨hv_R, hv_ne⟩ => ?_⟩
        have htoF_w : (M1.extFieldModel g hg1_v).toF (B'.liftAlg eng.K₀ w) =
            AdjoinRoot.of (M1.polyToF g) (M1.toF w) := by
          change AdjoinRoot.mk (M1.polyToF g) (M1.polyToF (polyC (B'.field eng.K₀) w)) = _
          rw [M1.polyToF_C hw, AdjoinRoot.mk_C]
        have hv_R' : AdjoinRoot.of (M1.polyToF g) (M1.toF w) ∈
            specLocSubring (adjoinRootSpecHom φ1 hg1_mon hg1_R hroot1) := htoF_w ▸ hv_R
        have hv_ne' : specLocHom (adjoinRootSpecHom φ1 hg1_mon hg1_R hroot1)
            ⟨AdjoinRoot.of (M1.polyToF g) (M1.toF w), hv_R'⟩ ≠ 0 := by
          have hsub : (⟨AdjoinRoot.of (M1.polyToF g) (M1.toF w), hv_R'⟩ :
              specLocSubring (adjoinRootSpecHom φ1 hg1_mon hg1_R hroot1)) =
              ⟨(M1.extFieldModel g hg1_v).toF (B'.liftAlg eng.K₀ w), hv_R⟩ := Subtype.ext htoF_w.symm
          rw [hsub]; exact hv_ne
        exact adjoinRootSpecSubring_of_extract φ1 hsp1.inv_mem hg1_mon hg1_R hroot1 hv_R' hv_ne'
  exact haux hsp rfl

set_option maxHeartbeats 2400000 in
/-- Specification of `restrictFreePolyZero`: WF + dim bound + Soundness + Completeness. -/
lemma restrictFreePolyZero_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀} {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase) :
    ∀ (dimFuel polyFuel : ℕ) {s' : TowerShape n} (B' : BaseTower α₀ s')
      {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
      (hB' : TowerWF M₀ B' F' M')
      (num den : Poly (s'.Elem α₀)) (e_base : ℕ) (extraNZ : List (s'.Elem α₀)),
      M'.PolyValid num → M'.PolyValid den →
      (∀ w ∈ extraNZ, M'.valid w ∧ M'.toF w ≠ 0) →
      (eng.charP = 0 → e_base = 0) →
      let out := restrictFreePolyZero eng recBase dimFuel polyFuel B' num den e_base extraNZ
      -- (1) Well-formedness and dimension bound:
      (∀ br ∈ out.2,
        br.1.dim ≤ s'.dim + 1 ∧
        (M'.polyToF num ≠ 0 → br.1.dim < s'.dim + 1) ∧
        ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F''),
          TowerWF M₀ br.2.1 F'' M'' ∧ ∀ v ∈ br.2.2, M''.valid v ∧ M''.toF v ≠ 0) ∧
      -- (2) Soundness & Completeness:
      (∀ (K : Type) [Field K] [Fintype K] (bound : ℕ) (hK : engM.validFinField K bound),
        out.1 ≤ bound →
        ∀ (a : Fin (n + 1) → K),
          -- Soundness:
          (∀ br ∈ out.2,
            ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
              {hB'' : TowerWF M₀ br.2.1 F'' M''} {R'' : Subring F''} {φ'' : R'' →+* K},
              TowerSpec engM hK hB'' a R'' φ'' →
              (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
              ∃ (R' : Subring F') (φ' : R' →+* K),
                TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
                (∀ w ∈ extraNZ, ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0) ∧
                (∀ (hnum_R : ∀ j, (M'.polyToF num).coeff j ∈ R'),
                  (polyMapSubring φ' (M'.polyToF num) hnum_R).eval (frobPowK eng.charP e_base (a 0)) = 0)) ∧
          -- Completeness:
          (s'.dim + 1 ≤ dimFuel → (polyTrim (B'.field eng.K₀) num).length + 1 ≤ polyFuel →
            ∀ {R' : Subring F'} {φ' : R' →+* K},
              TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' →
              TowerDefinedAt engM hK B' (a ∘ Fin.succ) →
              (∀ w ∈ extraNZ, ElemDefinedAt engM hK B' (a ∘ Fin.succ) w ∧
                ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0) →
              (∀ c ∈ num, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) →
              (∀ c ∈ den, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) →
              (∃ hnum_R : ∀ j, (M'.polyToF num).coeff j ∈ R',
                (polyMapSubring φ' (M'.polyToF num) hnum_R).eval (frobPowK eng.charP e_base (a 0)) = 0) →
              (∃ hden_R : ∀ j, (M'.polyToF den).coeff j ∈ R',
                (polyMapSubring φ' (M'.polyToF den) hden_R).eval (frobPowK eng.charP e_base (a 0)) ≠ 0) →
              ∃ br ∈ out.2,
                ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F'')
                  (hB'' : TowerWF M₀ br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                  TowerSpec engM hK hB'' a R'' φ'' ∧
                  TowerDefinedAt engM hK br.2.1 a ∧
                  ∀ v ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a v ∧
                    ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0)) := by
  intro dimFuel
  induction dimFuel with
  | zero =>
      intro polyFuel s' B' F' _ M' hB' num den e_base extraNZ _ _ _ _
      exact ⟨fun _ h => by simp [restrictFreePolyZero] at h,
        fun K _ _ bound hK _ a => ⟨fun _ h => by simp [restrictFreePolyZero] at h, fun hdim => by omega⟩⟩
  | succ dimFuel ihDim =>
      intro polyFuel
      cases polyFuel with
      | zero =>
          intro s' B' F' _ M' hB' num den e_base extraNZ _ _ _ _
          exact ⟨fun _ h => by simp [restrictFreePolyZero] at h,
            fun K _ _ bound hK _ a => ⟨fun _ h => by simp [restrictFreePolyZero] at h, fun _ hpf => by omega⟩⟩
      | succ polyFuel =>
          intro s' B' F' _ M' hB' num den e_base extraNZ hnum_v hden_v hextra_v he_char0
          let K' := B'.field eng.K₀
          let numT := polyTrim K' num
          have hnumT_v : M'.PolyValid numT := M'.polyValid_trim hnum_v
          have hnumT_eq : M'.polyToF numT = M'.polyToF num := M'.polyToF_trim hnum_v
          let hHere := max (max (towerHeight eng.elemHeight B') (polyHeightTower eng.elemHeight numT))
            (max (polyHeightTower eng.elemHeight den) (listHeightTower eng.elemHeight extraNZ))
          by_cases hnum0 : polyIsZero K' numT = true
          · -- Case 1: `numT` is zero (`M'.polyToF num = 0`)
            have hnum_toF0 : M'.polyToF num = 0 := by
              rw [← hnumT_eq]; exact (M'.polyIsZero_iff hnumT_v).mp hnum0
            have hout : restrictFreePolyZero eng recBase (dimFuel + 1) (polyFuel + 1) B' num den e_base extraNZ =
                (hHere, [⟨.free s', .free B', extraNZ.map (B'.liftFree eng.K₀)⟩]) := by
              unfold restrictFreePolyZero; dsimp only
              have hc : polyIsZero (B'.field eng.K₀) (polyTrim (B'.field eng.K₀) num) = true := hnum0
              simp only [hc, ↓reduceIte]; rfl
            dsimp only; rw [hout]
            refine ⟨?_, ?_⟩
            · intro br hbr
              rcases List.mem_singleton.mp hbr with rfl
              refine ⟨le_refl _, fun hnz => absurd hnum_toF0 hnz,
                RatFunc F', inferInstance, ratFuncModel M', TowerWF.free hB', fun v hv => ?_⟩
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
              have hspec := rfC_spec M' (hextra_v w hw).1
              refine ⟨hspec.1, ?_⟩
              change (ratFuncModel M').toF (rfC (B'.field eng.K₀) w) ≠ 0
              rw [hspec.2]
              intro h0
              exact (hextra_v w hw).2 (Polynomial.C_injective (RatFunc.algebraMap_injective F' (by simpa [polyToRF] using h0)))
            · intro K _ _ bound hK _ a
              refine ⟨?_, ?_⟩
              · intro br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
                rcases List.mem_singleton.mp hbr with rfl
                obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' (TowerWF.free hB')
                obtain ⟨R', φ', hsp', hextract⟩ := towerSpec_free_inv hsp''
                refine ⟨R', φ', hsp', fun w hw => ?_, fun hnum_R => ?_⟩
                · exact hextract w (hextra_v w hw).1 (hnz'' (B'.liftFree eng.K₀ w) (List.mem_map_of_mem hw))
                · have h0p : polyMapSubring φ' (M'.polyToF num) hnum_R = 0 := by
                    ext j; change (polyMapSubring φ' _ hnum_R).coeff j = 0
                    rw [polyMapSubring_coeff, show (⟨(M'.polyToF num).coeff j, hnum_R j⟩ : R') = 0 from Subtype.ext (by simp [hnum_toF0]), map_zero]
                  rw [h0p, Polynomial.eval_zero]
              · intro _ _ R' φ' hsp' htdef' hextra_ok _ _ _ _
                refine ⟨⟨.free s', .free B', extraNZ.map (B'.liftFree eng.K₀)⟩, List.mem_singleton_self _,
                  RatFunc F', inferInstance, ratFuncModel M', TowerWF.free hB',
                  ratFuncSpecSubring φ' (a 0), ratFuncSpecHom φ' (a 0), TowerSpec.free hsp', htdef', fun v hv => ?_⟩
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
                refine ⟨elemDefinedAt_liftFree B' a (hextra_ok w hw).1, ?_⟩
                obtain ⟨hw_R, hw_ne⟩ := (hextra_ok w hw).2
                obtain ⟨hC_R, hC_eq⟩ := ratFuncSpecHom_C φ' (a 0) hw_R
                have hwf_w : (ratFuncModel M').toF (B'.liftFree eng.K₀ w) = polyToRF F' (Polynomial.C (M'.toF w)) :=
                  (rfC_spec M' (hextra_v w hw).1).2
                refine ⟨hwf_w.symm ▸ hC_R, ?_⟩
                have hsub : (⟨(ratFuncModel M').toF (B'.liftFree eng.K₀ w), hwf_w.symm ▸ hC_R⟩ : ratFuncSpecSubring φ' (a 0)) =
                    ⟨polyToRF F' (Polynomial.C (M'.toF w)), hC_R⟩ := Subtype.ext hwf_w
                rw [hsub, hC_eq]; exact hw_ne
          · -- Case 2: `numT` is nonzero (`M'.polyToF num ≠ 0`)
            have hnum0_f : polyIsZero K' numT = false := Bool.eq_false_iff.mpr hnum0
            have hnum_nz : M'.polyToF num ≠ 0 := fun h0 =>
              hnum0 ((M'.polyIsZero_iff hnumT_v).mpr (hnumT_eq.trans h0))
            have hnumT_nz : M'.polyToF numT ≠ 0 := hnumT_eq.symm ▸ hnum_nz
            let lc := polyLC K' numT
            have hlc_mem : lc ∈ numT := polyLC_mem_polyTrim M' hnum_v hnum_nz
            have hlc_spec := polyLC_toF M' hnum_v hnum_nz
            have hlc_nz : M'.toF lc ≠ 0 := hlc_spec.2.symm ▸ Polynomial.leadingCoeff_ne_zero.mpr hnum_nz
            let factors := sepDecompTower eng B' numT
            have hsep := sepDecompTower_spec engM hB' hnumT_v hnumT_nz
            let algData := factors.map fun (g, fpow) =>
              (g, fpow, polyMod K' (polyFrobPow K' eng.charP fpow den) g)
            let hFac := algData.foldl
              (fun acc (g, _, dm) => max acc (max (polyHeightTower eng.elemHeight g) (polyHeightTower eng.elemHeight dm)))
              hHere
            let algBranches : List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) :=
              algData.filterMap fun (g, fpow, denMod) =>
                if polyIsZero K' denMod then none
                else
                  let gDens := polyDenoms eng.K₀ B' g ++ polyDenoms eng.K₀ B' denMod
                  let nzG : List (Poly _) :=
                    polyC K' lc :: denMod :: (gDens ++ extraNZ).map (B'.liftAlg eng.K₀)
                  some ⟨.alg s', .alg B' g (e_base + fpow), nzG⟩
            let tailNum := numT.dropLast
            have htail_spec := polyTrim_dropLast_spec M' hnum_v hnum_nz
            let lcDens := elemDenoms eng.K₀ B' lc
            let hLCBase := max hFac (listHeightTower eng.elemHeight lcDens)
            let recLC := recBase B' lc
            have hrecLC_spec := hrec B' hB' lc hlc_spec.1
            let lcPair := concatWithH <|
              recLC.2.map fun ⟨s'', B'', nz''⟩ =>
                let ref := refineEval2Fuel eng recBase B' tailNum den (lcDens ++ extraNZ)
                  (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                let sub := concatWithH <|
                  ref.2.map fun ⟨_, B''', nz''', tailD, denD⟩ =>
                    let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                    restrictFreePolyZero eng recBase dimFuel polyFuel B''' tailD denD
                      (e_base + M''') nz'''
                (max ref.1 sub.1, sub.2)
            let allGDens := algData.flatMap fun (g, _, dm) =>
              polyDenoms eng.K₀ B' g ++ polyDenoms eng.K₀ B' dm
            let denPair := concatWithH <|
              allGDens.map fun d =>
                let recD := recBase B' d
                let sub := concatWithH <|
                  recD.2.map fun ⟨s'', B'', nz''⟩ =>
                    let ref := refineEval2Fuel eng recBase B' numT den extraNZ
                      (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                    let sub2 := concatWithH <|
                      ref.2.map fun ⟨_, B''', nz''', numD, denD⟩ =>
                        let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                        restrictFreePolyZero eng recBase dimFuel (numD.length + 1) B''' numD denD
                          (e_base + M''') nz'''
                    (max ref.1 sub2.1, sub2.2)
                (max recD.1 sub.1, sub.2)
            have hout : restrictFreePolyZero eng recBase (dimFuel + 1) (polyFuel + 1) B' num den e_base extraNZ =
                (max (max hLCBase (max recLC.1 lcPair.1)) denPair.1, algBranches ++ lcPair.2 ++ denPair.2) := by
              unfold restrictFreePolyZero; dsimp only
              have hc : polyIsZero (B'.field eng.K₀) (polyTrim (B'.field eng.K₀) num) = false := hnum0_f
              simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
            have hallGDens_v : ∀ d ∈ allGDens, M'.valid d ∧ M'.toF d ≠ 0 := by
              intro d hd
              obtain ⟨⟨g, fpow, dm⟩, hmem, hd'⟩ := List.mem_flatMap.mp hd
              obtain ⟨⟨g0, fpow0⟩, hf0, heq0⟩ := List.mem_map.mp hmem
              rcases Prod.mk.inj heq0 with ⟨rfl, heq1⟩
              rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
              have hg_ok := hsep.1 (g0, fpow0) hf0
              have hfp_v := (polyFrobPow_spec M' eng.charP fpow0 hden_v).1
              have hdm_v := (M'.polyMod_spec hfp_v hg_ok.1 hg_ok.2.1.ne_zero).1
              rcases List.mem_append.mp hd' with h1 | h2
              · obtain ⟨c, hc, hd''⟩ := List.mem_flatMap.mp h1
                exact elemDenoms_valid hB' c (hg_ok.1 c hc) d hd''
              · obtain ⟨c, hc, hd''⟩ := List.mem_flatMap.mp h2
                exact elemDenoms_valid hB' c (hdm_v c hc) d hd''
            have hlcDens_v : ∀ w ∈ lcDens ++ extraNZ, M'.valid w ∧ M'.toF w ≠ 0 := fun w hw =>
              (List.mem_append.mp hw).elim (elemDenoms_valid hB' lc hlc_spec.1 w) (hextra_v w)
            dsimp only; rw [hout]
            refine ⟨?_, ?_⟩
            · -- PART 1 (WF & dim):
              intro br hbr
              simp only [List.mem_append] at hbr
              rcases hbr with (hbr_alg | hbr_lc) | hbr_den
              · obtain ⟨⟨g, fpow, denMod⟩, hmem_ad, hfm⟩ := List.mem_filterMap.mp hbr_alg
                obtain ⟨⟨g0, fpow0⟩, hf0, heq0⟩ := List.mem_map.mp hmem_ad
                rcases Prod.mk.inj heq0 with ⟨rfl, heq1⟩
                rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
                dsimp only at hfm
                split_ifs at hfm with hdm0
                cases Option.some.inj hfm
                have hg_ok := hsep.1 (g0, fpow0) hf0
                haveI : Fact (Irreducible (M'.polyToF g0)) := ⟨hg_ok.2.2.1⟩
                have hfp_v := (polyFrobPow_spec M' eng.charP fpow0 hden_v).1
                have hdm_spec := M'.polyMod_spec hfp_v hg_ok.1 hg_ok.2.1.ne_zero
                have hdm_nz : M'.polyToF (polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0) ≠ 0 :=
                  fun h0 => hdm0 ((M'.polyIsZero_iff hdm_spec.1).mpr h0)
                have hg_pos : 0 < (M'.polyToF g0).natDegree := by
                  by_contra h0; have hd0 : (M'.polyToF g0).natDegree = 0 := by omega
                  exact hg_ok.2.2.1.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_ok.2.1 hd0]; exact isUnit_one)
                have hwf_alg : TowerWF M₀ (.alg B' g0 (e_base + fpow0)) (AdjoinRoot (M'.polyToF g0))
                    (M'.extFieldModel g0 hg_ok.1) :=
                  TowerWF.alg hB' hg_ok.1 hg_ok.2.1 hg_ok.2.2.1 hg_ok.2.2.2 (e_base + fpow0)
                refine ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _,
                  AdjoinRoot (M'.polyToF g0), inferInstance, M'.extFieldModel g0 hg_ok.1, hwf_alg, fun v hv => ?_⟩
                rcases List.mem_cons.mp hv with rfl | hv
                · refine ⟨⟨M'.polyValid_C hlc_spec.1, Or.inr (by rw [M'.polyToF_C hlc_spec.1, Polynomial.natDegree_C]; exact hg_pos)⟩, ?_⟩
                  change AdjoinRoot.mk (M'.polyToF g0) (M'.polyToF (polyC K' lc)) ≠ 0
                  rw [M'.polyToF_C hlc_spec.1, AdjoinRoot.mk_C]
                  exact mt (fun h => (AdjoinRoot.of (M'.polyToF g0)).injective (h.trans (map_zero _).symm)) hlc_nz
                · rcases List.mem_cons.mp hv with rfl | hv
                  · refine ⟨⟨hdm_spec.1, hdm_spec.2.2⟩, ?_⟩
                    change AdjoinRoot.mk (M'.polyToF g0) (M'.polyToF (polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0)) ≠ 0
                    intro h0
                    rcases hdm_spec.2.2 with hzero | hlt
                    · exact hdm_nz hzero
                    · have hdvd : M'.polyToF g0 ∣ M'.polyToF (polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0) :=
                        AdjoinRoot.mk_eq_zero.mp h0
                      have hle := Polynomial.natDegree_le_of_dvd hdvd hdm_nz
                      exact absurd hle (not_le.mpr hlt)
                  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
                    have hw_ok : M'.valid w ∧ M'.toF w ≠ 0 := by
                      rcases List.mem_append.mp hw with hw1 | hw2
                      · rcases List.mem_append.mp hw1 with hw1a | hw1b
                        · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw1a
                          exact elemDenoms_valid hB' c (hg_ok.1 c hc) w hd'
                        · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw1b
                          exact elemDenoms_valid hB' c (hdm_spec.1 c hc) w hd'
                      · exact hextra_v w hw2
                    refine ⟨⟨M'.polyValid_C hw_ok.1, Or.inr (by dsimp only [BaseTower.liftAlg]; rw [M'.polyToF_C hw_ok.1, Polynomial.natDegree_C]; exact hg_pos)⟩, ?_⟩
                    change AdjoinRoot.mk (M'.polyToF g0) (M'.polyToF (polyC K' w)) ≠ 0
                    rw [M'.polyToF_C hw_ok.1, AdjoinRoot.mk_C]
                    exact mt (fun h => (AdjoinRoot.of (M'.polyToF g0)).injective (h.trans (map_zero _).symm)) hw_ok.2
              · -- Branch 2 (`lcPair`) WF:
                obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbr_lc
                obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hp_mem
                obtain ⟨_, hdim_lt, F'', _, M'', hB''_wf, hnz''_v⟩ := hrecLC_spec.1 ⟨s'', B'', nz''⟩ hB''_mem
                have hdim_lt' : s''.dim < s'.dim := hdim_lt hlc_nz
                have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
                  rcases List.mem_singleton.mp hanc with rfl
                  exact ⟨F'', inferInstance, M'', hB''_wf, fun w hw => (hnz''_v w hw).1⟩
                have href_spec := refineEval2Fuel_spec hrec B' hB' tailNum den (lcDens ++ extraNZ)
                  htail_spec.2.2.1 hden_v (fun w hw => (hlcDens_v w hw).1) (s''.dim + 1) B'' hB''_wf [⟨s'', B'', nz''⟩] hanc_wf
                obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                obtain ⟨⟨s''', B''', nz''', tailD, denD⟩, href_mem, rfl⟩ := List.mem_map.mp hq_mem
                obtain ⟨hdim3_le, _, _, F''', _, M''', hB'''_wf, hnz'''_v, htailD_v, hdenD_v⟩ :=
                  href_spec.1 ⟨s''', B''', nz''', tailD, denD⟩ href_mem
                have hM_char0 : eng.charP = 0 → e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow) = 0 :=
                  fun h0 => by simp [he_char0 h0, h0]
                have hih := (ihDim polyFuel B''' hB'''_wf tailD denD _ nz''' htailD_v hdenD_v hnz'''_v hM_char0).1 br hbr_q
                have hih_dim : br.1.dim ≤ s'''.dim + 1 := hih.1
                exact ⟨by dsimp only [TowerShape.dim] at *; omega, fun _ => by dsimp only [TowerShape.dim] at *; omega, hih.2.2⟩
              · -- Branch 3 (`denPair`) WF:
                obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbr_den
                obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
                have hd_ok := hallGDens_v d hd_mem
                have hrecD := hrec B' hB' d hd_ok.1
                obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
                obtain ⟨_, hdim_lt, F'', _, M'', hB''_wf, hnz''_v⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
                have hdim_lt' : s''.dim < s'.dim := hdim_lt hd_ok.2
                have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
                  rcases List.mem_singleton.mp hanc with rfl
                  exact ⟨F'', inferInstance, M'', hB''_wf, fun w hw => (hnz''_v w hw).1⟩
                have href_spec := refineEval2Fuel_spec hrec B' hB' numT den extraNZ
                  hnumT_v hden_v (fun w hw => (hextra_v w hw).1) (s''.dim + 1) B'' hB''_wf [⟨s'', B'', nz''⟩] hanc_wf
                obtain ⟨r, hr_mem, hbr_r⟩ := concatWithH_mem.mp hbr_q
                obtain ⟨⟨s''', B''', nz''', numD, denD⟩, href_mem, rfl⟩ := List.mem_map.mp hr_mem
                obtain ⟨hdim3_le, _, _, F''', _, M''', hB'''_wf, hnz'''_v, hnumD_v, hdenD_v⟩ :=
                  href_spec.1 ⟨s''', B''', nz''', numD, denD⟩ href_mem
                have hM_char0 : eng.charP = 0 → e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow) = 0 :=
                  fun h0 => by simp [he_char0 h0, h0]
                have hih := (ihDim (numD.length + 1) B''' hB'''_wf numD denD _ nz''' hnumD_v hdenD_v hnz'''_v hM_char0).1 br hbr_r
                have hih_dim : br.1.dim ≤ s'''.dim + 1 := hih.1
                exact ⟨by dsimp only [TowerShape.dim] at *; omega, fun _ => by dsimp only [TowerShape.dim] at *; omega, hih.2.2⟩
            · -- PART 2 (Soundness & Completeness):
              intro K _ _ bound hK hbound a
              have hcharK := engM.charP_K hK
              have hhLCBase_le : hLCBase ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hbound)
              have hhFac_le : hFac ≤ bound := le_trans (le_max_left _ _) hhLCBase_le
              have hlcDens_h_le : listHeightTower eng.elemHeight lcDens ≤ bound := le_trans (le_max_right _ _) hhLCBase_le
              have hrecLC_le : recLC.1 ≤ bound := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbound))
              have hlcPair_le : lcPair.1 ≤ bound := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbound))
              have hdenPair_le : denPair.1 ≤ bound := le_trans (le_max_right _ _) hbound
              have hhHere_le : hHere ≤ bound := by
                have h1 : hHere ≤ hFac := (foldl_max_spec
                  (fun (x : Poly (s'.Elem α₀) × ℕ × Poly (s'.Elem α₀)) =>
                    max (polyHeightTower eng.elemHeight x.1) (polyHeightTower eng.elemHeight x.2.2))
                  algData hHere).1
                exact le_trans h1 hhFac_le
              have hnumT_h_le : ∀ c ∈ numT, elemHeightTower eng.elemHeight c ≤ bound := fun c hc =>
                le_trans (polyHeightTower_spec hc) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhHere_le))
              have halgData_h_le : ∀ x ∈ algData,
                  polyHeightTower eng.elemHeight x.1 ≤ bound ∧ polyHeightTower eng.elemHeight x.2.2 ≤ bound := by
                intro x hx
                have h1 := (foldl_max_spec
                  (fun (y : Poly (s'.Elem α₀) × ℕ × Poly (s'.Elem α₀)) =>
                    max (polyHeightTower eng.elemHeight y.1) (polyHeightTower eng.elemHeight y.2.2))
                  algData hHere).2 x hx
                exact ⟨le_trans (le_max_left _ _) (le_trans h1 hhFac_le),
                  le_trans (le_max_right _ _) (le_trans h1 hhFac_le)⟩
              refine ⟨?_, ?_⟩
              · -- SOUNDNESS:
                intro br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
                simp only [List.mem_append] at hbr
                rcases hbr with (hbr_alg | hbr_lc) | hbr_den
                · -- Branch 1 (`algBranches`) Soundness:
                  obtain ⟨⟨g, fpow, denMod⟩, hmem_ad, hfm⟩ := List.mem_filterMap.mp hbr_alg
                  obtain ⟨⟨g0, fpow0⟩, hf0, heq0⟩ := List.mem_map.mp hmem_ad
                  rcases Prod.mk.inj heq0 with ⟨rfl, heq1⟩
                  rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
                  dsimp only at hfm
                  split_ifs at hfm with hdm0
                  cases Option.some.inj hfm
                  have hg_ok := hsep.1 (g0, fpow0) hf0
                  haveI : Fact (Irreducible (M'.polyToF g0)) := ⟨hg_ok.2.2.1⟩
                  have hwf_alg : TowerWF M₀ (.alg B' g0 (e_base + fpow0)) (AdjoinRoot (M'.polyToF g0))
                      (M'.extFieldModel g0 hg_ok.1) :=
                    TowerWF.alg hB' hg_ok.1 hg_ok.2.1 hg_ok.2.2.1 hg_ok.2.2.2 (e_base + fpow0)
                  obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' hwf_alg
                  obtain ⟨R', φ', hg0_R, hroot, hsp', hextract⟩ :=
                    towerSpec_alg_inv (hg_mon := hg_ok.2.1) (hg_irred := hg_ok.2.2.1) (hg_sep := hg_ok.2.2.2) hsp''
                  refine ⟨R', φ', hsp', fun w hw => ?_, fun hnum_R => ?_⟩
                  · have hw_mem : B'.liftAlg eng.K₀ w ∈
                        polyC K' lc :: polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0 ::
                        ((polyDenoms eng.K₀ B' g0 ++ polyDenoms eng.K₀ B' (polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0)) ++ extraNZ).map (B'.liftAlg eng.K₀) :=
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ hw)))
                    exact hextract w (hextra_v w hw).1 (hnz'' _ hw_mem)
                  · have hroot' : (polyMapSubring φ' (M'.polyToF g0) hg0_R).eval
                        (frobPowK eng.charP fpow0 (frobPowK eng.charP e_base (a 0))) = 0 := by
                      have harg : frobPowK eng.charP fpow0 (frobPowK eng.charP e_base (a 0)) =
                          frobPowK eng.charP (e_base + fpow0) (a 0) := by
                        rw [frobPowK_add, Nat.add_comm]
                      rw [harg]; exact hroot
                    have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R' := fun j => by rw [hnumT_eq]; exact hnum_R j
                    have h0 := sepDecompTower_factor_root_imp_root engM hK φ' hg_ok.2.1 fpow0
                      (hsep.2.1 (g0, fpow0) hf0) hg0_R hnumT_R hroot'
                    have hnum_eq_numT : polyMapSubring φ' (M'.polyToF num) hnum_R =
                        polyMapSubring φ' (M'.polyToF numT) hnumT_R := by
                      ext j; change (polyMapSubring φ' _ hnum_R).coeff j = (polyMapSubring φ' _ hnumT_R).coeff j
                      rw [polyMapSubring_coeff, polyMapSubring_coeff]
                      exact congr_arg φ' (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq.symm))
                    rw [hnum_eq_numT]; exact h0
                · -- Branch 2 (`lcPair`) Soundness:
                  obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbr_lc
                  obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hp_mem
                  have hp_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hlcPair_le
                  have href_le : _ ≤ bound := le_trans (le_max_left _ _) hp_le
                  have hsub_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
                  obtain ⟨_, _, F_b, _, M_b, hB_b, hnz_b⟩ := hrecLC_spec.1 ⟨s'', B'', nz''⟩ hB''_mem
                  have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
                    rcases List.mem_singleton.mp hanc with rfl
                    exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b w hw).1⟩
                  have href_spec := refineEval2Fuel_spec hrec B' hB' tailNum den (lcDens ++ extraNZ)
                    htail_spec.2.2.1 hden_v (fun w hw => (hlcDens_v w hw).1) (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
                  obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                  obtain ⟨⟨s''', B''', nz''', tailD, denD⟩, href_mem, rfl⟩ := List.mem_map.mp hq_mem
                  have hq_le : _ ≤ bound := le_trans (concatWithH_le hq_mem) hsub_le
                  obtain ⟨_, _, _, F''', _, M''', hB'''_wf, hnz'''_v, htailD_v, hdenD_v⟩ :=
                    href_spec.1 ⟨s''', B''', nz''', tailD, denD⟩ href_mem
                  have hM_char0 : eng.charP = 0 → e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow) = 0 :=
                    fun h0 => by simp [he_char0 h0, h0]
                  have hih := (ihDim polyFuel B''' hB'''_wf tailD denD _ nz''' htailD_v hdenD_v hnz'''_v hM_char0).2 K bound hK hq_le a
                  obtain ⟨R''', φ''', hsp''', hnz'''_ok, htailD_zero⟩ := hih.1 br hbr_q hsp'' hnz''
                  obtain ⟨R_b, φ_b, hsp_b, hanc_ok, hsrc_ok⟩ :=
                    (href_spec.2 K bound hK href_le (a ∘ Fin.succ)).1 ⟨s''', B''', nz''', tailD, denD⟩ href_mem hsp''' hnz'''_ok
                  have hnz_b_ok : ∀ v ∈ nz'', ∃ hv : M_b.toF v ∈ R_b, φ_b ⟨M_b.toF v, hv⟩ ≠ 0 :=
                    hanc_ok ⟨s'', B'', nz''⟩ (List.mem_singleton_self _) hsp_b
                  obtain ⟨R', φ', hsp', hlc_imp_zero⟩ :=
                    (hrecLC_spec.2 K bound hK hrecLC_le (a ∘ Fin.succ)).1 ⟨s'', B'', nz''⟩ hB''_mem hsp_b hnz_b_ok
                  obtain ⟨hlc_extra_ok, htailD_R, htail_R, _, _, htail_map_eq, _⟩ := hsrc_ok hsp'
                  have hlc_def : ElemDefinedAt engM hK B' (a ∘ Fin.succ) lc :=
                    elemDefinedAt_of_elemDenoms hsp' lc hlc_spec.1 (hnumT_h_le lc hlc_mem)
                      (fun d hd => hlc_extra_ok d (List.mem_append_left _ hd))
                  obtain ⟨hlc_R, hlc_zero⟩ := hlc_imp_zero hlc_def
                  refine ⟨R', φ', hsp', fun w hw => hlc_extra_ok w (List.mem_append_right _ hw), fun hnum_R => ?_⟩
                  have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R' := fun j => by rw [hnumT_eq]; exact hnum_R j
                  have htailD_ev0 := htailD_zero htailD_R
                  have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
                      frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
                    rw [frobPowK_add, add_comm]
                  rw [htail_map_eq, harg,
                    polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK htail_R (frobPowK eng.charP e_base (a 0))] at htailD_ev0
                  have htail_ev0 : (polyMapSubring φ' (M'.polyToF tailNum) htail_R).eval (frobPowK eng.charP e_base (a 0)) = 0 :=
                    (frobPowK_eq_zero_iff hcharK _ _).mp htailD_ev0
                  have hpoly_eq : polyMapSubring φ' (M'.polyToF numT) hnumT_R =
                      polyMapSubring φ' (M'.polyToF tailNum) htail_R := by
                    ext j
                    change (polyMapSubring φ' (M'.polyToF numT) hnumT_R).coeff j =
                      (polyMapSubring φ' (M'.polyToF tailNum) htail_R).coeff j
                    rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    have hc_eq : (M'.polyToF numT).coeff j = (M'.polyToF tailNum).coeff j +
                        (Polynomial.C (M'.toF lc) * Polynomial.X ^ (M'.polyToF num).natDegree).coeff j := by
                      rw [htail_spec.2.2.2, Polynomial.coeff_add]
                    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc_eq
                    by_cases hj : j = (M'.polyToF num).natDegree
                    · subst hj
                      simp only [↓reduceIte, mul_one] at hc_eq
                      have hsub : (⟨(M'.polyToF numT).coeff (M'.polyToF num).natDegree, hnumT_R _⟩ : R') =
                          ⟨(M'.polyToF tailNum).coeff (M'.polyToF num).natDegree, htail_R _⟩ + ⟨M'.toF lc, hlc_R⟩ := Subtype.ext hc_eq
                      rw [hsub, map_add, hlc_zero, add_zero]
                    · simp only [hj, ↓reduceIte, mul_zero, add_zero] at hc_eq
                      exact congr_arg φ' (Subtype.ext hc_eq)
                  have hnum_eq_numT : polyMapSubring φ' (M'.polyToF num) hnum_R =
                      polyMapSubring φ' (M'.polyToF numT) hnumT_R := by
                    ext j; change (polyMapSubring φ' _ hnum_R).coeff j = (polyMapSubring φ' _ hnumT_R).coeff j
                    rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    exact congr_arg φ' (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq.symm))
                  rw [hnum_eq_numT, hpoly_eq, htail_ev0]
                · -- Branch 3 (`denPair`) Soundness:
                  obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbr_den
                  obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
                  have hp_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hdenPair_le
                  have hrecD_le : _ ≤ bound := le_trans (le_max_left _ _) hp_le
                  have hsub1_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
                  have hd_ok := hallGDens_v d hd_mem
                  have hrecD := hrec B' hB' d hd_ok.1
                  obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                  obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
                  have hq_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hq_mem) hsub1_le
                  have href_le : _ ≤ bound := le_trans (le_max_left _ _) hq_le
                  have hsub2_le : _ ≤ bound := le_trans (le_max_right _ _) hq_le
                  obtain ⟨_, _, F_b, _, M_b, hB_b, hnz_b⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
                  have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
                    rcases List.mem_singleton.mp hanc with rfl
                    exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b w hw).1⟩
                  have href_spec := refineEval2Fuel_spec hrec B' hB' numT den extraNZ
                    hnumT_v hden_v (fun w hw => (hextra_v w hw).1) (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
                  obtain ⟨r, hr_mem, hbr_r⟩ := concatWithH_mem.mp hbr_q
                  obtain ⟨⟨s''', B''', nz''', numD, denD⟩, href_mem, rfl⟩ := List.mem_map.mp hr_mem
                  have hr_le : _ ≤ bound := le_trans (concatWithH_le hr_mem) hsub2_le
                  obtain ⟨_, _, _, F''', _, M''', hB'''_wf, hnz'''_v, hnumD_v, hdenD_v⟩ :=
                    href_spec.1 ⟨s''', B''', nz''', numD, denD⟩ href_mem
                  have hM_char0 : eng.charP = 0 → e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow) = 0 :=
                    fun h0 => by simp [he_char0 h0, h0]
                  have hih := (ihDim (numD.length + 1) B''' hB'''_wf numD denD _ nz''' hnumD_v hdenD_v hnz'''_v hM_char0).2 K bound hK hr_le a
                  obtain ⟨R''', φ''', hsp''', hnz'''_ok, hnumD_zero⟩ := hih.1 br hbr_r hsp'' hnz''
                  obtain ⟨R_b, φ_b, hsp_b, hanc_ok, hsrc_ok⟩ :=
                    (href_spec.2 K bound hK href_le (a ∘ Fin.succ)).1 ⟨s''', B''', nz''', numD, denD⟩ href_mem hsp''' hnz'''_ok
                  have hnz_b_ok : ∀ v ∈ nz'', ∃ hv : M_b.toF v ∈ R_b, φ_b ⟨M_b.toF v, hv⟩ ≠ 0 :=
                    hanc_ok ⟨s'', B'', nz''⟩ (List.mem_singleton_self _) hsp_b
                  obtain ⟨R', φ', hsp', _⟩ :=
                    (hrecD.2 K bound hK hrecD_le (a ∘ Fin.succ)).1 ⟨s'', B'', nz''⟩ hB''_mem hsp_b hnz_b_ok
                  obtain ⟨hextra_ok', hnumD_R, hnumT_R, _, _, hnum_map_eq, _⟩ := hsrc_ok hsp'
                  refine ⟨R', φ', hsp', hextra_ok', fun hnum_R => ?_⟩
                  have hnumD_ev0 := hnumD_zero hnumD_R
                  have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
                      frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
                    rw [frobPowK_add, add_comm]
                  rw [hnum_map_eq, harg,
                    polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK hnumT_R (frobPowK eng.charP e_base (a 0))] at hnumD_ev0
                  have hnumT_ev0 : (polyMapSubring φ' (M'.polyToF numT) hnumT_R).eval (frobPowK eng.charP e_base (a 0)) = 0 :=
                    (frobPowK_eq_zero_iff hcharK _ _).mp hnumD_ev0
                  have hnum_eq_numT : polyMapSubring φ' (M'.polyToF num) hnum_R =
                      polyMapSubring φ' (M'.polyToF numT) hnumT_R := by
                    ext j; change (polyMapSubring φ' _ hnum_R).coeff j = (polyMapSubring φ' _ hnumT_R).coeff j
                    rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    exact congr_arg φ' (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq.symm))
                  rw [hnum_eq_numT, hnumT_ev0]
              · -- COMPLETENESS:
                intro hdim_fuel hpf_fuel R' φ' hsp' htdef' hextra_ok hnum_def hden_def ⟨hnum_R, hnum_ev0⟩ ⟨hden_R, hden_ev0⟩
                have hnumT_def : ∀ c ∈ numT, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c := fun c hc =>
                  hnum_def c (by
                    have hmem : ∀ (q : Poly (s'.Elem α₀)) {x}, x ∈ polyTrim K' q → x ∈ q := by
                      intro q; induction q with
                      | nil => intro _ h; simp [polyTrim] at h
                      | cons u rest ihq =>
                          intro x h; dsimp only [polyTrim] at h; split_ifs at h
                          · simp at h
                          · rcases List.mem_cons.mp h with rfl | h'
                            · exact List.mem_cons_self
                            · exact List.mem_cons_of_mem u (ihq h')
                    exact hmem num hc)
                have hlc_def : ElemDefinedAt engM hK B' (a ∘ Fin.succ) lc := hnumT_def lc hlc_mem
                have hlc_R : M'.toF lc ∈ R' := ElemDefinedAt.mem_subring hsp' hlc_def
                by_cases hlc0 : φ' ⟨M'.toF lc, hlc_R⟩ = 0
                · -- Completeness Case 1: `φ'(lc) = 0` → Branch 2 (`lcPair`)!
                  obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, F_b, _, M_b, hB_b, R_b, φ_b, hsp_b, htdef_b, hnz_b_ok⟩ :=
                    (hrecLC_spec.2 K bound hK hrecLC_le (a ∘ Fin.succ)).2 hsp' htdef' hlc_def ⟨hlc_R, hlc0⟩
                  obtain ⟨_, hdim_lt, F_b', _, M_b', hB_b', hnz_b_v⟩ := hrecLC_spec.1 ⟨s'', B'', nz''⟩ hB''_mem
                  obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_b hB_b'
                  have hdim_lt' : s''.dim < s'.dim := hdim_lt hlc_nz
                  have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
                    rcases List.mem_singleton.mp hanc with rfl
                    exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b_v w hw).1⟩
                  have hp_mem := List.mem_map_of_mem (f := fun (x : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)) =>
                    let ref := refineEval2Fuel eng recBase B' tailNum den (lcDens ++ extraNZ)
                      (x.1.dim + 1) x.2.1 [x]
                    let sub := concatWithH <|
                      ref.2.map fun ⟨_, B''', nz''', tailD, denD⟩ =>
                        let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                        restrictFreePolyZero eng recBase dimFuel polyFuel B''' tailD denD (e_base + M''') nz'''
                    (max ref.1 sub.1, sub.2)) hB''_mem
                  have hp_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hlcPair_le
                  have href_le : _ ≤ bound := le_trans (le_max_left _ _) hp_le
                  have hsub_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
                  have href_spec := refineEval2Fuel_spec hrec B' hB' tailNum den (lcDens ++ extraNZ)
                    htail_spec.2.2.1 hden_v (fun w hw => (hlcDens_v w hw).1) (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
                  have hlc_extra_ok : ∀ w ∈ lcDens ++ extraNZ, ElemDefinedAt engM hK B' (a ∘ Fin.succ) w ∧
                      ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0 := fun w hw =>
                    (List.mem_append.mp hw).elim
                      (elemDenoms_of_elemDefinedAt hsp' lc hlc_spec.1 hlc_def w) (hextra_ok w)
                  obtain ⟨⟨s''', B''', nz''', tailD, denD⟩, href_mem, F''', _, M''', hB'''_wf, R''', φ''', hsp''',
                      htdef''', hnz'''_ok, htailD_def, hdenD_def, htailD_R, htail_R, hdenD_R, hden_R', htail_eq, hden_eq⟩ :=
                    (href_spec.2 K bound hK href_le (a ∘ Fin.succ)).2 (le_refl _) hsp_b htdef_b hsp'
                      (fun anc hanc => by rcases List.mem_singleton.mp hanc with rfl; exact ⟨F_b, inferInstance, M_b, hB_b, R_b, φ_b, hsp_b, hnz_b_ok⟩)
                      (fun c hc => hnumT_def c (htail_spec.2.1 c hc)) hden_def hlc_extra_ok
                  obtain ⟨hdim3_le, hlen_tailD, _, F3', _, M3', hB3', hnz'''_v, htailD_v, hdenD_v⟩ :=
                    href_spec.1 ⟨s''', B''', nz''', tailD, denD⟩ href_mem
                  obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'''_wf hB3'
                  have hq_mem := List.mem_map_of_mem (f := fun ⟨_, B''', nz''', tailD, denD⟩ =>
                    let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                    restrictFreePolyZero eng recBase dimFuel polyFuel B''' tailD denD (e_base + M''') nz''') href_mem
                  have hq_le : _ ≤ bound := le_trans (concatWithH_le hq_mem) hsub_le
                  have hM_char0 : eng.charP = 0 → e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow) = 0 :=
                    fun h0 => by simp [he_char0 h0, h0]
                  have htail_ev0 : (polyMapSubring φ' (M'.polyToF tailNum) htail_R).eval (frobPowK eng.charP e_base (a 0)) = 0 := by
                    have hpoly_eq : polyMapSubring φ' (M'.polyToF num) hnum_R =
                        polyMapSubring φ' (M'.polyToF tailNum) htail_R := by
                      ext j; change (polyMapSubring φ' _ hnum_R).coeff j = (polyMapSubring φ' _ htail_R).coeff j
                      rw [polyMapSubring_coeff, polyMapSubring_coeff]
                      have hc_eq : (M'.polyToF num).coeff j = (M'.polyToF tailNum).coeff j +
                          (Polynomial.C (M'.toF lc) * Polynomial.X ^ (M'.polyToF num).natDegree).coeff j := by
                        have h1 := congr_arg (fun p => p.coeff j) (hnumT_eq.symm.trans htail_spec.2.2.2)
                        rwa [Polynomial.coeff_add] at h1
                      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc_eq
                      by_cases hj : j = (M'.polyToF num).natDegree
                      · subst hj
                        simp only [↓reduceIte, mul_one] at hc_eq
                        have hsub : (⟨(M'.polyToF num).coeff (M'.polyToF num).natDegree, hnum_R _⟩ : R') =
                            ⟨(M'.polyToF tailNum).coeff (M'.polyToF num).natDegree, htail_R _⟩ + ⟨M'.toF lc, hlc_R⟩ := Subtype.ext hc_eq
                        rw [hsub, map_add, hlc0, add_zero]
                      · simp only [hj, ↓reduceIte, mul_zero, add_zero] at hc_eq
                        exact congr_arg φ' (Subtype.ext hc_eq)
                    rw [← hpoly_eq]; exact hnum_ev0
                  have htailD_ev0 : (polyMapSubring φ''' (M'''.polyToF tailD) htailD_R).eval
                      (frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0)) = 0 := by
                    have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
                        frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
                      rw [frobPowK_add, add_comm]
                    rw [htail_eq, harg,
                      polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK htail_R (frobPowK eng.charP e_base (a 0)),
                      htail_ev0]
                    exact (frobPowK_eq_zero_iff hcharK _ 0).mpr rfl
                  have hdenD_ev_ne : (polyMapSubring φ''' (M'''.polyToF denD) hdenD_R).eval
                      (frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0)) ≠ 0 := by
                    have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
                        frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
                      rw [frobPowK_add, add_comm]
                    rw [hden_eq, harg,
                      polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK hden_R' (frobPowK eng.charP e_base (a 0))]
                    intro h0
                    have h1 := (frobPowK_eq_zero_iff hcharK _ _).mp h0
                    exact hden_ev0 h1
                  have hpf_lt : (polyTrim (B'''.field eng.K₀) tailD).length + 1 ≤ polyFuel := by
                    have h1 := polyTrim_length_le (K_c := B'''.field eng.K₀) tailD
                    have h2 : tailNum.length < numT.length := htail_spec.1
                    have h3 : tailD.length = tailNum.length := hlen_tailD
                    have h4 : numT.length + 1 ≤ polyFuel + 1 := hpf_fuel
                    omega
                  have hdim3_ok : s'''.dim + 1 ≤ dimFuel := by
                    have h1 : s'''.dim ≤ s''.dim := hdim3_le
                    omega
                  have hih := (ihDim polyFuel B''' hB'''_wf tailD denD _ nz''' htailD_v hdenD_v hnz'''_v hM_char0).2 K bound hK hq_le a
                  obtain ⟨br, hbr_q, rest⟩ := hih.2 hdim3_ok hpf_lt hsp''' htdef''' hnz'''_ok htailD_def hdenD_def
                    ⟨htailD_R, htailD_ev0⟩ ⟨hdenD_R, hdenD_ev_ne⟩
                  refine ⟨br, List.mem_append_left _ (List.mem_append_right _ ?_), rest⟩
                  exact concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, hbr_q⟩⟩
                · -- Completeness Cases 2 & 3: `φ'(lc) ≠ 0`
                  by_cases hbad_d : ∃ d ∈ allGDens, ElemDefinedAt engM hK B' (a ∘ Fin.succ) d ∧
                      ∃ hd : M'.toF d ∈ R', φ' ⟨M'.toF d, hd⟩ = 0
                  · -- Completeness Case 2: some `d ∈ allGDens` is defined and vanishes → Branch 3 (`denPair`)!
                    obtain ⟨d, hd_mem, hd_def, hd_zero⟩ := hbad_d
                    have hd_ok := hallGDens_v d hd_mem
                    have hrecD := hrec B' hB' d hd_ok.1
                    have hp_mem := List.mem_map_of_mem (f := fun d =>
                      let recD := recBase B' d
                      let sub := concatWithH <| recD.2.map fun ⟨s'', B'', nz''⟩ =>
                        let ref := refineEval2Fuel eng recBase B' numT den extraNZ (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                        let sub2 := concatWithH <| ref.2.map fun ⟨_, B''', nz''', numD, denD⟩ =>
                          let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                          restrictFreePolyZero eng recBase dimFuel (numD.length + 1) B''' numD denD (e_base + M''') nz'''
                        (max ref.1 sub2.1, sub2.2)
                      (max recD.1 sub.1, sub.2)) hd_mem
                    have hp_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hdenPair_le
                    have hrecD_le : _ ≤ bound := le_trans (le_max_left _ _) hp_le
                    have hsub1_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
                    obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, F_b, _, M_b, hB_b, R_b, φ_b, hsp_b, htdef_b, hnz_b_ok⟩ :=
                      (hrecD.2 K bound hK hrecD_le (a ∘ Fin.succ)).2 hsp' htdef' hd_def hd_zero
                    obtain ⟨_, hdim_lt, F_b', _, M_b', hB_b', hnz_b_v⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
                    obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_b hB_b'
                    have hdim_lt' : s''.dim < s'.dim := hdim_lt hd_ok.2
                    have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
                      rcases List.mem_singleton.mp hanc with rfl
                      exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b_v w hw).1⟩
                    have hq_mem := List.mem_map_of_mem (f := fun (x : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)) =>
                      let ref := refineEval2Fuel eng recBase B' numT den extraNZ (x.1.dim + 1) x.2.1 [x]
                      let sub2 := concatWithH <| ref.2.map fun ⟨_, B''', nz''', numD, denD⟩ =>
                        let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                        restrictFreePolyZero eng recBase dimFuel (numD.length + 1) B''' numD denD (e_base + M''') nz'''
                      (max ref.1 sub2.1, sub2.2)) hB''_mem
                    have hq_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hq_mem) hsub1_le
                    have href_le : _ ≤ bound := le_trans (le_max_left _ _) hq_le
                    have hsub2_le : _ ≤ bound := le_trans (le_max_right _ _) hq_le
                    have href_spec := refineEval2Fuel_spec hrec B' hB' numT den extraNZ
                      hnumT_v hden_v (fun w hw => (hextra_v w hw).1) (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
                    obtain ⟨⟨s''', B''', nz''', numD, denD⟩, href_mem, F''', _, M''', hB'''_wf, R''', φ''', hsp''',
                        htdef''', hnz'''_ok, hnumD_def, hdenD_def, hnumD_R, hnumT_R, hdenD_R, hden_R', hnum_eq, hden_eq⟩ :=
                      (href_spec.2 K bound hK href_le (a ∘ Fin.succ)).2 (le_refl _) hsp_b htdef_b hsp'
                        (fun anc hanc => by rcases List.mem_singleton.mp hanc with rfl; exact ⟨F_b, inferInstance, M_b, hB_b, R_b, φ_b, hsp_b, hnz_b_ok⟩)
                        hnumT_def hden_def hextra_ok
                    obtain ⟨hdim3_le, _, _, F3', _, M3', hB3', hnz'''_v, hnumD_v, hdenD_v⟩ :=
                      href_spec.1 ⟨s''', B''', nz''', numD, denD⟩ href_mem
                    obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'''_wf hB3'
                    have hr_mem := List.mem_map_of_mem (f := fun ⟨_, B''', nz''', numD, denD⟩ =>
                      let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                      restrictFreePolyZero eng recBase dimFuel (numD.length + 1) B''' numD denD (e_base + M''') nz''') href_mem
                    have hr_le : _ ≤ bound := le_trans (concatWithH_le hr_mem) hsub2_le
                    have hM_char0 : eng.charP = 0 → e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow) = 0 :=
                      fun h0 => by simp [he_char0 h0, h0]
                    have hnumD_ev0 : (polyMapSubring φ''' (M'''.polyToF numD) hnumD_R).eval
                        (frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0)) = 0 := by
                      have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
                          frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
                        rw [frobPowK_add, add_comm]
                      rw [hnum_eq, harg,
                        polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK hnumT_R (frobPowK eng.charP e_base (a 0))]
                      have h1 : polyMapSubring φ' (M'.polyToF numT) hnumT_R = polyMapSubring φ' (M'.polyToF num) hnum_R := by
                        ext j; change (polyMapSubring φ' _ hnumT_R).coeff j = (polyMapSubring φ' _ hnum_R).coeff j
                        rw [polyMapSubring_coeff, polyMapSubring_coeff]
                        exact congr_arg φ' (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq))
                      rw [h1, hnum_ev0]; exact (frobPowK_eq_zero_iff hcharK _ 0).mpr rfl
                    have hdenD_ev_ne : (polyMapSubring φ''' (M'''.polyToF denD) hdenD_R).eval
                        (frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0)) ≠ 0 := by
                      have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
                          frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
                        rw [frobPowK_add, add_comm]
                      rw [hden_eq, harg,
                        polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK hden_R' (frobPowK eng.charP e_base (a 0))]
                      intro h0; exact hden_ev0 ((frobPowK_eq_zero_iff hcharK _ _).mp h0)
                    have hpf_ok : (polyTrim (B'''.field eng.K₀) numD).length + 1 ≤ numD.length + 1 :=
                      Nat.succ_le_succ (polyTrim_length_le numD)
                    have hdim3_ok : s'''.dim + 1 ≤ dimFuel := by
                      have h1 : s'''.dim ≤ s''.dim := hdim3_le
                      omega
                    have hih := (ihDim (numD.length + 1) B''' hB'''_wf numD denD _ nz''' hnumD_v hdenD_v hnz'''_v hM_char0).2 K bound hK hr_le a
                    obtain ⟨br, hbr_r, rest⟩ := hih.2 hdim3_ok hpf_ok hsp''' htdef''' hnz'''_ok hnumD_def hdenD_def
                      ⟨hnumD_R, hnumD_ev0⟩ ⟨hdenD_R, hdenD_ev_ne⟩
                    refine ⟨br, List.mem_append_right _ ?_, rest⟩
                    exact concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, concatWithH_mem.mpr ⟨_, hr_mem, hbr_r⟩⟩⟩
                  · -- Completeness Case 3: `φ'(lc) ≠ 0` and no `d ∈ allGDens` vanishes → Branch 1 (`algBranches`)!
                    push Not at hbad_d
                    have hfac_def : ∀ ge ∈ factors,
                        (∀ c ∈ ge.1, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) ∧
                        (∀ c ∈ polyMod K' (polyFrobPow K' eng.charP ge.2 den) ge.1, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) := by
                      intro ⟨g0, fpow0⟩ hf0
                      have hg_ok := hsep.1 (g0, fpow0) hf0
                      have hfp_v := (polyFrobPow_spec M' eng.charP fpow0 hden_v).1
                      have hdm_v := (M'.polyMod_spec hfp_v hg_ok.1 hg_ok.2.1.ne_zero).1
                      have had_mem : (g0, fpow0, polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0) ∈ algData :=
                        List.mem_map_of_mem hf0
                      have hh_ad := halgData_h_le _ had_mem
                      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
                      · rcases elemDefinedAt_or_exists_denom_zero hsp' c (hg_ok.1 c hc)
                            (le_trans (polyHeightTower_spec hc) hh_ad.1) with hdef | ⟨d, hd, hd_def, hd_R, hd_z⟩
                        · exact hdef
                        · exfalso; exact hbad_d d (List.mem_flatMap.mpr ⟨_, had_mem, List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩) hd_def hd_R hd_z
                      · rcases elemDefinedAt_or_exists_denom_zero hsp' c (hdm_v c hc)
                            (le_trans (polyHeightTower_spec hc) hh_ad.2) with hdef | ⟨d, hd, hd_def, hd_R, hd_z⟩
                        · exact hdef
                        · exfalso; exact hbad_d d (List.mem_flatMap.mpr ⟨_, had_mem, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)⟩) hd_def hd_R hd_z
                    have hfac_R : ∀ ge ∈ factors, ∀ j, (M'.polyToF ge.1).coeff j ∈ R' := by
                      intro ge hge j; rw [M'.polyToF_coeff]
                      by_cases hj : j < ge.1.length
                      · rw [List.getElem?_eq_getElem hj]
                        exact ElemDefinedAt.mem_subring hsp' ((hfac_def ge hge).1 _ (List.getElem_mem hj))
                      · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
                    have hnumT_R : ∀ j, (M'.polyToF numT).coeff j ∈ R' := fun j => by rw [hnumT_eq]; exact hnum_R j
                    have hlc_ne_lead : φ' ⟨(M'.polyToF numT).leadingCoeff, hnumT_R (M'.polyToF numT).natDegree⟩ ≠ 0 := by
                      have heq_lc : (M'.polyToF numT).leadingCoeff = M'.toF lc := by
                        have h1 := hlc_spec.2
                        rw [Polynomial.leadingCoeff] at h1 ⊢
                        rw [hnumT_eq]; exact h1.symm
                      have hsub : (⟨(M'.polyToF numT).leadingCoeff, hnumT_R (M'.polyToF numT).natDegree⟩ : R') = ⟨M'.toF lc, hlc_R⟩ :=
                        Subtype.ext heq_lc
                      rw [hsub]; exact hlc0
                    have hnumT_ev0 : (polyMapSubring φ' (M'.polyToF numT) hnumT_R).eval (frobPowK eng.charP e_base (a 0)) = 0 := by
                      have h1 : polyMapSubring φ' (M'.polyToF numT) hnumT_R = polyMapSubring φ' (M'.polyToF num) hnum_R := by
                        ext j; change (polyMapSubring φ' _ hnumT_R).coeff j = (polyMapSubring φ' _ hnum_R).coeff j
                        rw [polyMapSubring_coeff, polyMapSubring_coeff]
                        exact congr_arg φ' (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq))
                      rw [h1]; exact hnum_ev0
                    obtain ⟨⟨g0, fpow0⟩, hf0, hg0_root⟩ :=
                      (sepDecompTower_eval_iff engM hK hsp' hnumT_v hnumT_nz hnumT_R hlc_ne_lead hfac_R
                        (frobPowK eng.charP e_base (a 0))).mp hnumT_ev0
                    have hg0_root' : (polyMapSubring φ' (M'.polyToF g0) (hfac_R (g0, fpow0) hf0)).eval
                        (frobPowK eng.charP (e_base + fpow0) (a 0)) = 0 := by
                      have harg : frobPowK eng.charP (e_base + fpow0) (a 0) =
                          frobPowK eng.charP fpow0 (frobPowK eng.charP e_base (a 0)) := by
                        rw [frobPowK_add, add_comm]
                      rw [harg]; exact hg0_root
                    have hg_ok := hsep.1 (g0, fpow0) hf0
                    haveI : Fact (Irreducible (M'.polyToF g0)) := ⟨hg_ok.2.2.1⟩
                    let denMod := polyMod K' (polyFrobPow K' eng.charP fpow0 den) g0
                    have hfp_spec := polyFrobPow_spec M' eng.charP fpow0 hden_v
                    have hdm_spec := M'.polyMod_spec hfp_spec.1 hg_ok.1 hg_ok.2.1.ne_zero
                    have hdm_R : ∀ j, (M'.polyToF denMod).coeff j ∈ R' := by
                      intro j; rw [M'.polyToF_coeff]
                      by_cases hj : j < denMod.length
                      · rw [List.getElem?_eq_getElem hj]
                        exact ElemDefinedAt.mem_subring hsp' ((hfac_def (g0, fpow0) hf0).2 _ (List.getElem_mem hj))
                      · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
                    have hfp_R : ∀ j, (M'.polyToF (polyFrobPow K' eng.charP fpow0 den)).coeff j ∈ R' := by
                      intro j; rw [hfp_spec.2]
                      split_ifs
                      · exact hden_R j
                      · exact R'.pow_mem (hden_R j) _
                    have hdm_ev_ne : (polyMapSubring φ' (M'.polyToF denMod) hdm_R).eval
                        (frobPowK eng.charP (e_base + fpow0) (a 0)) ≠ 0 := by
                      obtain ⟨q, hdiv_eq⟩ := hdm_spec.2.1
                      have hg_lift_mon : (polyLiftSubring (M'.polyToF g0) (hfac_R (g0, fpow0) hf0)).Monic := by
                        have h1 := polyLiftSubring_map_subtype (M'.polyToF g0) (hfac_R (g0, fpow0) hf0)
                        have hdeg : (polyLiftSubring (M'.polyToF g0) (hfac_R (g0, fpow0) hf0)).natDegree = (M'.polyToF g0).natDegree := by
                          rw [← Polynomial.natDegree_map_eq_of_injective (f := R'.subtype) Subtype.val_injective, h1]
                        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
                        apply Subtype.ext; change R'.subtype ((polyLiftSubring (M'.polyToF g0) (hfac_R (g0, fpow0) hf0)).coeff (M'.polyToF g0).natDegree) = 1
                        rw [← Polynomial.coeff_map, h1]; exact hg_ok.2.1.leadingCoeff
                      have hq_R : ∀ j, q.coeff j ∈ R' := by
                        set fL := polyLiftSubring (M'.polyToF (polyFrobPow K' eng.charP fpow0 den)) hfp_R -
                          polyLiftSubring (M'.polyToF denMod) hdm_R
                        set gL := polyLiftSubring (M'.polyToF g0) (hfac_R (g0, fpow0) hf0)
                        have hdiv_map : (fL /ₘ gL).map R'.subtype = q := by
                          have hmod0 : (fL %ₘ gL).map R'.subtype = 0 := by
                            rw [Polynomial.map_modByMonic R'.subtype hg_lift_mon,
                              Polynomial.map_sub, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
                              polyLiftSubring_map_subtype, Polynomial.modByMonic_eq_zero_iff_dvd hg_ok.2.1]
                            exact ⟨q, by rw [hdiv_eq, add_sub_cancel_right, mul_comm]⟩
                          have h1 := congr_arg (Polynomial.map R'.subtype) (Polynomial.modByMonic_add_div fL gL)
                          rw [Polynomial.map_add, Polynomial.map_mul, hmod0, zero_add,
                            Polynomial.map_sub, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
                            polyLiftSubring_map_subtype] at h1
                          have h2 : M'.polyToF g0 * ((fL /ₘ gL).map R'.subtype - q) = 0 := by
                            rw [mul_sub, h1, hdiv_eq, add_sub_cancel_right, mul_comm, sub_self]
                          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg_ok.2.1.ne_zero)
                        intro j; rw [← hdiv_map, Polynomial.coeff_map]; exact ((fL /ₘ gL).coeff j).2
                      have hmap_div : polyMapSubring φ' (M'.polyToF (polyFrobPow K' eng.charP fpow0 den)) hfp_R =
                          polyMapSubring φ' q hq_R * polyMapSubring φ' (M'.polyToF g0) (hfac_R (g0, fpow0) hf0) +
                          polyMapSubring φ' (M'.polyToF denMod) hdm_R := by
                        have hlift : polyLiftSubring (M'.polyToF (polyFrobPow K' eng.charP fpow0 den)) hfp_R =
                            polyLiftSubring q hq_R * polyLiftSubring (M'.polyToF g0) (hfac_R (g0, fpow0) hf0) +
                            polyLiftSubring (M'.polyToF denMod) hdm_R := by
                          apply Polynomial.map_injective R'.subtype Subtype.val_injective
                          rw [Polynomial.map_add, Polynomial.map_mul, polyLiftSubring_map_subtype,
                            polyLiftSubring_map_subtype, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype, hdiv_eq]
                        unfold polyMapSubring; rw [hlift, Polynomial.map_add, Polynomial.map_mul]
                      have hev_eq : (polyMapSubring φ' (M'.polyToF denMod) hdm_R).eval (frobPowK eng.charP (e_base + fpow0) (a 0)) =
                          frobPowK eng.charP fpow0 ((polyMapSubring φ' (M'.polyToF den) hden_R).eval (frobPowK eng.charP e_base (a 0))) := by
                        have h1 := congr_arg (Polynomial.eval (frobPowK eng.charP (e_base + fpow0) (a 0))) hmap_div
                        rw [Polynomial.eval_add, Polynomial.eval_mul, hg0_root', mul_zero, zero_add] at h1
                        have harg : frobPowK eng.charP (e_base + fpow0) (a 0) =
                            frobPowK eng.charP fpow0 (frobPowK eng.charP e_base (a 0)) := by
                          rw [frobPowK_add, add_comm]
                        rw [← h1, harg]
                        exact polyMapSubring_frobPow_eval φ' hcharK fpow0 hden_v hden_R hfp_R (frobPowK eng.charP e_base (a 0))
                      rw [hev_eq]
                      intro h0; exact hden_ev0 ((frobPowK_eq_zero_iff hcharK fpow0 _).mp h0)
                    have hdm_nz : M'.polyToF denMod ≠ 0 := by
                      intro h0; apply hdm_ev_ne
                      have hp0 : polyMapSubring φ' (M'.polyToF denMod) hdm_R = 0 := by
                        ext j; change (polyMapSubring φ' _ hdm_R).coeff j = 0
                        rw [polyMapSubring_coeff, show (⟨(M'.polyToF denMod).coeff j, hdm_R j⟩ : R') = 0 from Subtype.ext (by simp [h0]), map_zero]
                      rw [hp0, Polynomial.eval_zero]
                    have hdm_isZero_f : polyIsZero K' denMod = false :=
                      Bool.eq_false_iff.mpr ((M'.polyIsZero_iff hdm_spec.1).not.mpr hdm_nz)
                    let gDens := polyDenoms eng.K₀ B' g0 ++ polyDenoms eng.K₀ B' denMod
                    let nzG : List (Poly (s'.Elem α₀)) := polyC K' lc :: denMod :: (gDens ++ extraNZ).map (B'.liftAlg eng.K₀)
                    have hbr_mem : (⟨.alg s', .alg B' g0 (e_base + fpow0), nzG⟩ :
                        Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) ∈ algBranches := by
                      refine List.mem_filterMap.mpr ⟨(g0, fpow0, denMod), List.mem_map_of_mem hf0, ?_⟩
                      dsimp only; simp only [hdm_isZero_f, Bool.false_eq_true, ↓reduceIte]; rfl
                    have hwf_alg : TowerWF M₀ (.alg B' g0 (e_base + fpow0)) (AdjoinRoot (M'.polyToF g0))
                        (M'.extFieldModel g0 hg_ok.1) :=
                      TowerWF.alg hB' hg_ok.1 hg_ok.2.1 hg_ok.2.2.1 hg_ok.2.2.2 (e_base + fpow0)
                    refine ⟨⟨.alg s', .alg B' g0 (e_base + fpow0), nzG⟩,
                      List.mem_append_left _ (List.mem_append_left _ hbr_mem),
                      AdjoinRoot (M'.polyToF g0), inferInstance, M'.extFieldModel g0 hg_ok.1, hwf_alg,
                      specLocSubring (adjoinRootSpecHom φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root'),
                      specLocHom (adjoinRootSpecHom φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root'),
                      TowerSpec.alg (hg_irred := hg_ok.2.2.1) (hg_sep := hg_ok.2.2.2) hsp' (hfac_R (g0, fpow0) hf0) hg0_root', ⟨htdef', (hfac_def (g0, fpow0) hf0).1⟩, fun v hv => ?_⟩
                    rcases List.mem_cons.mp hv with rfl | hv
                    · refine ⟨elemDefinedAt_liftAlg B' g0 (e_base + fpow0) a hlc_def, ?_⟩
                      obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root' hlc_R
                      obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root') h_of_R
                      have htoF_lc : (M'.extFieldModel g0 hg_ok.1).toF (polyC K' lc) = AdjoinRoot.of (M'.polyToF g0) (M'.toF lc) := by
                        change AdjoinRoot.mk (M'.polyToF g0) (M'.polyToF (polyC K' lc)) = _
                        rw [M'.polyToF_C hlc_spec.1, AdjoinRoot.mk_C]
                      exact ⟨htoF_lc.symm ▸ h_loc_R, by simpa [htoF_lc, h_loc_eq, h_of_eq] using hlc0⟩
                    · rcases List.mem_cons.mp hv with rfl | hv
                      · refine ⟨(hfac_def (g0, fpow0) hf0).2, ?_⟩
                        obtain ⟨h_mk_R, h_mk_eq⟩ := adjoinRootSpecHom_mk φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root' hdm_R
                        obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root') h_mk_R
                        exact ⟨h_loc_R, fun h0 => hdm_ev_ne (h_mk_eq.symm.trans (h_loc_eq.symm.trans h0))⟩
                      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
                        have hw_ok : M'.valid w ∧ ElemDefinedAt engM hK B' (a ∘ Fin.succ) w ∧
                            ∃ hw_R : M'.toF w ∈ R', φ' ⟨M'.toF w, hw_R⟩ ≠ 0 := by
                          rcases List.mem_append.mp hw with hw1 | hw2
                          · rcases List.mem_append.mp hw1 with hw1a | hw1b
                            · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw1a
                              exact ⟨(elemDenoms_valid hB' c (hg_ok.1 c hc) w hd').1,
                                elemDenoms_of_elemDefinedAt hsp' c (hg_ok.1 c hc) ((hfac_def (g0, fpow0) hf0).1 c hc) w hd'⟩
                            · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw1b
                              exact ⟨(elemDenoms_valid hB' c (hdm_spec.1 c hc) w hd').1,
                                elemDenoms_of_elemDefinedAt hsp' c (hdm_spec.1 c hc) ((hfac_def (g0, fpow0) hf0).2 c hc) w hd'⟩
                          · exact ⟨(hextra_v w hw2).1, hextra_ok w hw2⟩
                        refine ⟨elemDefinedAt_liftAlg B' g0 (e_base + fpow0) a hw_ok.2.1, ?_⟩
                        obtain ⟨hw_R, hw_ne⟩ := hw_ok.2.2
                        obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root' hw_R
                        obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg_ok.2.1 (hfac_R (g0, fpow0) hf0) hg0_root') h_of_R
                        have htoF_w : (M'.extFieldModel g0 hg_ok.1).toF (B'.liftAlg eng.K₀ w) =
                            AdjoinRoot.of (M'.polyToF g0) (M'.toF w) := by
                          change AdjoinRoot.mk (M'.polyToF g0) (M'.polyToF (polyC K' w)) = _
                          rw [M'.polyToF_C hw_ok.1, AdjoinRoot.mk_C]
                        exact ⟨htoF_w.symm ▸ h_loc_R, by simpa [htoF_w, h_loc_eq, h_of_eq] using hw_ne⟩

/-! ## Section 4: `restrictAlgPolyZero_spec` -/

private lemma refineEval2Fuel_natDegree_le {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀} {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase)
    {s_src : TowerShape n}
    (B_src : BaseTower α₀ s_src) {F_src : Type} [Field F_src]
    {M_src : CompFieldModel (B_src.field eng.K₀) F_src} (hB_src : TowerWF M₀ B_src F_src M_src)
    (p₁ p₂ : Poly (s_src.Elem α₀)) (ls : List (s_src.Elem α₀))
    (hp₁_v : M_src.PolyValid p₁) (hp₂_v : M_src.PolyValid p₂)
    (hls_v : ∀ w ∈ ls, M_src.valid w) :
    ∀ (dimFuel : ℕ) {s_dst : TowerShape n} (B_dst : BaseTower α₀ s_dst)
      {F_dst : Type} [Field F_dst] {M_dst : CompFieldModel (B_dst.field eng.K₀) F_dst}
      (_hB_dst : TowerWF M₀ B_dst F_dst M_dst)
      (ancestors : List (Σ s_i : TowerShape n, BaseTower α₀ s_i × List (s_i.Elem α₀))),
      AncestorsWF M₀ ancestors →
      ∀ br ∈ (refineEval2Fuel eng recBase B_src p₁ p₂ ls dimFuel B_dst ancestors).2,
        ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''},
          TowerWF M₀ br.2.1 F'' M'' →
          (M''.polyToF br.2.2.2.1).natDegree ≤ (M_src.polyToF p₁).natDegree := by
  intro dimFuel
  induction dimFuel with
  | zero => intro _ _ _ _ _ _ _ _ br hbr; simp [refineEval2Fuel] at hbr
  | succ dimFuel ih =>
      intro s_dst B_dst F_dst _ M_dst hB_dst ancestors hanc_wf br hbr F'' _ M'' hB''
      unfold refineEval2Fuel at hbr; dsimp only at hbr
      cases he1 : evalPolyInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) p₁ with
      | none => rw [he1] at hbr; simp at hbr
      | some ev1 =>
        rcases ev1 with ⟨p₁D, d1⟩
        cases he2 : evalPolyInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) p₂ with
        | none => rw [he1, he2] at hbr; simp at hbr
        | some ev2 =>
          rcases ev2 with ⟨p₂D, d2⟩
          cases he3 : evalListInTower eng.K₀ B_dst (B_src.varsForSrc eng.K₀ eng.charP B_dst) ls with
          | none => rw [he1, he2, he3] at hbr; simp at hbr
          | some ev3 =>
            rcases ev3 with ⟨lsD, d3⟩
            cases he4 : evalAncestorsNZ eng B_dst ancestors with
            | none => rw [he1, he2, he3, he4] at hbr; simp at hbr
            | some ev4 =>
              rcases ev4 with ⟨ancD, d4⟩
              rw [he1, he2, he3, he4] at hbr; dsimp only at hbr
              split_ifs at hbr with hany0
              · simp at hbr
              · rcases List.mem_cons.mp hbr with rfl | hbad
                · obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' hB_dst
                  exact evalPolyInTower_natDegree_le hB'' hB_src (varsForSrc_valid eng.charP B_src hB'') hp₁_v he1
                · obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbad
                  obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
                  have hvars_v := varsForSrc_valid eng.charP B_src hB_dst
                  have hp1_wf := evalPolyInTower_valid_wf hB_dst hB_src hvars_v hp₁_v he1
                  have hp2_wf := evalPolyInTower_valid_wf hB_dst hB_src hvars_v hp₂_v he2
                  have hp3_wf := evalListInTower_valid_wf hB_dst hB_src hvars_v hls_v he3
                  have hp4_wf := evalAncestorsNZ_valid_wf hB_dst hanc_wf he4
                  have hcore_v : ∀ v ∈ ancD ++ lsD ++ d1 ++ d2 ++ d3 ++ d4, M_dst.valid v := by
                    intro v hv; simp only [List.mem_append] at hv
                    rcases hv with ((((h | h) | h) | h) | h) | h
                    · exact hp4_wf.1 v h
                    · exact hp3_wf.1 v h
                    · exact (hp1_wf.2 v h).1
                    · exact (hp2_wf.2 v h).1
                    · exact (hp3_wf.2 v h).1
                    · exact (hp4_wf.2 v h).1
                  have hd_v : M_dst.valid d := by
                    have hd1 := (List.mem_filter.mp hd_mem).1
                    rcases List.mem_append.mp hd1 with h12 | h3
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp h1
                        exact (elemDenoms_valid hB_dst c (hp1_wf.1 c hc) d hd').1
                      · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp h2
                        exact (elemDenoms_valid hB_dst c (hp2_wf.1 c hc) d hd').1
                    · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp h3
                      exact (elemDenoms_valid hB_dst c (hcore_v c hc) d hd').1
                  obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
                  obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
                  obtain ⟨_, _, F_b, _, M_b, hB_b, hnz_b⟩ := (hrec B_dst hB_dst d hd_v).1 ⟨s'', B'', nz''⟩ hB''_mem
                  have hanc_wf' : AncestorsWF M₀ (⟨s'', B'', nz''⟩ :: ancestors) := fun anc hanc => by
                    rcases List.mem_cons.mp hanc with rfl | hanc'
                    · exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b w hw).1⟩
                    · exact hanc_wf anc hanc'
                  exact ih B'' hB_b (⟨s'', B'', nz''⟩ :: ancestors) hanc_wf' br hbr_q hB''

set_option maxHeartbeats 2400000 in
/-- Specification of `restrictAlgPolyZero`: WF + dim bound + Soundness + Completeness. -/
lemma restrictAlgPolyZero_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} {engM : TowerEngineModel eng F₀ M₀} {n : ℕ}
    {recBase : {s' : TowerShape n} → (B' : BaseTower α₀ s') → s'.Elem α₀ →
      ℕ × List (Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀))}
    (hrec : RecBaseSpec engM recBase) :
    ∀ (dimFuel : ℕ) {s' : TowerShape n} (B' : BaseTower α₀ s')
      {F' : Type} [Field F'] {M' : CompFieldModel (B'.field eng.K₀) F'}
      (hB' : TowerWF M₀ B' F' M')
      (g e : Poly (s'.Elem α₀)) (e_base : ℕ) (extraNZ : List (s'.Elem α₀)),
      M'.PolyValid g → M'.PolyValid e →
      (∀ w ∈ extraNZ, M'.valid w ∧ M'.toF w ≠ 0) →
      let out := restrictAlgPolyZero eng recBase dimFuel B' g e e_base extraNZ
      -- (1) Well-formedness and dimension bound:
      (∀ br ∈ out.2,
        br.1.dim ≤ s'.dim ∧
        (1 ≤ (M'.polyToF g).natDegree → M'.polyToF e ≠ 0 →
          polyDeg (B'.field eng.K₀) (polyExtGcd (B'.field eng.K₀) g e).1 = 0 → br.1.dim < s'.dim) ∧
        ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F''),
          TowerWF M₀ br.2.1 F'' M'' ∧ ∀ v ∈ br.2.2, M''.valid v ∧ M''.toF v ≠ 0) ∧
      -- (2) Soundness & Completeness:
      (∀ (K : Type) [Field K] [Fintype K] (bound : ℕ) (hK : engM.validFinField K bound),
        out.1 ≤ bound →
        ∀ (a : Fin (n + 1) → K),
          -- Soundness:
          (∀ br ∈ out.2,
            ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
              {hB'' : TowerWF M₀ br.2.1 F'' M''} {R'' : Subring F''} {φ'' : R'' →+* K},
              TowerSpec engM hK hB'' a R'' φ'' →
              (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
              ∃ (R' : Subring F') (φ' : R' →+* K),
                TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
                (∀ w ∈ extraNZ, ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0) ∧
                (∀ (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R'),
                  (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e_base (a 0)) = 0) ∧
                (∀ (he_R : ∀ j, (M'.polyToF e).coeff j ∈ R'),
                  (polyMapSubring φ' (M'.polyToF e) he_R).eval (frobPowK eng.charP e_base (a 0)) = 0)) ∧
          -- Completeness:
          (s'.dim + 1 ≤ dimFuel →
            ∀ {R' : Subring F'} {φ' : R' →+* K},
              TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' →
              TowerDefinedAt engM hK B' (a ∘ Fin.succ) →
              (∀ w ∈ extraNZ, ElemDefinedAt engM hK B' (a ∘ Fin.succ) w ∧
                ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0) →
              (∀ c ∈ g, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) →
              (∀ c ∈ e, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) →
              1 ≤ (M'.polyToF g).natDegree →
              (∃ hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R',
                φ' ⟨(M'.polyToF g).leadingCoeff, hg_R (M'.polyToF g).natDegree⟩ ≠ 0 ∧
                (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e_base (a 0)) = 0) →
              (∃ he_R : ∀ j, (M'.polyToF e).coeff j ∈ R',
                (polyMapSubring φ' (M'.polyToF e) he_R).eval (frobPowK eng.charP e_base (a 0)) = 0) →
              ∃ br ∈ out.2,
                ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F'')
                  (hB'' : TowerWF M₀ br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                  TowerSpec engM hK hB'' a R'' φ'' ∧
                  TowerDefinedAt engM hK br.2.1 a ∧
                  ∀ v ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a v ∧
                    ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0)) := by
  intro dimFuel
  induction dimFuel with
  | zero =>
      intro s' B' F' _ M' hB' g e e_base extraNZ _ _ _
      exact ⟨fun _ h => by simp [restrictAlgPolyZero] at h,
        fun K _ _ bound hK _ a => ⟨fun _ h => by simp [restrictAlgPolyZero] at h, fun hdim => by omega⟩⟩
  | succ dimFuel ih =>
      intro s' B' F' _ M' hB' g e e_base extraNZ hg_v he_v hextra_v
      let K' := B'.field eng.K₀
      have hgcd_spec := M'.polyExtGcd_spec hg_v he_v
      rcases hgcd_eq : polyExtGcd K' g e with ⟨h, u, v⟩
      rw [hgcd_eq] at hgcd_spec
      rcases hgcd_spec with ⟨hh_v, hu_v, hv_v, hbez, hh_dvd_g, hh_dvd_e, hh_univ, hh_mon_imp⟩
      let hHere := max (max (towerHeight eng.elemHeight B') (listHeightTower eng.elemHeight extraNZ))
        (max (max (polyHeightTower eng.elemHeight g) (polyHeightTower eng.elemHeight e))
             (max (polyHeightTower eng.elemHeight h)
                  (max (polyHeightTower eng.elemHeight u) (polyHeightTower eng.elemHeight v))))
      let recurseOn (cands : List (s'.Elem α₀)) :
          ℕ × List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) :=
        concatWithH <|
          cands.map fun d =>
            let recD := recBase B' d
            let sub := concatWithH <|
              recD.2.map fun ⟨s'', B'', nz''⟩ =>
                let ref := refineEval2Fuel eng recBase B' g e extraNZ (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
                let sub2 := concatWithH <|
                  ref.2.map fun ⟨_, B''', nz''', gD, eD⟩ =>
                    let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
                    restrictAlgPolyZero eng recBase dimFuel B''' gD eD (e_base + M''') nz'''
                (max ref.1 sub2.1, sub2.2)
            (max recD.1 sub.1, sub.2)
      -- Reusable WF, Soundness, and Completeness helpers for `recurseOn cands`:
      have hrecOn_wf : ∀ (cands : List (s'.Elem α₀)), (∀ d ∈ cands, M'.valid d) →
          ∀ br ∈ (recurseOn cands).2,
            br.1.dim ≤ s'.dim ∧
            ((∀ d ∈ cands, M'.toF d ≠ 0) → br.1.dim < s'.dim) ∧
            ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F''),
              TowerWF M₀ br.2.1 F'' M'' ∧ ∀ v ∈ br.2.2, M''.valid v ∧ M''.toF v ≠ 0 := by
        intro cands hcands_v br hbr
        obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbr
        obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
        have hrecD := hrec B' hB' d (hcands_v d hd_mem)
        obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
        obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
        obtain ⟨hdim2_le, hdim2_lt, F_b, _, M_b, hB_b, hnz_b⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
        have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
          rcases List.mem_singleton.mp hanc with rfl
          exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b w hw).1⟩
        have href_spec := refineEval2Fuel_spec hrec B' hB' g e extraNZ hg_v he_v (fun w hw => (hextra_v w hw).1)
          (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
        obtain ⟨r, hr_mem, hbr_r⟩ := concatWithH_mem.mp hbr_q
        obtain ⟨⟨s''', B''', nz''', gD, eD⟩, href_mem, rfl⟩ := List.mem_map.mp hr_mem
        obtain ⟨hdim3_le, _, _, F''', _, M''', hB'''_wf, hnz'''_v, hgD_v, heD_v⟩ :=
          href_spec.1 ⟨s''', B''', nz''', gD, eD⟩ href_mem
        have hih := (ih B''' hB'''_wf gD eD _ nz''' hgD_v heD_v hnz'''_v).1 br hbr_r
        have h1 : br.1.dim ≤ s'''.dim := hih.1
        have h2 : s'''.dim ≤ s''.dim := hdim3_le
        have h2' : s''.dim ≤ s'.dim := hdim2_le
        refine ⟨by omega, fun hnz => ?_, hih.2.2⟩
        have h3 : s''.dim < s'.dim := hdim2_lt (hnz d hd_mem)
        omega
      have hrecOn_sound : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
          {cands : List (s'.Elem α₀)}, (∀ d ∈ cands, M'.valid d) → (recurseOn cands).1 ≤ bound →
          ∀ (a : Fin (n + 1) → K), ∀ br ∈ (recurseOn cands).2,
            ∀ {F'' : Type} [Field F''] {M'' : CompFieldModel (br.2.1.field eng.K₀) F''}
              {hB'' : TowerWF M₀ br.2.1 F'' M''} {R'' : Subring F''} {φ'' : R'' →+* K},
              TowerSpec engM hK hB'' a R'' φ'' →
              (∀ v ∈ br.2.2, ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0) →
              ∃ (R' : Subring F') (φ' : R' →+* K),
                TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' ∧
                (∀ w ∈ extraNZ, ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0) ∧
                (∀ (hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R'),
                  (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e_base (a 0)) = 0) ∧
                (∀ (he_R : ∀ j, (M'.polyToF e).coeff j ∈ R'),
                  (polyMapSubring φ' (M'.polyToF e) he_R).eval (frobPowK eng.charP e_base (a 0)) = 0) := by
        intro K _ _ bound hK cands hcands_v hrec_le a br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
        have hcharK := engM.charP_K hK
        obtain ⟨p, hp_mem, hbr_p⟩ := concatWithH_mem.mp hbr
        obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hp_mem
        have hp_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hrec_le
        have hrecD_le : _ ≤ bound := le_trans (le_max_left _ _) hp_le
        have hsub1_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
        have hrecD := hrec B' hB' d (hcands_v d hd_mem)
        obtain ⟨q, hq_mem, hbr_q⟩ := concatWithH_mem.mp hbr_p
        obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, rfl⟩ := List.mem_map.mp hq_mem
        have hq_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hq_mem) hsub1_le
        have href_le : _ ≤ bound := le_trans (le_max_left _ _) hq_le
        have hsub2_le : _ ≤ bound := le_trans (le_max_right _ _) hq_le
        obtain ⟨_, _, F_b, _, M_b, hB_b, hnz_b⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
        have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
          rcases List.mem_singleton.mp hanc with rfl
          exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b w hw).1⟩
        have href_spec := refineEval2Fuel_spec hrec B' hB' g e extraNZ hg_v he_v (fun w hw => (hextra_v w hw).1)
          (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
        obtain ⟨r, hr_mem, hbr_r⟩ := concatWithH_mem.mp hbr_q
        obtain ⟨⟨s''', B''', nz''', gD, eD⟩, href_mem, rfl⟩ := List.mem_map.mp hr_mem
        have hr_le : _ ≤ bound := le_trans (concatWithH_le hr_mem) hsub2_le
        obtain ⟨_, _, _, F''', _, M''', hB'''_wf, hnz'''_v, hgD_v, heD_v⟩ :=
          href_spec.1 ⟨s''', B''', nz''', gD, eD⟩ href_mem
        have hih := (ih B''' hB'''_wf gD eD _ nz''' hgD_v heD_v hnz'''_v).2 K bound hK hr_le a
        obtain ⟨R''', φ''', hsp''', hnz'''_ok, hgD_zero, heD_zero⟩ := hih.1 br hbr_r hsp'' hnz''
        obtain ⟨R_b, φ_b, hsp_b, hanc_ok, hsrc_ok⟩ :=
          (href_spec.2 K bound hK href_le (a ∘ Fin.succ)).1 ⟨s''', B''', nz''', gD, eD⟩ href_mem hsp''' hnz'''_ok
        have hnz_b_ok : ∀ v ∈ nz'', ∃ hv : M_b.toF v ∈ R_b, φ_b ⟨M_b.toF v, hv⟩ ≠ 0 :=
          hanc_ok ⟨s'', B'', nz''⟩ (List.mem_singleton_self _) hsp_b
        obtain ⟨R', φ', hsp', _⟩ :=
          (hrecD.2 K bound hK hrecD_le (a ∘ Fin.succ)).1 ⟨s'', B'', nz''⟩ hB''_mem hsp_b hnz_b_ok
        obtain ⟨hextra_ok', hgD_R, hg_R0, heD_R, he_R0, hg_map_eq, he_map_eq⟩ := hsrc_ok hsp'
        have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
            frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
          rw [frobPowK_add, add_comm]
        refine ⟨R', φ', hsp', hextra_ok', fun hg_R => ?_, fun he_R => ?_⟩
        · have hgD_ev0 := hgD_zero hgD_R
          rw [hg_map_eq, harg, polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK hg_R0 (frobPowK eng.charP e_base (a 0))] at hgD_ev0
          have h0 := (frobPowK_eq_zero_iff hcharK _ _).mp hgD_ev0
          exact h0
        · have heD_ev0 := heD_zero heD_R
          rw [he_map_eq, harg, polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK he_R0 (frobPowK eng.charP e_base (a 0))] at heD_ev0
          have h0 := (frobPowK_eq_zero_iff hcharK _ _).mp heD_ev0
          exact h0
      have hrecOn_complete : ∀ {K : Type} [Field K] [Fintype K] {bound : ℕ} {hK : engM.validFinField K bound}
          {cands : List (s'.Elem α₀)}, (recurseOn cands).1 ≤ bound →
          s'.dim + 1 ≤ dimFuel + 1 →
          ∀ {a : Fin (n + 1) → K} {R' : Subring F'} {φ' : R' →+* K},
            TowerSpec engM hK hB' (a ∘ Fin.succ) R' φ' →
            TowerDefinedAt engM hK B' (a ∘ Fin.succ) →
            (∀ w ∈ extraNZ, ElemDefinedAt engM hK B' (a ∘ Fin.succ) w ∧
              ∃ hw : M'.toF w ∈ R', φ' ⟨M'.toF w, hw⟩ ≠ 0) →
            (∀ c ∈ g, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) →
            (∀ c ∈ e, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c) →
            1 ≤ (M'.polyToF g).natDegree →
            (∃ hg_R : ∀ j, (M'.polyToF g).coeff j ∈ R',
              φ' ⟨(M'.polyToF g).leadingCoeff, hg_R (M'.polyToF g).natDegree⟩ ≠ 0 ∧
              (polyMapSubring φ' (M'.polyToF g) hg_R).eval (frobPowK eng.charP e_base (a 0)) = 0) →
            (∃ he_R : ∀ j, (M'.polyToF e).coeff j ∈ R',
              (polyMapSubring φ' (M'.polyToF e) he_R).eval (frobPowK eng.charP e_base (a 0)) = 0) →
            (∃ d ∈ cands, M'.valid d ∧ M'.toF d ≠ 0 ∧ ElemDefinedAt engM hK B' (a ∘ Fin.succ) d ∧
              ∃ hd : M'.toF d ∈ R', φ' ⟨M'.toF d, hd⟩ = 0) →
            ∃ br ∈ (recurseOn cands).2,
              ∃ (F'' : Type) (_ : Field F'') (M'' : CompFieldModel (br.2.1.field eng.K₀) F'')
                (hB'' : TowerWF M₀ br.2.1 F'' M'') (R'' : Subring F'') (φ'' : R'' →+* K),
                TowerSpec engM hK hB'' a R'' φ'' ∧
                TowerDefinedAt engM hK br.2.1 a ∧
                ∀ v ∈ br.2.2, ElemDefinedAt engM hK br.2.1 a v ∧
                  ∃ hv : M''.toF v ∈ R'', φ'' ⟨M''.toF v, hv⟩ ≠ 0 := by
        intro K _ _ bound hK cands hrec_le hdim_fuel a R' φ' hsp' htdef' hextra_ok hg_def he_def hg_deg
          ⟨hg_R, hglc_ne, hg_ev0⟩ ⟨he_R, he_ev0⟩ ⟨d, hd_mem, hd_v, hd_nz, hd_def, hd_zero⟩
        have hcharK := engM.charP_K hK
        have hrecD := hrec B' hB' d hd_v
        have hp_mem := List.mem_map_of_mem (f := fun d =>
          let recD := recBase B' d
          let sub := concatWithH <| recD.2.map fun ⟨s'', B'', nz''⟩ =>
            let ref := refineEval2Fuel eng recBase B' g e extraNZ (s''.dim + 1) B'' [⟨s'', B'', nz''⟩]
            let sub2 := concatWithH <| ref.2.map fun ⟨_, B''', nz''', gD, eD⟩ =>
              let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
              restrictAlgPolyZero eng recBase dimFuel B''' gD eD (e_base + M''') nz'''
            (max ref.1 sub2.1, sub2.2)
          (max recD.1 sub.1, sub.2)) hd_mem
        have hp_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hp_mem) hrec_le
        have hrecD_le : _ ≤ bound := le_trans (le_max_left _ _) hp_le
        have hsub1_le : _ ≤ bound := le_trans (le_max_right _ _) hp_le
        obtain ⟨⟨s'', B'', nz''⟩, hB''_mem, F_b, _, M_b, hB_b, R_b, φ_b, hsp_b, htdef_b, hnz_b_ok⟩ :=
          (hrecD.2 K bound hK hrecD_le (a ∘ Fin.succ)).2 hsp' htdef' hd_def hd_zero
        obtain ⟨_, hdim_lt, F_b', _, M_b', hB_b', hnz_b_v⟩ := hrecD.1 ⟨s'', B'', nz''⟩ hB''_mem
        obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB_b hB_b'
        have hdim_lt' : s''.dim < s'.dim := hdim_lt hd_nz
        have hanc_wf : AncestorsWF M₀ [⟨s'', B'', nz''⟩] := fun anc hanc => by
          rcases List.mem_singleton.mp hanc with rfl
          exact ⟨F_b, inferInstance, M_b, hB_b, fun w hw => (hnz_b_v w hw).1⟩
        have hq_mem := List.mem_map_of_mem (f := fun (x : Σ s'' : TowerShape n, BaseTower α₀ s'' × List (s''.Elem α₀)) =>
          let ref := refineEval2Fuel eng recBase B' g e extraNZ (x.1.dim + 1) x.2.1 [x]
          let sub2 := concatWithH <| ref.2.map fun ⟨_, B''', nz''', gD, eD⟩ =>
            let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
            restrictAlgPolyZero eng recBase dimFuel B''' gD eD (e_base + M''') nz'''
          (max ref.1 sub2.1, sub2.2)) hB''_mem
        have hq_le : (max _ _ : ℕ) ≤ bound := le_trans (concatWithH_le hq_mem) hsub1_le
        have href_le : _ ≤ bound := le_trans (le_max_left _ _) hq_le
        have hsub2_le : _ ≤ bound := le_trans (le_max_right _ _) hq_le
        have href_spec := refineEval2Fuel_spec hrec B' hB' g e extraNZ hg_v he_v (fun w hw => (hextra_v w hw).1)
          (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf
        obtain ⟨⟨s''', B''', nz''', gD, eD⟩, href_mem, F''', _, M''', hB'''_wf, R''', φ''', hsp''',
            htdef''', hnz'''_ok, hgD_def, heD_def, hgD_R, hg_R', heD_R, he_R', hg_eq, he_eq⟩ :=
          (href_spec.2 K bound hK href_le (a ∘ Fin.succ)).2 (le_refl _) hsp_b htdef_b hsp'
            (fun anc hanc => by rcases List.mem_singleton.mp hanc with rfl; exact ⟨F_b, inferInstance, M_b, hB_b, R_b, φ_b, hsp_b, hnz_b_ok⟩)
            hg_def he_def hextra_ok
        obtain ⟨hdim3_le, _, _, F3', _, M3', hB3', hnz'''_v, hgD_v, heD_v⟩ :=
          href_spec.1 ⟨s''', B''', nz''', gD, eD⟩ href_mem
        obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'''_wf hB3'
        have hr_mem := List.mem_map_of_mem (f := fun ⟨_, B''', nz''', gD, eD⟩ =>
          let M''' := if eng.charP == 0 then 0 else B'''.maxFrobPow
          restrictAlgPolyZero eng recBase dimFuel B''' gD eD (e_base + M''') nz''') href_mem
        have hr_le : _ ≤ bound := le_trans (concatWithH_le hr_mem) hsub2_le
        -- Show `(M'''.polyToF gD).natDegree = (M'.polyToF g).natDegree` and `φ'''(lc(gD)) ≠ 0`:
        have hgD_deg_le : (M'''.polyToF gD).natDegree ≤ (M'.polyToF g).natDegree :=
          refineEval2Fuel_natDegree_le hrec B' hB' g e extraNZ hg_v he_v (fun w hw => (hextra_v w hw).1)
            (s''.dim + 1) B'' hB_b [⟨s'', B'', nz''⟩] hanc_wf _ href_mem hB'''_wf
        have hgD_coeff_ne : φ''' ⟨(M'''.polyToF gD).coeff (M'.polyToF g).natDegree, hgD_R _⟩ ≠ 0 := by
          have hc := congr_arg (fun p : Polynomial K => p.coeff (M'.polyToF g).natDegree) hg_eq
          rw [polyMapSubring_coeff, polyMapSubring_coeff, RingHom.comp_apply, frobPowHom_apply] at hc
          rw [hc]
          intro h0
          exact hglc_ne ((frobPowK_eq_zero_iff hcharK _ _).mp h0)
        have hgD_deg_ge : (M'.polyToF g).natDegree ≤ (M'''.polyToF gD).natDegree := by
          apply Polynomial.le_natDegree_of_ne_zero
          intro h0
          exact hgD_coeff_ne (by rw [show (⟨(M'''.polyToF gD).coeff (M'.polyToF g).natDegree, hgD_R _⟩ : R''') = 0 from Subtype.ext h0, map_zero])
        have hgD_deg_eq : (M'''.polyToF gD).natDegree = (M'.polyToF g).natDegree := le_antisymm hgD_deg_le hgD_deg_ge
        have hgD_lc_ne : φ''' ⟨(M'''.polyToF gD).leadingCoeff, hgD_R (M'''.polyToF gD).natDegree⟩ ≠ 0 := by
          have hlc_eq : (M'''.polyToF gD).leadingCoeff = (M'''.polyToF gD).coeff (M'.polyToF g).natDegree := by
            rw [Polynomial.leadingCoeff, hgD_deg_eq]
          have hsub : (⟨(M'''.polyToF gD).leadingCoeff, hgD_R (M'''.polyToF gD).natDegree⟩ : R''') =
              ⟨(M'''.polyToF gD).coeff (M'.polyToF g).natDegree, hgD_R _⟩ :=
            Subtype.ext hlc_eq
          rw [hsub]; exact hgD_coeff_ne
        have harg : frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0) =
            frobPowK eng.charP (if eng.charP == 0 then 0 else B'''.maxFrobPow) (frobPowK eng.charP e_base (a 0)) := by
          rw [frobPowK_add, add_comm]
        have hgD_ev0 : (polyMapSubring φ''' (M'''.polyToF gD) hgD_R).eval
            (frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0)) = 0 := by
          rw [hg_eq, harg, polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK hg_R' (frobPowK eng.charP e_base (a 0)),
            hg_ev0]
          exact (frobPowK_eq_zero_iff hcharK _ 0).mpr rfl
        have heD_ev0 : (polyMapSubring φ''' (M'''.polyToF eD) heD_R).eval
            (frobPowK eng.charP (e_base + (if eng.charP == 0 then 0 else B'''.maxFrobPow)) (a 0)) = 0 := by
          rw [he_eq, harg, polyMapSubring_comp_frobPowHom φ' eng.charP _ hcharK he_R' (frobPowK eng.charP e_base (a 0)),
            he_ev0]
          exact (frobPowK_eq_zero_iff hcharK _ 0).mpr rfl
        have hdim3_ok : s'''.dim + 1 ≤ dimFuel := by
          have h1 : s'''.dim ≤ s''.dim := hdim3_le
          omega
        have hih := (ih B''' hB'''_wf gD eD _ nz''' hgD_v heD_v hnz'''_v).2 K bound hK hr_le a
        obtain ⟨br, hbr_r, rest⟩ := hih.2 hdim3_ok hsp''' htdef''' hnz'''_ok hgD_def heD_def
          (by omega) ⟨hgD_R, hgD_lc_ne, hgD_ev0⟩ ⟨heD_R, heD_ev0⟩
        exact ⟨br, concatWithH_mem.mpr ⟨_, hp_mem, concatWithH_mem.mpr ⟨_, hq_mem, concatWithH_mem.mpr ⟨_, hr_mem, hbr_r⟩⟩⟩, rest⟩
      by_cases hdeg0 : (polyDeg K' h == 0) = true
      · -- Case 1: `polyDeg K' h == 0` → resultant branch!
        let r := polyResultant K' g e
        let hRes := max hHere (elemHeightTower eng.elemHeight r)
        let outRec := recurseOn (r :: elemDenoms eng.K₀ B' r)
        have hout : restrictAlgPolyZero eng recBase (dimFuel + 1) B' g e e_base extraNZ =
            (max hRes outRec.1, outRec.2) := by
          unfold restrictAlgPolyZero; dsimp only
          rw [hgcd_eq]; dsimp only
          have hc : (polyDeg (B'.field eng.K₀) h == 0) = true := hdeg0
          simp only [hc, ↓reduceIte]; rfl
        have hr_v : M'.valid r := (M'.polyResultant_spec (algebraMap F' (AlgebraicClosure F')) hg_v he_v).1
        have hcands_v : ∀ d ∈ r :: elemDenoms eng.K₀ B' r, M'.valid d := fun d hd =>
          (List.mem_cons.mp hd).elim (fun h => h ▸ hr_v) (fun hd' => (elemDenoms_valid hB' r hr_v d hd').1)
        have hr_nz_of : 1 ≤ (M'.polyToF g).natDegree → M'.polyToF e ≠ 0 → M'.toF r ≠ 0 := by
          intro hg_deg he_nz
          have hg_nz : M'.polyToF g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
          have hh_mon : (M'.polyToF h).Monic := hh_mon_imp (Or.inl hg_nz)
          have hh_deg0 : (M'.polyToF h).natDegree = 0 := by
            have h1 : polyDeg K' h = 0 := beq_iff_eq.mp hdeg0
            exact (M'.polyToF_natDegree hh_v).trans h1
          have hh_eq1 : M'.polyToF h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_mon hh_deg0
          let ΩF := AlgebraicClosure F'
          let ιF : F' →+* ΩF := algebraMap F' ΩF
          have hspec := (M'.polyResultant_spec ιF hg_v he_v).2
          intro hr0
          have h0 : CompFieldModel.algResultant ιF (M'.polyToF g) (M'.polyToF e) = 0 := by
            rw [← hspec, hr0, map_zero]
          unfold CompFieldModel.algResultant at h0
          rw [if_neg (not_or.mpr ⟨hg_nz, he_nz⟩)] at h0
          have hlc_nz : ιF (M'.polyToF g).leadingCoeff ≠ 0 :=
            mt (fun h => ιF.injective (h.trans (map_zero _).symm)) (Polynomial.leadingCoeff_ne_zero.mpr hg_nz)
          have hprod0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hlc_nz)
          obtain ⟨β, hβ_mem, hβ_e0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
          have hβ_g0 : ((M'.polyToF g).map ιF).eval β = 0 := (Polynomial.mem_roots (Polynomial.map_ne_zero hg_nz)).mp hβ_mem
          have h1 := congr_arg (fun p => (p.map ιF).eval β) (hbez.trans hh_eq1)
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_one, hβ_g0, hβ_e0, mul_zero, add_zero] at h1
          exact zero_ne_one h1
        dsimp only; rw [hout]
        refine ⟨?_, ?_⟩
        · intro br hbr
          obtain ⟨hd1, hd2, hwf⟩ := hrecOn_wf _ hcands_v br hbr
          refine ⟨hd1, fun hg_deg he_nz _ => hd2 fun d hd => ?_, hwf⟩
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hr_nz_of hg_deg he_nz
          · exact (elemDenoms_valid hB' r hr_v d hd').2
        · intro K _ _ bound hK hbound a
          have hhRes_le : hRes ≤ bound := le_trans (le_max_left _ _) hbound
          have houtRec_le : outRec.1 ≤ bound := le_trans (le_max_right _ _) hbound
          have hr_h_le : elemHeightTower eng.elemHeight r ≤ bound := le_trans (le_max_right _ _) hhRes_le
          refine ⟨hrecOn_sound hcands_v houtRec_le a, ?_⟩
          intro hdim_fuel R' φ' hsp' htdef' hextra_ok hg_def he_def hg_deg ⟨hg_R, hglc_ne, hg_ev0⟩ ⟨he_R, he_ev0⟩
          have he_nz : M'.polyToF e ≠ 0 := by
            intro he0
            have hh_dvd_g' : M'.polyToF g ∣ M'.polyToF h := hh_univ (M'.polyToF g) (dvd_refl _) (by rw [he0]; exact dvd_zero _)
            have hg_nz : M'.polyToF g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
            have hh_mon : (M'.polyToF h).Monic := hh_mon_imp (Or.inl hg_nz)
            have hle := Polynomial.natDegree_le_of_dvd hh_dvd_g' hh_mon.ne_zero
            have h1 : polyDeg K' h = 0 := beq_iff_eq.mp hdeg0
            rw [← M'.polyToF_natDegree hh_v] at h1
            omega
          have hr_nz : M'.toF r ≠ 0 := hr_nz_of hg_deg he_nz
          apply hrecOn_complete houtRec_le hdim_fuel hsp' htdef' hextra_ok hg_def he_def hg_deg ⟨hg_R, hglc_ne, hg_ev0⟩ ⟨he_R, he_ev0⟩
          rcases elemDefinedAt_or_exists_denom_zero hsp' r hr_v hr_h_le with hr_def | ⟨d, hd_mem, hd_def, hd_R, hd_z⟩
          · obtain ⟨_, hr_R, hr_iff⟩ := polyResultant_spec_subring_lc_ne φ' hsp'.inv_mem hg_v he_v hg_deg hg_R he_R hglc_ne
            refine ⟨r, List.mem_cons_self, hr_v, hr_nz, hr_def, hr_R, ?_⟩
            by_contra hr_ne
            have hno_common := hr_iff.mp hr_ne
            let ιK : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
            have hβ_g : ((polyMapSubring φ' (M'.polyToF g) hg_R).map ιK).eval (ιK (frobPowK eng.charP e_base (a 0))) = 0 := by
              rw [Polynomial.eval_map_apply, hg_ev0, map_zero]
            have hβ_e : ((polyMapSubring φ' (M'.polyToF e) he_R).map ιK).eval (ιK (frobPowK eng.charP e_base (a 0))) = 0 := by
              rw [Polynomial.eval_map_apply, he_ev0, map_zero]
            exact hno_common (ιK (frobPowK eng.charP e_base (a 0))) hβ_g hβ_e
          · have hd_ok := elemDenoms_valid hB' r hr_v d hd_mem
            exact ⟨d, List.mem_cons_of_mem r hd_mem, hd_ok.1, hd_ok.2, hd_def, hd_R, hd_z⟩
      · -- Case 2: `polyDeg K' h ≠ 0` → `sepDecompTower` + `recurseOn allGDens`!
        have hdeg0_f : (polyDeg K' h == 0) = false := Bool.eq_false_iff.mpr hdeg0
        have hh_deg_pos : 1 ≤ (M'.polyToF h).natDegree := by
          have hne : polyDeg K' h ≠ 0 := by intro h0; exact hdeg0 (beq_iff_eq.mpr h0)
          have hdeg_eq : (M'.polyToF h).natDegree = polyDeg K' h := M'.polyToF_natDegree hh_v
          omega
        have hh_nz : M'.polyToF h ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hh_deg_pos; omega
        have hh_mon : (M'.polyToF h).Monic := by
          by_cases hg0 : M'.polyToF g = 0
          · by_cases he0 : M'.polyToF e = 0
            · exfalso; rw [hg0, he0, mul_zero, mul_zero, add_zero] at hbez; exact hh_nz hbez.symm
            · exact hh_mon_imp (Or.inr he0)
          · exact hh_mon_imp (Or.inl hg0)
        let factors := sepDecompTower eng B' h
        have hsep := sepDecompTower_spec engM hB' hh_v hh_nz
        let hFac := factors.foldl (fun acc (g', _) => max acc (polyHeightTower eng.elemHeight g')) hHere
        let mainBranches : List (Σ s'' : TowerShape (n + 1), BaseTower α₀ s'' × List (s''.Elem α₀)) :=
          factors.map fun (g', fpow) =>
            let gDens := polyDenoms eng.K₀ B' g'
            ⟨.alg s', .alg B' g' (e_base + fpow), (gDens ++ extraNZ).map (B'.liftAlg eng.K₀)⟩
        let allGDens :=
          polyDenoms eng.K₀ B' h ++ polyDenoms eng.K₀ B' u ++ polyDenoms eng.K₀ B' v ++
          factors.flatMap fun (g', _) => polyDenoms eng.K₀ B' g'
        let denRec := recurseOn allGDens
        have hout : restrictAlgPolyZero eng recBase (dimFuel + 1) B' g e e_base extraNZ =
            (max hFac denRec.1, mainBranches ++ denRec.2) := by
          unfold restrictAlgPolyZero; dsimp only
          rw [hgcd_eq]; dsimp only
          have hc : (polyDeg (B'.field eng.K₀) h == 0) = false := hdeg0_f
          simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
        have hallGDens_v : ∀ d ∈ allGDens, M'.valid d ∧ M'.toF d ≠ 0 := by
          intro d hd; simp only [allGDens, List.mem_append, polyDenoms, List.mem_flatMap] at hd
          rcases hd with ((⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩) | ⟨c, hc, hd'⟩) | ⟨⟨g', fp'⟩, hf', c, hc, hd'⟩
          · exact elemDenoms_valid hB' c (hh_v c hc) d hd'
          · exact elemDenoms_valid hB' c (hu_v c hc) d hd'
          · exact elemDenoms_valid hB' c (hv_v c hc) d hd'
          · exact elemDenoms_valid hB' c ((hsep.1 (g', fp') hf').1 c hc) d hd'
        dsimp only; rw [hout]
        refine ⟨?_, ?_⟩
        · -- PART 1 (WF & dim):
          intro br hbr
          have hdeg_ne : polyDeg (B'.field eng.K₀) h ≠ 0 := by
            intro h0; exact hdeg0 (beq_iff_eq.mpr h0)
          have hdeg_ne' : polyDeg (B'.field eng.K₀) (polyExtGcd (B'.field eng.K₀) g e).1 ≠ 0 := by
            change polyDeg K' (polyExtGcd K' g e).1 ≠ 0; rw [hgcd_eq]; exact hdeg_ne
          rcases List.mem_append.mp hbr with hmain | hden
          · obtain ⟨⟨g', fpow⟩, hf', rfl⟩ := List.mem_map.mp hmain
            have hg'_ok := hsep.1 (g', fpow) hf'
            haveI : Fact (Irreducible (M'.polyToF g')) := ⟨hg'_ok.2.2.1⟩
            have hg'_pos : 0 < (M'.polyToF g').natDegree := by
              by_contra h0; have hd0 : (M'.polyToF g').natDegree = 0 := by omega
              exact hg'_ok.2.2.1.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg'_ok.2.1 hd0]; exact isUnit_one)
            have hwf_alg : TowerWF M₀ (.alg B' g' (e_base + fpow)) (AdjoinRoot (M'.polyToF g'))
                (M'.extFieldModel g' hg'_ok.1) :=
              TowerWF.alg hB' hg'_ok.1 hg'_ok.2.1 hg'_ok.2.2.1 hg'_ok.2.2.2 (e_base + fpow)
            refine ⟨le_refl _, fun _ _ h0 => absurd h0 hdeg_ne,
              AdjoinRoot (M'.polyToF g'), inferInstance, M'.extFieldModel g' hg'_ok.1, hwf_alg, fun v hv => ?_⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            have hw_ok : M'.valid w ∧ M'.toF w ≠ 0 := by
              rcases List.mem_append.mp hw with hw1 | hw2
              · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw1
                exact elemDenoms_valid hB' c (hg'_ok.1 c hc) w hd'
              · exact hextra_v w hw2
            refine ⟨⟨M'.polyValid_C hw_ok.1, Or.inr (by dsimp only [BaseTower.liftAlg]; rw [M'.polyToF_C hw_ok.1, Polynomial.natDegree_C]; exact hg'_pos)⟩, ?_⟩
            change AdjoinRoot.mk (M'.polyToF g') (M'.polyToF (polyC K' w)) ≠ 0
            rw [M'.polyToF_C hw_ok.1, AdjoinRoot.mk_C]
            exact mt (fun h => (AdjoinRoot.of (M'.polyToF g')).injective (h.trans (map_zero _).symm)) hw_ok.2
          · obtain ⟨hd1, _, hwf⟩ := hrecOn_wf allGDens (fun d hd => (hallGDens_v d hd).1) br hden
            exact ⟨hd1, fun _ _ h0 => absurd h0 hdeg_ne, hwf⟩
        · -- PART 2 (Soundness & Completeness):
          intro K _ _ bound hK hbound a
          have hhFac_le : hFac ≤ bound := le_trans (le_max_left _ _) hbound
          have hdenRec_le : denRec.1 ≤ bound := le_trans (le_max_right _ _) hbound
          have hhHere_le : hHere ≤ bound :=
            le_trans (foldl_max_spec (fun (x : Poly (s'.Elem α₀) × ℕ) => polyHeightTower eng.elemHeight x.1) factors hHere).1 hhFac_le
          have hh_h_le : polyHeightTower eng.elemHeight h ≤ bound :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhHere_le))
          have hu_h_le : polyHeightTower eng.elemHeight u ≤ bound :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhHere_le)))
          have hv_h_le : polyHeightTower eng.elemHeight v ≤ bound :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hhHere_le)))
          have hfac_h_le : ∀ ge ∈ factors, polyHeightTower eng.elemHeight ge.1 ≤ bound := fun ge hge =>
            le_trans ((foldl_max_spec (fun (x : Poly (s'.Elem α₀) × ℕ) => polyHeightTower eng.elemHeight x.1) factors hHere).2 ge hge) hhFac_le
          refine ⟨?_, ?_⟩
          · -- SOUNDNESS:
            intro br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
            rcases List.mem_append.mp hbr with hmain | hden
            · obtain ⟨⟨g', fpow⟩, hf', rfl⟩ := List.mem_map.mp hmain
              have hg'_ok := hsep.1 (g', fpow) hf'
              haveI : Fact (Irreducible (M'.polyToF g')) := ⟨hg'_ok.2.2.1⟩
              have hwf_alg : TowerWF M₀ (.alg B' g' (e_base + fpow)) (AdjoinRoot (M'.polyToF g'))
                  (M'.extFieldModel g' hg'_ok.1) :=
                TowerWF.alg hB' hg'_ok.1 hg'_ok.2.1 hg'_ok.2.2.1 hg'_ok.2.2.2 (e_base + fpow)
              obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' hwf_alg
              obtain ⟨R', φ', hg'_R, hroot, hsp', hextract⟩ :=
                towerSpec_alg_inv (hg_mon := hg'_ok.2.1) (hg_irred := hg'_ok.2.2.1) (hg_sep := hg'_ok.2.2.2) hsp''
              have hroot' : (polyMapSubring φ' (M'.polyToF g') hg'_R).eval
                  (frobPowK eng.charP fpow (frobPowK eng.charP e_base (a 0))) = 0 := by
                have harg : frobPowK eng.charP fpow (frobPowK eng.charP e_base (a 0)) =
                    frobPowK eng.charP (e_base + fpow) (a 0) := by
                  rw [frobPowK_add, Nat.add_comm]
                rw [harg]; exact hroot
              refine ⟨R', φ', hsp', fun w hw => ?_, fun hg_R => ?_, fun he_R => ?_⟩
              · exact hextract w (hextra_v w hw).1 (hnz'' _ (List.mem_map_of_mem (List.mem_append_right _ hw)))
              · exact sepDecompTower_factor_root_imp_root engM hK φ' hg'_ok.2.1 fpow
                  (dvd_trans (hsep.2.1 (g', fpow) hf') hh_dvd_g) hg'_R hg_R hroot'
              · exact sepDecompTower_factor_root_imp_root engM hK φ' hg'_ok.2.1 fpow
                  (dvd_trans (hsep.2.1 (g', fpow) hf') hh_dvd_e) hg'_R he_R hroot'
            · exact hrecOn_sound (fun d hd => (hallGDens_v d hd).1) hdenRec_le a br hden hsp'' hnz''
          · -- COMPLETENESS:
            intro hdim_fuel R' φ' hsp' htdef' hextra_ok hg_def he_def hg_deg ⟨hg_R, hglc_ne, hg_ev0⟩ ⟨he_R, he_ev0⟩
            by_cases hbad_d : ∃ d ∈ allGDens, ElemDefinedAt engM hK B' (a ∘ Fin.succ) d ∧
                ∃ hd : M'.toF d ∈ R', φ' ⟨M'.toF d, hd⟩ = 0
            · obtain ⟨d, hd_mem, hd_def, hd_zero⟩ := hbad_d
              have hd_ok := hallGDens_v d hd_mem
              obtain ⟨br, hbr_den, rest⟩ := hrecOn_complete hdenRec_le hdim_fuel hsp' htdef' hextra_ok hg_def he_def
                hg_deg ⟨hg_R, hglc_ne, hg_ev0⟩ ⟨he_R, he_ev0⟩ ⟨d, hd_mem, hd_ok.1, hd_ok.2, hd_def, hd_zero⟩
              exact ⟨br, List.mem_append_right _ hbr_den, rest⟩
            · push Not at hbad_d
              have hh_def : ∀ c ∈ h, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c := fun c hc => by
                rcases elemDefinedAt_or_exists_denom_zero hsp' c (hh_v c hc) (le_trans (polyHeightTower_spec hc) hh_h_le) with hdef | ⟨d, hd, hd_def, hd_R, hd_z⟩
                · exact hdef
                · exfalso; exact hbad_d d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))) hd_def hd_R hd_z
              have hu_def : ∀ c ∈ u, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c := fun c hc => by
                rcases elemDefinedAt_or_exists_denom_zero hsp' c (hu_v c hc) (le_trans (polyHeightTower_spec hc) hu_h_le) with hdef | ⟨d, hd, hd_def, hd_R, hd_z⟩
                · exact hdef
                · exfalso; exact hbad_d d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)))) hd_def hd_R hd_z
              have hv_def : ∀ c ∈ v, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c := fun c hc => by
                rcases elemDefinedAt_or_exists_denom_zero hsp' c (hv_v c hc) (le_trans (polyHeightTower_spec hc) hv_h_le) with hdef | ⟨d, hd, hd_def, hd_R, hd_z⟩
                · exact hdef
                · exfalso; exact hbad_d d (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩))) hd_def hd_R hd_z
              have hfac_def : ∀ ge ∈ factors, ∀ c ∈ ge.1, ElemDefinedAt engM hK B' (a ∘ Fin.succ) c := fun ge hge c hc => by
                rcases elemDefinedAt_or_exists_denom_zero hsp' c ((hsep.1 ge hge).1 c hc) (le_trans (polyHeightTower_spec hc) (hfac_h_le ge hge)) with hdef | ⟨d, hd, hd_def, hd_R, hd_z⟩
                · exact hdef
                · exfalso; exact hbad_d d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ge, hge, List.mem_flatMap.mpr ⟨c, hc, hd⟩⟩)) hd_def hd_R hd_z
              have hh_R : ∀ j, (M'.polyToF h).coeff j ∈ R' := fun j => by
                rw [M'.polyToF_coeff]; by_cases hj : j < h.length
                · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp' (hh_def _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
              have hu_R : ∀ j, (M'.polyToF u).coeff j ∈ R' := fun j => by
                rw [M'.polyToF_coeff]; by_cases hj : j < u.length
                · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp' (hu_def _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
              have hv_R : ∀ j, (M'.polyToF v).coeff j ∈ R' := fun j => by
                rw [M'.polyToF_coeff]; by_cases hj : j < v.length
                · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp' (hv_def _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
              have hfac_R : ∀ ge ∈ factors, ∀ j, (M'.polyToF ge.1).coeff j ∈ R' := fun ge hge j => by
                rw [M'.polyToF_coeff]; by_cases hj : j < ge.1.length
                · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp' (hfac_def ge hge _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R'.zero_mem
              have hbez_map : polyMapSubring φ' (M'.polyToF h) hh_R =
                  polyMapSubring φ' (M'.polyToF u) hu_R * polyMapSubring φ' (M'.polyToF g) hg_R +
                  polyMapSubring φ' (M'.polyToF v) hv_R * polyMapSubring φ' (M'.polyToF e) he_R := by
                have hlift : polyLiftSubring (M'.polyToF h) hh_R =
                    polyLiftSubring (M'.polyToF u) hu_R * polyLiftSubring (M'.polyToF g) hg_R +
                    polyLiftSubring (M'.polyToF v) hv_R * polyLiftSubring (M'.polyToF e) he_R := by
                  apply Polynomial.map_injective R'.subtype Subtype.val_injective
                  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
                    polyLiftSubring_map_subtype, polyLiftSubring_map_subtype, polyLiftSubring_map_subtype,
                    polyLiftSubring_map_subtype, polyLiftSubring_map_subtype, hbez]
                unfold polyMapSubring; rw [hlift, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
              have hh_ev0 : (polyMapSubring φ' (M'.polyToF h) hh_R).eval (frobPowK eng.charP e_base (a 0)) = 0 := by
                rw [hbez_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hg_ev0, he_ev0, mul_zero, mul_zero, add_zero]
              have hhlc_ne : φ' ⟨(M'.polyToF h).leadingCoeff, hh_R (M'.polyToF h).natDegree⟩ ≠ 0 := by
                have hsub : (⟨(M'.polyToF h).leadingCoeff, hh_R (M'.polyToF h).natDegree⟩ : R') = 1 :=
                  Subtype.ext hh_mon.leadingCoeff
                rw [hsub, map_one]; exact one_ne_zero
              obtain ⟨⟨g', fpow⟩, hf', hg'_root⟩ :=
                (sepDecompTower_eval_iff engM hK hsp' hh_v hh_nz hh_R hhlc_ne hfac_R (frobPowK eng.charP e_base (a 0))).mp hh_ev0
              have hg'_root' : (polyMapSubring φ' (M'.polyToF g') (hfac_R (g', fpow) hf')).eval
                  (frobPowK eng.charP (e_base + fpow) (a 0)) = 0 := by
                have harg : frobPowK eng.charP (e_base + fpow) (a 0) =
                    frobPowK eng.charP fpow (frobPowK eng.charP e_base (a 0)) := by
                  rw [frobPowK_add, add_comm]
                rw [harg]; exact hg'_root
              have hg'_ok := hsep.1 (g', fpow) hf'
              have hg'_mon : (M'.polyToF g').Monic := hg'_ok.2.1
              haveI : Fact (Irreducible (M'.polyToF g')) := ⟨hg'_ok.2.2.1⟩
              have hwf_alg : TowerWF M₀ (.alg B' g' (e_base + fpow)) (AdjoinRoot (M'.polyToF g'))
                  (M'.extFieldModel g' hg'_ok.1) :=
                TowerWF.alg hB' hg'_ok.1 hg'_mon hg'_ok.2.2.1 hg'_ok.2.2.2 (e_base + fpow)
              let gDens := polyDenoms eng.K₀ B' g'
              refine ⟨⟨.alg s', .alg B' g' (e_base + fpow), (gDens ++ extraNZ).map (B'.liftAlg eng.K₀)⟩,
                List.mem_append_left _ (List.mem_map_of_mem hf'),
                AdjoinRoot (M'.polyToF g'), inferInstance, M'.extFieldModel g' hg'_ok.1, hwf_alg,
                specLocSubring (adjoinRootSpecHom φ' hg'_mon (hfac_R (g', fpow) hf') hg'_root'),
                specLocHom (adjoinRootSpecHom φ' hg'_mon (hfac_R (g', fpow) hf') hg'_root'),
                TowerSpec.alg (hg_irred := hg'_ok.2.2.1) (hg_sep := hg'_ok.2.2.2) hsp' (hfac_R (g', fpow) hf') hg'_root', ⟨htdef', hfac_def (g', fpow) hf'⟩, fun w hw => ?_⟩
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
              have hx_ok : M'.valid x ∧ ElemDefinedAt engM hK B' (a ∘ Fin.succ) x ∧
                  ∃ hx_R : M'.toF x ∈ R', φ' ⟨M'.toF x, hx_R⟩ ≠ 0 := by
                rcases List.mem_append.mp hx with hx1 | hx2
                · obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hx1
                  exact ⟨(elemDenoms_valid hB' c (hg'_ok.1 c hc) x hd').1,
                    elemDenoms_of_elemDefinedAt hsp' c (hg'_ok.1 c hc) (hfac_def (g', fpow) hf' c hc) x hd'⟩
                · exact ⟨(hextra_v x hx2).1, hextra_ok x hx2⟩
              refine ⟨elemDefinedAt_liftAlg B' g' (e_base + fpow) a hx_ok.2.1, ?_⟩
              obtain ⟨hx_R, hx_ne⟩ := hx_ok.2.2
              obtain ⟨h_of_R, h_of_eq⟩ := adjoinRootSpecHom_of φ' hg'_mon (hfac_R (g', fpow) hf') hg'_root' hx_R
              obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ' hg'_mon (hfac_R (g', fpow) hf') hg'_root') h_of_R
              have htoF_x : (M'.extFieldModel g' hg'_ok.1).toF (B'.liftAlg eng.K₀ x) = AdjoinRoot.of (M'.polyToF g') (M'.toF x) := by
                change AdjoinRoot.mk (M'.polyToF g') (M'.polyToF (polyC K' x)) = _
                rw [M'.polyToF_C hx_ok.1, AdjoinRoot.mk_C]
              exact ⟨htoF_x.symm ▸ h_loc_R, by simpa [htoF_x, h_loc_eq, h_of_eq] using hx_ne⟩

/-! ## Section 5: Main Theorem `restrictBaseTowerZero_spec` -/

set_option maxHeartbeats 1600000 in
/-- Full specification of `restrictBaseTowerZero`: well-formedness, strict dimension drop
when `M.toF u ≠ 0`, soundness, and completeness at every height `n`. -/
theorem restrictBaseTowerZero_spec {α₀ : Type} {eng : TowerEngine α₀} {F₀ : Type} [Field F₀]
    {M₀ : CompFieldModel eng.K₀ F₀} (engM : TowerEngineModel eng F₀ M₀) :
    ∀ (n : ℕ), RecBaseSpec engM (restrictBaseTowerZero eng (n := n)) := by
  intro n
  induction n with
  | zero =>
      intro s' B' F' _ M' hB' u hu_v
      cases hB' with
      | base =>
          by_cases hu0 : eng.K₀.isZero u = true
          · have hu_toF0 : M₀.toF u = 0 := (M₀.isZero_iff hu_v).mp hu0
            have hout : restrictBaseTowerZero eng (.base : BaseTower α₀ .base) u =
                (max 1 (eng.elemHeight u), [⟨.base, .base, []⟩]) := by
              unfold restrictBaseTowerZero; simp only [hu0, ↓reduceIte]
            dsimp only; rw [hout]
            refine ⟨fun br hbr => ?_, fun K _ _ bound hK _ a => ⟨fun br hbr F'' _ M'' hB'' R'' φ'' hsp'' _ => ?_, fun hsp' _ _ _ => ?_⟩⟩
            · rcases List.mem_singleton.mp hbr with rfl
              exact ⟨le_refl _, fun hnz => absurd hu_toF0 hnz, F₀, inferInstance, M₀, TowerWF.base, fun _ h => by simp at h⟩
            · rcases List.mem_singleton.mp hbr with rfl
              obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' TowerWF.base
              refine ⟨R'', φ'', hsp'', fun _ => ⟨R''.zero_mem |> fun hz => hu_toF0.symm ▸ hz, ?_⟩⟩
              rw [show (⟨M''.toF u, _⟩ : R'') = 0 from Subtype.ext hu_toF0, map_zero]
            · exact ⟨⟨.base, .base, []⟩, List.mem_singleton_self _, F₀, inferInstance, M₀, TowerWF.base, _, _, hsp', trivial, fun _ h => by simp at h⟩
          · have hu0_f : eng.K₀.isZero u = false := Bool.eq_false_iff.mpr hu0
            have hu_nz : M₀.toF u ≠ 0 := (M₀.isZero_iff hu_v).not.mp hu0
            have hout : restrictBaseTowerZero eng (.base : BaseTower α₀ .base) u =
                (max 1 (eng.elemHeight u), []) := by
              unfold restrictBaseTowerZero; simp only [hu0_f, Bool.false_eq_true, ↓reduceIte]
            dsimp only; rw [hout]
            refine ⟨fun _ h => by simp at h, fun K _ _ bound hK hbound a => ⟨fun _ h => by simp at h, ?_⟩⟩
            intro R' φ' hsp' _ _ ⟨hu_R, hu_z⟩
            have hh_le : eng.elemHeight u ≤ bound := le_trans (le_max_right _ _) hbound
            cases hsp' with
            | base =>
                obtain ⟨hloc_R, hloc_eq⟩ := specLocHom_mem (engM.specHom K bound hK) (engM.mem_baseSubring hu_v hh_le)
                exact False.elim (engM.specHom_ne_zero K bound hK hu_v hh_le hu_nz (hloc_eq.symm.trans hu_z))
  | succ n ih =>
      intro s' B' F' _ M' hB' u hu_v
      cases hB' with
      | @free _ s0 B0 F0 _ M0 hB0 =>
          let K0 := B0.field eng.K₀
          let numT := polyTrim K0 u.num
          have hnumT_v : M0.PolyValid numT := M0.polyValid_trim hu_v.1
          have hnumT_eq : M0.polyToF numT = M0.polyToF u.num := M0.polyToF_trim hu_v.1
          have hspec := restrictFreePolyZero_spec ih (s0.dim + 1) (numT.length + 1) B0 hB0 numT u.den 0 []
            hnumT_v hu_v.2.1 (fun _ h => by simp at h) (fun _ => rfl)
          have hout : restrictBaseTowerZero eng (.free B0) u =
              (max (elemHeightTower eng.elemHeight u) (restrictFreePolyZero eng (restrictBaseTowerZero eng) (s0.dim + 1) (numT.length + 1) B0 numT u.den 0 []).1,
               (restrictFreePolyZero eng (restrictBaseTowerZero eng) (s0.dim + 1) (numT.length + 1) B0 numT u.den 0 []).2) := rfl
          dsimp only; rw [hout]
          refine ⟨fun br hbr => ?_, fun K _ _ bound hK hbound a => ?_⟩
          · obtain ⟨hd1, hd2, hwf⟩ := hspec.1 br hbr
            refine ⟨hd1, fun hu_nz => hd2 ?_, hwf⟩
            intro hnum0
            apply hu_nz
            change polyToRF F0 (M0.polyToF u.num) / polyToRF F0 (M0.polyToF u.den) = 0
            rw [← hnumT_eq, hnum0, map_zero, zero_div]
          · have hR_le : (restrictFreePolyZero eng (restrictBaseTowerZero eng) (s0.dim + 1) (numT.length + 1) B0 numT u.den 0 []).1 ≤ bound :=
              le_trans (le_max_right _ _) hbound
            have hspec2 := hspec.2 K bound hK hR_le a
            refine ⟨?_, ?_⟩
            · -- Soundness:
              intro br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
              obtain ⟨R0, φ0, hsp0, _, hnum_zero⟩ := hspec2.1 br hbr hsp'' hnz''
              refine ⟨ratFuncSpecSubring φ0 (a 0), ratFuncSpecHom φ0 (a 0), TowerSpec.free hsp0, fun hdef => ?_⟩
              rcases hdef with ⟨hnum_def, hden_def, hden_ne⟩
              obtain ⟨hden_R, hden_ev_ne⟩ := hden_ne F0 M0 hB0 R0 φ0 hsp0
              have hnum_R : ∀ j, (M0.polyToF u.num).coeff j ∈ R0 := fun j => by
                rw [M0.polyToF_coeff]; by_cases hj : j < u.num.length
                · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp0 (hnum_def _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R0.zero_mem
              have hnumT_R : ∀ j, (M0.polyToF numT).coeff j ∈ R0 := fun j => by rw [hnumT_eq]; exact hnum_R j
              have hnumT_ev0 := hnum_zero hnumT_R
              rw [frobPowK_zero_exp] at hnumT_ev0
              have hnum_ev0 : (polyMapSubring φ0 (M0.polyToF u.num) hnum_R).eval (a 0) = 0 := by
                have h1 : polyMapSubring φ0 (M0.polyToF u.num) hnum_R = polyMapSubring φ0 (M0.polyToF numT) hnumT_R := by
                  ext j; change (polyMapSubring φ0 _ hnum_R).coeff j = (polyMapSubring φ0 _ hnumT_R).coeff j
                  rw [polyMapSubring_coeff, polyMapSubring_coeff]
                  exact congr_arg φ0 (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq.symm))
                rw [h1]; exact hnumT_ev0
              obtain ⟨hu_mem, hu_div_eq⟩ := ratFuncSpecHom_div φ0 (a 0) hnum_R hden_R hden_ev_ne
              refine ⟨hu_mem, ?_⟩
              exact hu_div_eq.trans (by rw [hnum_ev0, zero_div])
            · -- Completeness:
              intro R' φ' hsp' htdef' hdef ⟨hu_R, hu_z⟩
              obtain ⟨R0, φ0, hsp0, _⟩ := towerSpec_free_inv hsp'
              rcases hdef with ⟨hnum_def, hden_def, hden_ne⟩
              obtain ⟨hden_R, hden_ev_ne⟩ := hden_ne F0 M0 hB0 R0 φ0 hsp0
              have hnum_R : ∀ j, (M0.polyToF u.num).coeff j ∈ R0 := fun j => by
                rw [M0.polyToF_coeff]; by_cases hj : j < u.num.length
                · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp0 (hnum_def _ (List.getElem_mem hj))
                · rw [List.getElem?_eq_none (by omega)]; exact R0.zero_mem
              have hnumT_R : ∀ j, (M0.polyToF numT).coeff j ∈ R0 := fun j => by rw [hnumT_eq]; exact hnum_R j
              obtain ⟨hu_mem, hu_div_eq⟩ := ratFuncSpecHom_div φ0 (a 0) hnum_R hden_R hden_ev_ne
              have hsp_eq := TowerSpec.det hsp' (TowerSpec.free hsp0)
              have hu_z' : ratFuncSpecHom φ0 (a 0) ⟨polyToRF F0 (M0.polyToF u.num) / polyToRF F0 (M0.polyToF u.den), hu_mem⟩ = 0 := by
                rcases hsp_eq with ⟨rfl, rfl⟩; exact hu_z
              rw [hu_div_eq] at hu_z'
              have hnum_ev0 : (polyMapSubring φ0 (M0.polyToF u.num) hnum_R).eval (a 0) = 0 :=
                (div_eq_zero_iff.mp hu_z').resolve_right hden_ev_ne
              have hnumT_ev0 : (polyMapSubring φ0 (M0.polyToF numT) hnumT_R).eval (frobPowK eng.charP 0 (a 0)) = 0 := by
                rw [frobPowK_zero_exp]
                have h1 : polyMapSubring φ0 (M0.polyToF numT) hnumT_R = polyMapSubring φ0 (M0.polyToF u.num) hnum_R := by
                  ext j; change (polyMapSubring φ0 _ hnumT_R).coeff j = (polyMapSubring φ0 _ hnum_R).coeff j
                  rw [polyMapSubring_coeff, polyMapSubring_coeff]
                  exact congr_arg φ0 (Subtype.ext (congr_arg (fun p => p.coeff j) hnumT_eq))
                rw [h1]; exact hnum_ev0
              have hnumT_def : ∀ c ∈ numT, ElemDefinedAt engM hK B0 (a ∘ Fin.succ) c := fun c hc =>
                hnum_def c (by
                  have hmem : ∀ (q : Poly (s0.Elem α₀)) {x}, x ∈ polyTrim K0 q → x ∈ q := by
                    intro q; induction q with
                    | nil => intro _ h; simp [polyTrim] at h
                    | cons u0 rest ihq =>
                        intro x h; dsimp only [polyTrim] at h; split_ifs at h
                        · simp at h
                        · rcases List.mem_cons.mp h with rfl | h'
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem u0 (ihq h')
                  exact hmem u.num hc)
              have hpf_ok : (polyTrim (B0.field eng.K₀) numT).length + 1 ≤ numT.length + 1 :=
                Nat.succ_le_succ (polyTrim_length_le numT)
              exact hspec2.2 (le_refl _) hpf_ok hsp0 htdef' (fun _ h => by simp at h) hnumT_def hden_def
                ⟨hnumT_R, hnumT_ev0⟩ ⟨hden_R, by rwa [frobPowK_zero_exp]⟩
      | @alg _ s0 B0 F0 _ M0 hB0 g hg_v hg_mon hg_irred hg_sep e_old =>
          haveI : Fact (Irreducible (M0.polyToF g)) := ⟨hg_irred⟩
          let K0 := B0.field eng.K₀
          let eT := polyTrim K0 u
          let gDens := polyDenoms eng.K₀ B0 g
          have heT_v : M0.PolyValid eT := M0.polyValid_trim hu_v.1
          have heT_eq : M0.polyToF eT = M0.polyToF u := M0.polyToF_trim hu_v.1
          have hgDens_v : ∀ w ∈ gDens, M0.valid w ∧ M0.toF w ≠ 0 := fun w hw => by
            obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw
            exact elemDenoms_valid hB0 c (hg_v c hc) w hd'
          by_cases he0 : polyIsZero K0 eT = true
          · -- `u = 0` in `AdjoinRoot (M0.polyToF g)`
            have hu_poly0 : M0.polyToF u = 0 := by rw [← heT_eq]; exact (M0.polyIsZero_iff heT_v).mp he0
            have hu_toF0 : (M0.extFieldModel g hg_v).toF u = 0 := by
              change AdjoinRoot.mk (M0.polyToF g) (M0.polyToF u) = 0; rw [hu_poly0, map_zero]
            have hout : restrictBaseTowerZero eng (.alg B0 g e_old) u =
                (max (max (towerHeight eng.elemHeight B0) (polyHeightTower eng.elemHeight g))
                  (max (elemHeightTower eng.elemHeight u) (listHeightTower eng.elemHeight gDens)),
                 [⟨.alg s0, .alg B0 g e_old, []⟩]) := by
              unfold restrictBaseTowerZero; dsimp only
              have hc : polyIsZero (B0.field eng.K₀) (polyTrim (B0.field eng.K₀) u) = true := he0
              simp only [hc, ↓reduceIte]; rfl
            dsimp only; rw [hout]
            refine ⟨fun br hbr => ?_, fun K _ _ bound hK _ a => ⟨fun br hbr F'' _ M'' hB'' R'' φ'' hsp'' _ => ?_, fun hsp' htdef' _ _ => ?_⟩⟩
            · rcases List.mem_singleton.mp hbr with rfl
              exact ⟨le_refl _, fun hnz => absurd hu_toF0 hnz, AdjoinRoot (M0.polyToF g), inferInstance,
                M0.extFieldModel g hg_v, TowerWF.alg hB0 hg_v hg_mon hg_irred hg_sep e_old, fun _ h => by simp at h⟩
            · rcases List.mem_singleton.mp hbr with rfl
              obtain ⟨rfl, rfl, rfl⟩ := TowerWF.det hB'' (TowerWF.alg hB0 hg_v hg_mon hg_irred hg_sep e_old)
              refine ⟨R'', φ'', hsp'', fun _ => ⟨hu_toF0.symm ▸ R''.zero_mem, ?_⟩⟩
              rw [show (⟨(M0.extFieldModel g hg_v).toF u, _⟩ : R'') = 0 from Subtype.ext hu_toF0, map_zero]
            · exact ⟨⟨.alg s0, .alg B0 g e_old, []⟩, List.mem_singleton_self _, AdjoinRoot (M0.polyToF g),
                inferInstance, M0.extFieldModel g hg_v, TowerWF.alg hB0 hg_v hg_mon hg_irred hg_sep e_old,
                _, _, hsp', htdef', fun _ h => by simp at h⟩
          · -- `u ≠ 0` in `AdjoinRoot (M0.polyToF g)`
            have he0_f : polyIsZero K0 eT = false := Bool.eq_false_iff.mpr he0
            have heT_nz : M0.polyToF eT ≠ 0 := fun h0 => he0 ((M0.polyIsZero_iff heT_v).mpr h0)
            have hu_nz_poly : M0.polyToF u ≠ 0 := heT_eq ▸ heT_nz
            have hg_deg : 1 ≤ (M0.polyToF g).natDegree := by
              by_contra h0; have hd0 : (M0.polyToF g).natDegree = 0 := by omega
              exact hg_irred.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hg_mon hd0]; exact isUnit_one)
            have hgcd_deg0 : polyDeg (B0.field eng.K₀) (polyExtGcd (B0.field eng.K₀) g eT).1 = 0 := by
              have hspec := M0.polyExtGcd_spec hg_v heT_v
              rcases hgcd_eq : polyExtGcd K0 g eT with ⟨h, u0, v0⟩
              rw [hgcd_eq] at hspec
              rcases hspec with ⟨hh_v, _, _, _, hh_dvd_g, hh_dvd_eT, _, hh_mon_imp⟩
              have hh_mon : (M0.polyToF h).Monic := hh_mon_imp (Or.inl hg_mon.ne_zero)
              have hu_deg_lt : (M0.polyToF eT).natDegree < (M0.polyToF g).natDegree := by
                rcases hu_v.2 with hzero | hlt
                · exact absurd hzero hu_nz_poly
                · rwa [heT_eq]
              have hnot_assoc : ¬ (M0.polyToF g ∣ M0.polyToF h) := by
                intro hgdvd
                have hgdvd_e : M0.polyToF g ∣ M0.polyToF eT := dvd_trans hgdvd hh_dvd_eT
                have hle := Polynomial.natDegree_le_of_dvd hgdvd_e heT_nz
                omega
              have hh_unit : IsUnit (M0.polyToF h) := by
                rcases hg_irred.dvd_iff.mp hh_dvd_g with hu | hassoc
                · exact hu
                · exfalso; exact hnot_assoc hassoc.dvd
              have hh_deg : (M0.polyToF h).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hh_unit
              exact (M0.polyToF_natDegree hh_v).symm.trans hh_deg
            have hspec := restrictAlgPolyZero_spec ih (s0.dim + 1) B0 hB0 g eT e_old gDens hg_v heT_v hgDens_v
            let hHere := max (max (towerHeight eng.elemHeight B0) (polyHeightTower eng.elemHeight g))
              (max (elemHeightTower eng.elemHeight u) (listHeightTower eng.elemHeight gDens))
            let algPair := restrictAlgPolyZero eng (restrictBaseTowerZero eng) (s0.dim + 1) B0 g eT e_old gDens
            have hout : restrictBaseTowerZero eng (.alg B0 g e_old) u = (max hHere algPair.1, algPair.2) := by
              unfold restrictBaseTowerZero; dsimp only
              have hc : polyIsZero (B0.field eng.K₀) (polyTrim (B0.field eng.K₀) u) = false := he0_f
              simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
            dsimp only; rw [hout]
            refine ⟨fun br hbr => ?_, fun K _ _ bound hK hbound a => ?_⟩
            · obtain ⟨hd1, hd2, hwf⟩ := hspec.1 br hbr
              exact ⟨hd1, fun _ => hd2 hg_deg heT_nz hgcd_deg0, hwf⟩
            · have hhHere_le : hHere ≤ bound := le_trans (le_max_left _ _) hbound
              have halg_le : algPair.1 ≤ bound := le_trans (le_max_right _ _) hbound
              have hg_h_le : polyHeightTower eng.elemHeight g ≤ bound :=
                le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hhHere_le)
              have hspec2 := hspec.2 K bound hK halg_le a
              refine ⟨?_, ?_⟩
              · -- Soundness:
                intro br hbr F'' _ M'' hB'' R'' φ'' hsp'' hnz''
                obtain ⟨R0, φ0, hsp0, hgDens_ok, hg_zero, heT_zero⟩ := hspec2.1 br hbr hsp'' hnz''
                have hg_def : ∀ c ∈ g, ElemDefinedAt engM hK B0 (a ∘ Fin.succ) c := fun c hc =>
                  elemDefinedAt_of_elemDenoms hsp0 c (hg_v c hc) (le_trans (polyHeightTower_spec hc) hg_h_le)
                    (fun d hd => hgDens_ok d (List.mem_flatMap.mpr ⟨c, hc, hd⟩))
                have hg_R : ∀ j, (M0.polyToF g).coeff j ∈ R0 := fun j => by
                  rw [M0.polyToF_coeff]; by_cases hj : j < g.length
                  · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp0 (hg_def _ (List.getElem_mem hj))
                  · rw [List.getElem?_eq_none (by omega)]; exact R0.zero_mem
                have hroot : (polyMapSubring φ0 (M0.polyToF g) hg_R).eval (frobPowK eng.charP e_old (a 0)) = 0 :=
                  hg_zero hg_R
                refine ⟨specLocSubring (adjoinRootSpecHom φ0 hg_mon hg_R hroot),
                  specLocHom (adjoinRootSpecHom φ0 hg_mon hg_R hroot),
                  TowerSpec.alg (hg_irred := hg_irred) (hg_sep := hg_sep) hsp0 hg_R hroot, fun hdef => ?_⟩
                let uL : Poly (s0.Elem α₀) := u
                have hu_R : ∀ j, (M0.polyToF uL).coeff j ∈ R0 := fun j => by
                  rw [M0.polyToF_coeff]; by_cases hj : j < uL.length
                  · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp0 (hdef _ (List.getElem_mem hj))
                  · rw [List.getElem?_eq_none (by omega)]; exact R0.zero_mem
                have heT_R : ∀ j, (M0.polyToF eT).coeff j ∈ R0 := fun j => by rw [heT_eq]; exact hu_R j
                have heT_ev0 := heT_zero heT_R
                have hu_ev0 : (polyMapSubring φ0 (M0.polyToF u) hu_R).eval (frobPowK eng.charP e_old (a 0)) = 0 := by
                  have h1 : polyMapSubring φ0 (M0.polyToF u) hu_R = polyMapSubring φ0 (M0.polyToF eT) heT_R := by
                    ext j; change (polyMapSubring φ0 _ hu_R).coeff j = (polyMapSubring φ0 _ heT_R).coeff j
                    rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    exact congr_arg φ0 (Subtype.ext (congr_arg (fun p => p.coeff j) heT_eq.symm))
                  rw [h1]; exact heT_ev0
                obtain ⟨h_mk_R, h_mk_eq⟩ := adjoinRootSpecHom_mk φ0 hg_mon hg_R hroot hu_R
                obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ0 hg_mon hg_R hroot) h_mk_R
                exact ⟨h_loc_R, h_loc_eq.trans (h_mk_eq.trans hu_ev0)⟩
              · -- Completeness:
                intro R' φ' hsp' ⟨htdef0, hg_def⟩ hdef ⟨hu_R', hu_z⟩
                obtain ⟨R0, φ0, hg_R, hroot, hsp0, _⟩ :=
                  towerSpec_alg_inv (hB' := hB0) (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp'
                let uL : Poly (s0.Elem α₀) := u
                have hu_R : ∀ j, (M0.polyToF uL).coeff j ∈ R0 := fun j => by
                  rw [M0.polyToF_coeff]; by_cases hj : j < uL.length
                  · rw [List.getElem?_eq_getElem hj]; exact ElemDefinedAt.mem_subring hsp0 (hdef _ (List.getElem_mem hj))
                  · rw [List.getElem?_eq_none (by omega)]; exact R0.zero_mem
                have heT_R : ∀ j, (M0.polyToF eT).coeff j ∈ R0 := fun j => by rw [heT_eq]; exact hu_R j
                obtain ⟨h_mk_R, h_mk_eq⟩ := adjoinRootSpecHom_mk φ0 hg_mon hg_R hroot hu_R
                obtain ⟨h_loc_R, h_loc_eq⟩ := specLocHom_mem (adjoinRootSpecHom φ0 hg_mon hg_R hroot) h_mk_R
                have hsp_eq := TowerSpec.det hsp' (TowerSpec.alg (hg_mon := hg_mon) (hg_irred := hg_irred) (hg_sep := hg_sep) hsp0 hg_R hroot)
                have hu_ev0 : (polyMapSubring φ0 (M0.polyToF uL) hu_R).eval (frobPowK eng.charP e_old (a 0)) = 0 := by
                  rw [← h_mk_eq, ← h_loc_eq]
                  rcases hsp_eq with ⟨rfl, rfl⟩; exact hu_z
                have heT_ev0 : (polyMapSubring φ0 (M0.polyToF eT) heT_R).eval (frobPowK eng.charP e_old (a 0)) = 0 := by
                  have h1 : polyMapSubring φ0 (M0.polyToF eT) heT_R = polyMapSubring φ0 (M0.polyToF u) hu_R := by
                    ext j; change (polyMapSubring φ0 _ heT_R).coeff j = (polyMapSubring φ0 _ hu_R).coeff j
                    rw [polyMapSubring_coeff, polyMapSubring_coeff]
                    exact congr_arg φ0 (Subtype.ext (congr_arg (fun p => p.coeff j) heT_eq))
                  rw [h1]; exact hu_ev0
                have heT_def : ∀ c ∈ eT, ElemDefinedAt engM hK B0 (a ∘ Fin.succ) c := fun c hc =>
                  hdef c (by
                    have hmem : ∀ (q : Poly (s0.Elem α₀)) {x}, x ∈ polyTrim K0 q → x ∈ q := by
                      intro q; induction q with
                      | nil => intro _ h; simp [polyTrim] at h
                      | cons u0 rest ihq =>
                          intro x h; dsimp only [polyTrim] at h; split_ifs at h
                          · simp at h
                          · rcases List.mem_cons.mp h with rfl | h'
                            · exact List.mem_cons_self
                            · exact List.mem_cons_of_mem u0 (ihq h')
                    exact hmem u hc)
                have hgDens_ok : ∀ w ∈ gDens, ElemDefinedAt engM hK B0 (a ∘ Fin.succ) w ∧
                    ∃ hw : M0.toF w ∈ R0, φ0 ⟨M0.toF w, hw⟩ ≠ 0 := fun w hw => by
                  obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.mp hw
                  exact elemDenoms_of_elemDefinedAt hsp0 c (hg_v c hc) (hg_def c hc) w hd'
                have hglc_ne : φ0 ⟨(M0.polyToF g).leadingCoeff, hg_R (M0.polyToF g).natDegree⟩ ≠ 0 := by
                  have hsub : (⟨(M0.polyToF g).leadingCoeff, hg_R (M0.polyToF g).natDegree⟩ : R0) = 1 :=
                    Subtype.ext hg_mon.leadingCoeff
                  rw [hsub, map_one]; exact one_ne_zero
                exact hspec2.2 (le_refl _) hsp0 htdef0 hgDens_ok hg_def heT_def hg_deg
                  ⟨hg_R, hglc_ne, hroot⟩ ⟨heT_R, heT_ev0⟩

end FODecide.FinFields

