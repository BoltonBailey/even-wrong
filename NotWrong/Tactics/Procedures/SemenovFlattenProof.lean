module

public import NotWrong.Tactics.Procedures.SemenovQE

/-!
# Semenov Arithmetic: Correctness of NNF Conversion and Flattening

Proves `toNNF_iff`, `flattenTerm_iff`, `flattenInto_iff`, and `flattenForm_iff`.
-/

@[expose] public section

namespace FODecide.Semenov

/-- A `SemForm` is negation-free and quantifier-free (NNF). -/
def SemForm.isNNF : SemForm → Bool
  | .tt | .ff | .le0 _ | .dvd _ _ => true
  | .and φ ψ | .or φ ψ => φ.isNNF && ψ.isNNF
  | .not _ | .ex _ => false

theorem SemForm.isNNF_orList :
    ∀ xs : List SemForm, (∀ φ ∈ xs, φ.isNNF = true) → (orList xs).isNNF = true
  | [], _ => rfl
  | [φ], h => h φ (by simp)
  | φ :: ψ :: rest, h => by
      simp only [orList, isNNF, Bool.and_eq_true]
      exact ⟨h φ (by simp), isNNF_orList (ψ :: rest) (fun x hx => h x (by simp [hx]))⟩

theorem toNNF_isNNF : ∀ (pos : Bool) (φ : SemForm), φ.isQF = true → (toNNF pos φ).isNNF = true
  | pos, .tt, _ => by cases pos <;> rfl
  | pos, .ff, _ => by cases pos <;> rfl
  | pos, .le0 _, _ => by cases pos <;> rfl
  | pos, .dvd m t, _ => by
      cases pos
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte]
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte]; rfl
        · simp only [hm0, ↓reduceIte]
          apply SemForm.isNNF_orList
          intro x hx
          simp only [List.mem_map] at hx
          rcases hx with ⟨_, _, rfl⟩
          rfl
      · rfl
  | pos, .not φ, h => toNNF_isNNF (!pos) φ h
  | pos, .and φ ψ, h => by
      simp only [SemForm.isQF, Bool.and_eq_true] at h
      cases pos <;> simp [toNNF, SemForm.isNNF, toNNF_isNNF _ φ h.1, toNNF_isNNF _ ψ h.2]
  | pos, .or φ ψ, h => by
      simp only [SemForm.isQF, Bool.and_eq_true] at h
      cases pos <;> simp [toNNF, SemForm.isNNF, toNNF_isNNF _ φ h.1, toNNF_isNNF _ ψ h.2]
  | _, .ex _, h => by simp [SemForm.isQF] at h

theorem toNNF_iff (ρ : Nat → Int) :
    ∀ (pos : Bool) (φ : SemForm), φ.isQF = true →
      ((toNNF pos φ).eval ρ ↔ if pos then φ.eval ρ else ¬ φ.eval ρ)
  | pos, .tt, _ => by cases pos <;> simp [toNNF, SemForm.eval]
  | pos, .ff, _ => by cases pos <;> simp [toNNF, SemForm.eval]
  | pos, .le0 t, _ => by
      cases pos
      · simp [toNNF, SemForm.eval, SemForm.eval_lt0]
      · simp [toNNF, SemForm.eval]
  | pos, .dvd m t, _ => by
      cases pos
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte, SemForm.eval]
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte, SemForm.eval, SemForm.eval_gt0, SemForm.eval_lt0]
          omega
        · simp only [hm0, ↓reduceIte, SemForm.eval_orList, List.mem_map, List.mem_range]
          constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, hd⟩
            simp only [SemForm.eval, hm0, ↓reduceIte, SemTerm.eval] at hd
            intro hdiv
            have hsub : (m : Int) ∣ (((r + 1 : Nat) : Int)) := by
              have h1 := Int.dvd_sub hdiv hd
              have heq : t.eval ρ - (t.eval ρ + -((r + 1 : Nat) : Int)) = ((r + 1 : Nat) : Int) := by omega
              rw [heq] at h1; exact h1
            have hnat : m ∣ (r + 1) := Int.ofNat_dvd.mp hsub
            have hle : m ≤ r + 1 := Nat.le_of_dvd (by omega) hnat
            omega
          · intro hndiv
            have hmpos : (0 : Int) < (m : Int) := by omega
            have hrem0 : 0 ≤ t.eval ρ % (m : Int) := Int.emod_nonneg _ (by omega)
            have hremlt : t.eval ρ % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hmpos
            have hremne : t.eval ρ % (m : Int) ≠ 0 := by
              intro h0; exact hndiv (Int.dvd_of_emod_eq_zero h0)
            let r : Nat := (t.eval ρ % (m : Int)).toNat - 1
            refine ⟨_, ⟨r, by omega, rfl⟩, ?_⟩
            simp only [SemForm.eval, hm0, ↓reduceIte, SemTerm.eval]
            have hreq : ((r + 1 : Nat) : Int) = t.eval ρ % (m : Int) := by omega
            rw [hreq]
            refine ⟨t.eval ρ / (m : Int), ?_⟩
            have hdiv := Int.emod_add_mul_ediv (t.eval ρ) (m : Int)
            omega
      · simp [toNNF]
  | pos, .not φ, h => by
      have ih := toNNF_iff ρ (!pos) φ h
      cases pos
      · simp only [toNNF, Bool.not_false, ↓reduceIte, SemForm.eval, Bool.false_eq_true] at ih ⊢
        exact ih.trans (Classical.not_not.symm)
      · simp only [toNNF, Bool.not_true, ↓reduceIte, SemForm.eval, Bool.false_eq_true] at ih ⊢
        exact ih
  | pos, .and φ ψ, h => by
      simp only [SemForm.isQF, Bool.and_eq_true] at h
      have ih1 := toNNF_iff ρ pos φ h.1
      have ih2 := toNNF_iff ρ pos ψ h.2
      cases pos
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte, SemForm.eval] at ih1 ih2 ⊢
        rw [ih1, ih2, Classical.not_and_iff_not_or_not]
      · simp only [toNNF, ↓reduceIte, SemForm.eval] at ih1 ih2 ⊢
        rw [ih1, ih2]
  | pos, .or φ ψ, h => by
      simp only [SemForm.isQF, Bool.and_eq_true] at h
      have ih1 := toNNF_iff ρ pos φ h.1
      have ih2 := toNNF_iff ρ pos ψ h.2
      cases pos
      · simp only [toNNF, Bool.false_eq_true, ↓reduceIte, SemForm.eval] at ih1 ih2 ⊢
        rw [ih1, ih2, not_or]
      · simp only [toNNF, ↓reduceIte, SemForm.eval] at ih1 ih2 ⊢
        rw [ih1, ih2]
  | _, .ex _, h => by simp [SemForm.isQF] at h

/-! ### Boundedness of Variable Indices in `FlatBlock` -/

def LinExpr.boundedBy (n : Nat) (e : LinExpr) : Prop :=
  ∀ i, n ≤ i → e.coeff i = 0

def LinSys.boundedBy (n : Nat) (s : LinSys) : Prop :=
  (∀ e ∈ s.ineqs, e.boundedBy n) ∧ (∀ c ∈ s.congs, c.expr.boundedBy n)

def FlatBlock.wf (blk : FlatBlock) : Prop :=
  (∀ p ∈ blk.exps, p.1 < blk.nVars ∧ p.2 < blk.nVars) ∧ blk.sys.boundedBy blk.nVars

theorem evalCoeffs_agree (xs ys : Nat → Nat) :
    ∀ (cs : List Int) (start n : Nat),
      (∀ i < n, xs i = ys i) →
      (∀ i, n ≤ start + i → coeffAt cs i = 0) →
      evalCoeffs xs cs start = evalCoeffs ys cs start
  | [], _, _, _, _ => rfl
  | c :: cs, start, n, hxy, hb => by
      simp only [evalCoeffs]
      have h1 : c * (xs start : Int) = c * (ys start : Int) := by
        by_cases hlt : start < n
        · rw [hxy start hlt]
        · have hc0 : c = 0 := hb 0 (by omega)
          rw [hc0, Int.zero_mul, Int.zero_mul]
      have h2 := evalCoeffs_agree xs ys cs (start + 1) n hxy (fun i hi => hb (i + 1) (by omega))
      omega

theorem LinExpr.eval_agree {n : Nat} {e : LinExpr} (hb : e.boundedBy n)
    {xs ys : Nat → Nat} (hxy : ∀ i < n, xs i = ys i) (ρ : Nat → Int) :
    e.eval xs ρ = e.eval ys ρ := by
  simp only [LinExpr.eval]
  have h := evalCoeffs_agree xs ys e.coeffs 0 n hxy (fun i hi => hb i (by omega))
  omega

theorem LinSys.eval_agree {n : Nat} {s : LinSys} (hb : s.boundedBy n)
    {xs ys : Nat → Nat} (hxy : ∀ i < n, xs i = ys i) (ρ : Nat → Int) :
    s.eval xs ρ ↔ s.eval ys ρ := by
  constructor <;> intro ⟨hi, hc⟩ <;> refine ⟨?_, ?_⟩
  · intro e he; rw [← LinExpr.eval_agree (hb.1 e he) hxy ρ]; exact hi e he
  · intro c hcmem
    have h := hc c hcmem
    simp only [LinCong.eval] at h ⊢
    rw [← LinExpr.eval_agree (hb.2 c hcmem) hxy ρ]; exact h
  · intro e he; rw [LinExpr.eval_agree (hb.1 e he) hxy ρ]; exact hi e he
  · intro c hcmem
    have h := hc c hcmem
    simp only [LinCong.eval] at h ⊢
    rw [LinExpr.eval_agree (hb.2 c hcmem) hxy ρ]; exact h

theorem FlatBlock.evalAt_agree {blk : FlatBlock} (hwf : blk.wf)
    {xs ys : Nat → Nat} (hxy : ∀ i < blk.nVars, xs i = ys i) (ρ : Nat → Int) :
    blk.evalAt xs ρ ↔ blk.evalAt ys ρ := by
  unfold FlatBlock.evalAt
  apply and_congr
  · constructor <;> intro h p hp
    · have ⟨h1, h2⟩ := hwf.1 p hp
      rw [← hxy p.1 h1, ← hxy p.2 h2]; exact h p hp
    · have ⟨h1, h2⟩ := hwf.1 p hp
      rw [hxy p.1 h1, hxy p.2 h2]; exact h p hp
  · exact LinSys.eval_agree hwf.2 hxy ρ

theorem LinExpr.boundedBy_mono {n m : Nat} (hnm : n ≤ m) {e : LinExpr} (hb : e.boundedBy n) :
    e.boundedBy m :=
  fun i hi => hb i (Nat.le_trans hnm hi)

theorem LinExpr.boundedBy_zero (n : Nat) : LinExpr.zero.boundedBy n :=
  fun _ _ => rfl

theorem LinExpr.boundedBy_ofConst (n : Nat) (c : Int) : (LinExpr.ofConst c).boundedBy n :=
  fun _ _ => rfl

theorem LinExpr.boundedBy_ofParam (n : Nat) (t : SemTerm) : (LinExpr.ofParam t).boundedBy n :=
  fun _ _ => rfl

theorem LinExpr.boundedBy_ofVar {v n : Nat} (hvn : v < n) : (LinExpr.ofVar v).boundedBy n := by
  intro i hi
  simp only [LinExpr.ofVar, LinExpr.coeff]
  suffices ∀ (k j : Nat), k ≠ j → coeffAt (setCoeff [] k 1) j = 0 from this v i (by omega)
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

theorem LinExpr.boundedBy_add {n : Nat} {a b : LinExpr}
    (ha : a.boundedBy n) (hb : b.boundedBy n) : (a.add b).boundedBy n := by
  intro i hi; rw [LinExpr.coeff_add, ha i hi, hb i hi]; rfl

theorem LinExpr.boundedBy_smul {n : Nat} (c : Int) {a : LinExpr}
    (ha : a.boundedBy n) : (a.smul c).boundedBy n := by
  intro i hi; rw [LinExpr.coeff_smul, ha i hi]; simp

theorem LinExpr.boundedBy_neg {n : Nat} {a : LinExpr} (ha : a.boundedBy n) : a.neg.boundedBy n :=
  LinExpr.boundedBy_smul (-1) ha

theorem LinExpr.boundedBy_sub {n : Nat} {a b : LinExpr}
    (ha : a.boundedBy n) (hb : b.boundedBy n) : (a.sub b).boundedBy n :=
  LinExpr.boundedBy_add ha (LinExpr.boundedBy_neg hb)

/-- Correctness of `flattenTerm`: preserves well-formedness, monotonicity of `nVars`,
and exact semantic equivalence (allowing fresh variables `≥ blk.nVars` to be chosen). -/
theorem flattenTerm_spec (ρ : Nat → Int) :
    ∀ (t : SemTerm) (blk : FlatBlock), blk.wf → 1 ≤ blk.nVars →
      (∀ p ∈ flattenTerm blk t,
        p.2.wf ∧ blk.nVars ≤ p.2.nVars ∧ p.1.boundedBy p.2.nVars) ∧
      (∀ xs : Nat → Nat, blk.evalAt xs ρ →
        ∃ p ∈ flattenTerm blk t, ∃ ys : Nat → Nat,
          (∀ i < blk.nVars, ys i = xs i) ∧
          p.2.evalAt ys ρ ∧
          p.1.eval ys ρ = t.eval (envCons (xs 0) ρ)) ∧
      (∀ p ∈ flattenTerm blk t, ∀ ys : Nat → Nat, p.2.evalAt ys ρ →
        blk.evalAt ys ρ ∧ p.1.eval ys ρ = t.eval (envCons (ys 0) ρ)) := by
  intro t
  induction t with
  | var v =>
      intro blk hwf hn
      unfold flattenTerm
      cases v with
      | zero =>
          simp only [SemTerm.hasVar0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
          refine ⟨?_, ?_, ?_⟩
          · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofVar hn⟩
          · intro xs hxs; exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by simp [LinExpr.eval_ofVar, SemTerm.eval, envCons]⟩
          · rintro p rfl ys hys; exact ⟨hys, by simp [LinExpr.eval_ofVar, SemTerm.eval, envCons]⟩
      | succ v' =>
          simp only [SemTerm.hasVar0, Bool.not_false, ↓reduceIte, List.mem_singleton]
          refine ⟨?_, ?_, ?_⟩
          · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
          · intro xs hxs; exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by simp [LinExpr.eval_ofParam, SemTerm.unshift, SemTerm.eval, envCons]⟩
          · rintro p rfl ys hys; exact ⟨hys, by simp [LinExpr.eval_ofParam, SemTerm.unshift, SemTerm.eval, envCons]⟩
  | const c =>
      intro blk hwf hn
      unfold flattenTerm
      simp only [SemTerm.hasVar0, Bool.not_false, ↓reduceIte, List.mem_singleton]
      refine ⟨?_, ?_, ?_⟩
      · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
      · intro xs hxs; exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by simp [LinExpr.eval_ofParam, SemTerm.unshift, SemTerm.eval]⟩
      · rintro p rfl ys hys; exact ⟨hys, by simp [LinExpr.eval_ofParam, SemTerm.unshift, SemTerm.eval]⟩
  | add a b iha ihb =>
      intro blk hwf hn
      unfold flattenTerm
      by_cases hv : (SemTerm.add a b).hasVar0 = false
      · simp only [hv, Bool.not_false, ↓reduceIte, List.mem_singleton]
        refine ⟨?_, ?_, ?_⟩
        · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
        · intro xs hxs
          exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
        · rintro p rfl ys hys
          exact ⟨hys, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
      · have hv' : (SemTerm.add a b).hasVar0 = true := by cases h : (SemTerm.add a b).hasVar0 <;> simp_all
        simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨ha_wf, ha_fwd, ha_bwd⟩ := iha blk hwf hn
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_flatMap, List.mem_map] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, ⟨eb, blk2⟩, h2, rfl⟩
          have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
          have ⟨hb_wf, _, _⟩ := ihb blk1 hwf1 (Nat.le_trans hn hn1)
          have ⟨hwf2, hn2, hbb⟩ := hb_wf (eb, blk2) h2
          exact ⟨hwf2, Nat.le_trans hn1 hn2,
            LinExpr.boundedBy_add (LinExpr.boundedBy_mono hn2 hba) hbb⟩
        · intro xs hxs
          rcases ha_fwd xs hxs with ⟨⟨ea, blk1⟩, h1, ys1, hys1_eq, hys1_ev, hea_ev⟩
          have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
          have ⟨_, hb_fwd, _⟩ := ihb blk1 hwf1 (Nat.le_trans hn hn1)
          rcases hb_fwd ys1 hys1_ev with ⟨⟨eb, blk2⟩, h2, ys2, hys2_eq, hys2_ev, heb_ev⟩
          refine ⟨(ea.add eb, blk2),
            List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_map.mpr ⟨(eb, blk2), h2, rfl⟩⟩,
            ys2, fun i hi => (hys2_eq i (Nat.lt_of_lt_of_le hi hn1)).trans (hys1_eq i hi), hys2_ev, ?_⟩
          rw [LinExpr.eval_add, LinExpr.eval_agree hba hys2_eq, hea_ev, heb_ev, hys1_eq 0 hn]
          rfl
        · intro p hp ys hys
          simp only [List.mem_flatMap, List.mem_map] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, ⟨eb, blk2⟩, h2, rfl⟩
          have ⟨hwf1, hn1, _⟩ := ha_wf (ea, blk1) h1
          have ⟨_, _, hb_bwd⟩ := ihb blk1 hwf1 (Nat.le_trans hn hn1)
          have ⟨hblk1, heb⟩ := hb_bwd (eb, blk2) h2 ys hys
          have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
          exact ⟨hblk, by rw [LinExpr.eval_add, hea, heb]; rfl⟩
  | smul c a iha =>
      intro blk hwf hn
      unfold flattenTerm
      by_cases hv : (SemTerm.smul c a).hasVar0 = false
      · simp only [hv, Bool.not_false, ↓reduceIte, List.mem_singleton]
        refine ⟨?_, ?_, ?_⟩
        · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
        · intro xs hxs
          exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
        · rintro p rfl ys hys
          exact ⟨hys, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
      · have hv' : (SemTerm.smul c a).hasVar0 = true := by cases h : (SemTerm.smul c a).hasVar0 <;> simp_all
        simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨ha_wf, ha_fwd, ha_bwd⟩ := iha blk hwf hn
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_map] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, rfl⟩
          have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
          exact ⟨hwf1, hn1, LinExpr.boundedBy_smul c hba⟩
        · intro xs hxs
          rcases ha_fwd xs hxs with ⟨⟨ea, blk1⟩, h1, ys1, hys1_eq, hys1_ev, hea_ev⟩
          refine ⟨(ea.smul c, blk1), List.mem_map.mpr ⟨(ea, blk1), h1, rfl⟩,
            ys1, hys1_eq, hys1_ev, ?_⟩
          rw [LinExpr.eval_smul, hea_ev]; rfl
        · intro p hp ys hys
          simp only [List.mem_map] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, rfl⟩
          have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hys
          exact ⟨hblk, by rw [LinExpr.eval_smul, hea]; rfl⟩
  | div d a iha =>
      intro blk hwf hn
      unfold flattenTerm
      by_cases hv : (SemTerm.div d a).hasVar0 = false
      · simp only [hv, Bool.not_false, ↓reduceIte, List.mem_singleton]
        refine ⟨?_, ?_, ?_⟩
        · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
        · intro xs hxs
          exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
        · rintro p rfl ys hys
          exact ⟨hys, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
      · have hv' : (SemTerm.div d a).hasVar0 = true := by cases h : (SemTerm.div d a).hasVar0 <;> simp_all
        simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hd0 : d = 0
        · simp only [hd0, ↓reduceIte, List.mem_singleton]
          refine ⟨?_, ?_, ?_⟩
          · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_zero _⟩
          · intro xs hxs; exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]⟩
          · rintro p rfl ys hys; exact ⟨hys, by simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]⟩
        · simp only [hd0, ↓reduceIte]
          have ⟨ha_wf, ha_fwd, ha_bwd⟩ := iha blk hwf hn
          refine ⟨?_, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_flatMap, List.mem_cons, List.mem_singleton] at hp
            rcases hp with ⟨⟨ea, blk1⟩, h1, rfl | rfl | hfalse⟩
            · have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
              have hle : blk1.nVars ≤ blk1.nVars + 1 := Nat.le_succ _
              have hq : (LinExpr.ofVar blk1.nVars).boundedBy (blk1.nVars + 1) :=
                LinExpr.boundedBy_ofVar (Nat.lt_succ_self _)
              have hba' := LinExpr.boundedBy_mono hle hba
              refine ⟨⟨fun q hqmem => ⟨Nat.lt_of_lt_of_le (hwf1.1 q hqmem).1 hle, Nat.lt_of_lt_of_le (hwf1.1 q hqmem).2 hle⟩,
                ⟨?_, fun c hc => LinExpr.boundedBy_mono hle (hwf1.2.2 c hc)⟩⟩, Nat.le_trans hn1 hle, hq⟩
              intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | rfl | hrest
              · exact LinExpr.boundedBy_sub hba' (LinExpr.boundedBy_smul _ hq)
              · exact LinExpr.boundedBy_sub (LinExpr.boundedBy_add (LinExpr.boundedBy_smul _ hq) (LinExpr.boundedBy_ofConst _ _)) hba'
              · exact LinExpr.boundedBy_mono hle (hwf1.2.1 e hrest)
            · have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
              have hle : blk1.nVars ≤ blk1.nVars + 1 := Nat.le_succ _
              have hq : ((LinExpr.ofVar blk1.nVars).neg.add (LinExpr.ofConst (-1))).boundedBy (blk1.nVars + 1) :=
                LinExpr.boundedBy_add (LinExpr.boundedBy_neg (LinExpr.boundedBy_ofVar (Nat.lt_succ_self _))) (LinExpr.boundedBy_ofConst _ _)
              have hba' := LinExpr.boundedBy_mono hle hba
              refine ⟨⟨fun q hqmem => ⟨Nat.lt_of_lt_of_le (hwf1.1 q hqmem).1 hle, Nat.lt_of_lt_of_le (hwf1.1 q hqmem).2 hle⟩,
                ⟨?_, fun c hc => LinExpr.boundedBy_mono hle (hwf1.2.2 c hc)⟩⟩, Nat.le_trans hn1 hle, hq⟩
              intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | rfl | hrest
              · exact LinExpr.boundedBy_sub hba' (LinExpr.boundedBy_smul _ hq)
              · exact LinExpr.boundedBy_sub (LinExpr.boundedBy_add (LinExpr.boundedBy_smul _ hq) (LinExpr.boundedBy_ofConst _ _)) hba'
              · exact LinExpr.boundedBy_mono hle (hwf1.2.1 e hrest)
            · simp only [List.not_mem_nil] at hfalse
          · intro xs hxs
            rcases ha_fwd xs hxs with ⟨⟨ea, blk1⟩, h1, ys1, hys1_eq, hys1_ev, hea_ev⟩
            have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
            let val := ea.eval ys1 ρ
            let q := val / (d : Int)
            have hdiv := Int.emod_add_mul_ediv val (d : Int)
            have hrem0 : 0 ≤ val % (d : Int) := Int.emod_nonneg val (by omega)
            have hremlt : val % (d : Int) < (d : Int) := Int.emod_lt_of_pos val (by omega)
            by_cases hq0 : 0 ≤ q
            · let ys2 := updNat ys1 blk1.nVars q.toNat
              have hagree : ∀ i < blk1.nVars, ys2 i = ys1 i := fun i hi => by simp [ys2, updNat, Nat.ne_of_lt hi]
              refine ⟨_, List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_cons_self ..⟩, ys2,
                fun i hi => (hagree i (Nat.lt_of_lt_of_le hi hn1)).trans (hys1_eq i hi), ?_, ?_⟩
              · have hblk1 := (FlatBlock.evalAt_agree hwf1 hagree ρ).mpr hys1_ev
                refine ⟨hblk1.1, ⟨?_, hblk1.2.2⟩⟩
                intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | rfl | hrest
                · rw [LinExpr.eval_sub, LinExpr.eval_smul, LinExpr.eval_ofVar, LinExpr.eval_agree hba hagree]
                  simp only [ys2, updNat, ↓reduceIte, Int.toNat_of_nonneg hq0]
                  dsimp only [q, val] at hdiv hrem0 hremlt ⊢; omega
                · rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_ofVar,
                      LinExpr.eval_ofConst, LinExpr.eval_agree hba hagree]
                  simp only [ys2, updNat, ↓reduceIte, Int.toNat_of_nonneg hq0]
                  dsimp only [q, val] at hdiv hrem0 hremlt ⊢; omega
                · exact hblk1.2.1 e hrest
              · rw [LinExpr.eval_ofVar]
                simp only [ys2, updNat, ↓reduceIte, Int.toNat_of_nonneg hq0, SemTerm.eval, hd0, ↓reduceIte]
                rw [← hea_ev]
            · let qNat : Nat := (-q - 1).toNat
              let ys2 := updNat ys1 blk1.nVars qNat
              have hagree : ∀ i < blk1.nVars, ys2 i = ys1 i := fun i hi => by simp [ys2, updNat, Nat.ne_of_lt hi]
              have hqeq : -((qNat : Int)) + -1 = q := by omega
              refine ⟨_, List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ys2,
                fun i hi => (hagree i (Nat.lt_of_lt_of_le hi hn1)).trans (hys1_eq i hi), ?_, ?_⟩
              · have hblk1 := (FlatBlock.evalAt_agree hwf1 hagree ρ).mpr hys1_ev
                refine ⟨hblk1.1, ⟨?_, hblk1.2.2⟩⟩
                intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | rfl | hrest
                · rw [LinExpr.eval_sub, LinExpr.eval_smul, LinExpr.eval_add, LinExpr.eval_neg,
                      LinExpr.eval_ofVar, LinExpr.eval_ofConst, LinExpr.eval_agree hba hagree]
                  simp only [ys2, updNat, ↓reduceIte, hqeq]
                  dsimp only [q, val] at hdiv hrem0 hremlt ⊢; omega
                · rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_add, LinExpr.eval_neg,
                      LinExpr.eval_ofVar, LinExpr.eval_ofConst, LinExpr.eval_ofConst, LinExpr.eval_agree hba hagree]
                  simp only [ys2, updNat, ↓reduceIte, hqeq]
                  dsimp only [q, val] at hdiv hrem0 hremlt ⊢; omega
                · exact hblk1.2.1 e hrest
              · rw [LinExpr.eval_add, LinExpr.eval_neg, LinExpr.eval_ofVar, LinExpr.eval_ofConst]
                simp only [ys2, updNat, ↓reduceIte, hqeq, SemTerm.eval, hd0, ↓reduceIte]
                rw [← hea_ev]
          · intro p hp ys hys
            simp only [List.mem_flatMap, List.mem_cons] at hp
            rcases hp with ⟨⟨ea, blk1⟩, h1, rfl | rfl | hfalse⟩
            · dsimp only at hys
              have hblk1 : blk1.evalAt ys ρ :=
                ⟨hys.1, ⟨fun e he => hys.2.1 e (by simp [he]), hys.2.2⟩⟩
              have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
              dsimp only at hea
              have hi1 := hys.2.1 _ (List.mem_cons_self ..)
              have hi2 := hys.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              rw [LinExpr.eval_sub, LinExpr.eval_smul, LinExpr.eval_ofVar] at hi1
              rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hi2
              refine ⟨hblk, ?_⟩
              rw [LinExpr.eval_ofVar]
              simp only [SemTerm.eval, hd0, ↓reduceIte, ← hea]
              have hdiv := Int.emod_add_mul_ediv (ea.eval ys ρ) (d : Int)
              have hmod0 : 0 ≤ ea.eval ys ρ % (d : Int) := Int.emod_nonneg _ (by omega)
              have hmodlt : ea.eval ys ρ % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ (by omega)
              by_cases hgt : ea.eval ys ρ / (d : Int) < (ys blk1.nVars : Int)
              · have : (d : Int) ≤ (d : Int) * ((ys blk1.nVars : Int) - ea.eval ys ρ / (d : Int)) := by
                  have h1 : 1 ≤ (ys blk1.nVars : Int) - ea.eval ys ρ / (d : Int) := by omega
                  have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)
                  simpa using this
                rw [Int.mul_sub] at this
                omega
              · by_cases hlt : (ys blk1.nVars : Int) < ea.eval ys ρ / (d : Int)
                · have : (d : Int) ≤ (d : Int) * (ea.eval ys ρ / (d : Int) - (ys blk1.nVars : Int)) := by
                    have h1 : 1 ≤ ea.eval ys ρ / (d : Int) - (ys blk1.nVars : Int) := by omega
                    have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)
                    simpa using this
                  rw [Int.mul_sub] at this
                  omega
                · omega
            · dsimp only at hys
              have hblk1 : blk1.evalAt ys ρ :=
                ⟨hys.1, ⟨fun e he => hys.2.1 e (by simp [he]), hys.2.2⟩⟩
              have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
              dsimp only at hea
              have hi1 := hys.2.1 _ (List.mem_cons_self ..)
              have hi2 := hys.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              let qv : Int := -(ys blk1.nVars : Int) + -1
              rw [LinExpr.eval_sub, LinExpr.eval_smul, LinExpr.eval_add, LinExpr.eval_neg, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hi1
              rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_add, LinExpr.eval_neg, LinExpr.eval_ofVar, LinExpr.eval_ofConst, LinExpr.eval_ofConst] at hi2
              refine ⟨hblk, ?_⟩
              rw [LinExpr.eval_add, LinExpr.eval_neg, LinExpr.eval_ofVar, LinExpr.eval_ofConst]
              simp only [SemTerm.eval, hd0, ↓reduceIte, ← hea]
              have hdiv := Int.emod_add_mul_ediv (ea.eval ys ρ) (d : Int)
              have hmod0 : 0 ≤ ea.eval ys ρ % (d : Int) := Int.emod_nonneg _ (by omega)
              have hmodlt : ea.eval ys ρ % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ (by omega)
              by_cases hgt : ea.eval ys ρ / (d : Int) < qv
              · have : (d : Int) ≤ (d : Int) * (qv - ea.eval ys ρ / (d : Int)) := by
                  have h1 : 1 ≤ qv - ea.eval ys ρ / (d : Int) := by omega
                  have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)
                  simpa using this
                rw [Int.mul_sub] at this
                dsimp only [qv] at this; omega
              · by_cases hlt : qv < ea.eval ys ρ / (d : Int)
                · have : (d : Int) ≤ (d : Int) * (ea.eval ys ρ / (d : Int) - qv) := by
                    have h1 : 1 ≤ ea.eval ys ρ / (d : Int) - qv := by omega
                    have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)
                    simpa using this
                  rw [Int.mul_sub] at this
                  dsimp only [qv] at this; omega
                · omega
            · exact absurd hfalse List.not_mem_nil
  | exp a iha =>
      intro blk hwf hn
      unfold flattenTerm
      by_cases hv : (SemTerm.exp a).hasVar0 = false
      · simp only [hv, Bool.not_false, ↓reduceIte, List.mem_singleton]
        refine ⟨?_, ?_, ?_⟩
        · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
        · intro xs hxs
          exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
        · rintro p rfl ys hys
          exact ⟨hys, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
      · have hv' : (SemTerm.exp a).hasVar0 = true := by cases h : (SemTerm.exp a).hasVar0 <;> simp_all
        simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨ha_wf, ha_fwd, ha_bwd⟩ := iha blk hwf hn
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_flatMap, List.mem_cons, List.mem_singleton] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, rfl | rfl | hfalse⟩
          · have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
            refine ⟨⟨hwf1.1, ⟨?_, hwf1.2.2⟩⟩, hn1, LinExpr.boundedBy_zero _⟩
            intro e he
            simp only [FlatBlock.addIneq, List.mem_cons] at he
            rcases he with rfl | hrest
            · exact LinExpr.boundedBy_add (LinExpr.boundedBy_neg hba) (LinExpr.boundedBy_ofConst _ _)
            · exact hwf1.2.1 e hrest
          · have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
            dsimp only at hwf1 hn1 hba ⊢
            have hle : blk1.nVars ≤ blk1.nVars + 2 := by omega
            have haV : (LinExpr.ofVar blk1.nVars).boundedBy (blk1.nVars + 2) :=
              LinExpr.boundedBy_ofVar (by omega)
            have hbV : (LinExpr.ofVar (blk1.nVars + 1)).boundedBy (blk1.nVars + 2) :=
              LinExpr.boundedBy_ofVar (by omega)
            have hba' := LinExpr.boundedBy_mono hle hba
            refine ⟨⟨?_, ⟨?_, fun c hc => LinExpr.boundedBy_mono hle (hwf1.2.2 c hc)⟩⟩,
              Nat.le_trans hn1 hle, hbV⟩
            · intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hrest
              · exact ⟨Nat.lt_succ_self _, by dsimp only; omega⟩
              · exact ⟨Nat.lt_of_lt_of_le (hwf1.1 q hrest).1 hle, Nat.lt_of_lt_of_le (hwf1.1 q hrest).2 hle⟩
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | rfl | hrest
              · exact LinExpr.boundedBy_sub haV hba'
              · exact LinExpr.boundedBy_sub hba' haV
              · exact LinExpr.boundedBy_mono hle (hwf1.2.1 e hrest)
          · cases hfalse
        · intro xs hxs
          rcases ha_fwd xs hxs with ⟨⟨ea, blk1⟩, h1, ys1, hys1_eq, hys1_ev, hea_ev⟩
          have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
          by_cases hneg : 0 ≤ ea.eval ys1 ρ
          · let aVal := (ea.eval ys1 ρ).toNat
            let ys2 := updNat (updNat ys1 blk1.nVars aVal) (blk1.nVars + 1) (2 ^ aVal)
            have hagree : ∀ i < blk1.nVars, ys2 i = ys1 i := fun i hi => by
              simp [ys2, updNat, show i ≠ blk1.nVars + 1 by omega, show i ≠ blk1.nVars by omega]
            refine ⟨_, List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
              ys2, fun i hi => (hagree i (Nat.lt_of_lt_of_le hi hn1)).trans (hys1_eq i hi), ?_, ?_⟩
            · have hblk1 := (FlatBlock.evalAt_agree hwf1 hagree ρ).mpr hys1_ev
              refine ⟨?_, ⟨?_, hblk1.2.2⟩⟩
              · intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hrest
                · simp [ys2, updNat, show blk1.nVars ≠ blk1.nVars + 1 by omega]
                · exact hblk1.1 q hrest
              · intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | rfl | hrest
                · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_agree hba hagree]
                  simp [ys2, updNat, show blk1.nVars ≠ blk1.nVars + 1 by omega, aVal, Int.toNat_of_nonneg hneg]
                · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_agree hba hagree]
                  simp [ys2, updNat, show blk1.nVars ≠ blk1.nVars + 1 by omega, aVal, Int.toNat_of_nonneg hneg]
                · exact hblk1.2.1 e hrest
            · rw [LinExpr.eval_ofVar]
              simp only [ys2, updNat, ↓reduceIte, SemTerm.eval, ← hea_ev, hneg, aVal]
              simp
          · refine ⟨_, List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_cons_self ..⟩, ys1,
              fun i hi => hys1_eq i hi, ?_, ?_⟩
            · refine ⟨hys1_ev.1, ⟨?_, hys1_ev.2.2⟩⟩
              intro e he
              simp only [FlatBlock.addIneq, List.mem_cons] at he
              rcases he with rfl | hrest
              · rw [LinExpr.eval_add, LinExpr.eval_neg, LinExpr.eval_ofConst]; omega
              · exact hys1_ev.2.1 e hrest
            · have hz : LinExpr.zero.eval ys1 ρ = 0 := by simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]
              rw [hz]; simp only [SemTerm.eval, ← hea_ev, hneg, ↓reduceIte]
        · intro p hp ys hys
          simp only [List.mem_flatMap, List.mem_cons] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, rfl | rfl | hfalse⟩
          · dsimp only at hys
            have hblk1 : blk1.evalAt ys ρ :=
              ⟨hys.1, ⟨fun e he => hys.2.1 e (by simp [FlatBlock.addIneq, he]), hys.2.2⟩⟩
            have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
            dsimp only at hea
            have hneg := hys.2.1 _ (List.mem_cons_self ..)
            rw [LinExpr.eval_add, LinExpr.eval_neg, LinExpr.eval_ofConst] at hneg
            refine ⟨hblk, ?_⟩
            have hz : LinExpr.zero.eval ys ρ = 0 := by simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]
            have hlt : ¬ (0 ≤ ea.eval ys ρ) := by omega
            rw [hz]; simp only [SemTerm.eval, ← hea, hlt, ↓reduceIte]
          · dsimp only at hys
            have hblk1 : blk1.evalAt ys ρ :=
              ⟨fun q hq => hys.1 q (List.mem_cons_of_mem _ hq),
               ⟨fun e he => hys.2.1 e (by simp [he]), hys.2.2⟩⟩
            have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
            dsimp only at hea
            have hexp : ys (blk1.nVars + 1) = 2 ^ ys blk1.nVars := hys.1 _ (List.mem_cons_self ..)
            have hi1 := hys.2.1 _ (List.mem_cons_self ..)
            have hi2 := hys.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [LinExpr.eval_sub, LinExpr.eval_ofVar] at hi1 hi2
            have heq : ea.eval ys ρ = (ys blk1.nVars : Int) := by omega
            refine ⟨hblk, ?_⟩
            rw [LinExpr.eval_ofVar]
            simp only [SemTerm.eval, ← hea, heq, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
            rw [hexp]; simp
          · exact absurd hfalse List.not_mem_nil
  | lam a iha =>
      intro blk hwf hn
      unfold flattenTerm
      by_cases hv : (SemTerm.lam a).hasVar0 = false
      · simp only [hv, Bool.not_false, ↓reduceIte, List.mem_singleton]
        refine ⟨?_, ?_, ?_⟩
        · rintro p rfl; exact ⟨hwf, Nat.le_refl _, LinExpr.boundedBy_ofParam _ _⟩
        · intro xs hxs
          exact ⟨_, rfl, xs, fun _ _ => rfl, hxs, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
        · rintro p rfl ys hys
          exact ⟨hys, by rw [LinExpr.eval_ofParam, SemTerm.eval_unshift _ _ _ hv]⟩
      · have hv' : (SemTerm.lam a).hasVar0 = true := by cases h : (SemTerm.lam a).hasVar0 <;> simp_all
        simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨ha_wf, ha_fwd, ha_bwd⟩ := iha blk hwf hn
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_flatMap, List.mem_cons, List.mem_singleton] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, rfl | rfl | hfalse⟩
          · have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
            refine ⟨⟨hwf1.1, ⟨?_, hwf1.2.2⟩⟩, hn1, LinExpr.boundedBy_zero _⟩
            intro e he
            simp only [FlatBlock.addIneq, List.mem_cons] at he
            rcases he with rfl | hrest
            · exact LinExpr.boundedBy_neg hba
            · exact hwf1.2.1 e hrest
          · have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
            dsimp only at hwf1 hn1 hba ⊢
            have hle : blk1.nVars ≤ blk1.nVars + 2 := by omega
            have huV : (LinExpr.ofVar blk1.nVars).boundedBy (blk1.nVars + 2) :=
              LinExpr.boundedBy_ofVar (by omega)
            have hwV : (LinExpr.ofVar (blk1.nVars + 1)).boundedBy (blk1.nVars + 2) :=
              LinExpr.boundedBy_ofVar (by omega)
            have hba' := LinExpr.boundedBy_mono hle hba
            refine ⟨⟨?_, ⟨?_, fun c hc => LinExpr.boundedBy_mono hle (hwf1.2.2 c hc)⟩⟩,
              Nat.le_trans hn1 hle, huV⟩
            · intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hrest
              · exact ⟨Nat.lt_succ_self _, by dsimp only; omega⟩
              · exact ⟨Nat.lt_of_lt_of_le (hwf1.1 q hrest).1 hle, Nat.lt_of_lt_of_le (hwf1.1 q hrest).2 hle⟩
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | rfl | hrest
              · exact LinExpr.boundedBy_sub hba' hwV
              · exact LinExpr.boundedBy_sub (LinExpr.boundedBy_add (LinExpr.boundedBy_smul _ hwV) (LinExpr.boundedBy_ofConst _ _)) hba'
              · exact LinExpr.boundedBy_mono hle (hwf1.2.1 e hrest)
          · cases hfalse
        · intro xs hxs
          rcases ha_fwd xs hxs with ⟨⟨ea, blk1⟩, h1, ys1, hys1_eq, hys1_ev, hea_ev⟩
          have ⟨hwf1, hn1, hba⟩ := ha_wf (ea, blk1) h1
          by_cases hpos : 1 ≤ ea.eval ys1 ρ
          · let uVal := Nat.log2 (ea.eval ys1 ρ).toNat
            let ys2 := updNat (updNat ys1 blk1.nVars uVal) (blk1.nVars + 1) (2 ^ uVal)
            have hagree : ∀ i < blk1.nVars, ys2 i = ys1 i := fun i hi => by
              simp [ys2, updNat, show i ≠ blk1.nVars + 1 by omega, show i ≠ blk1.nVars by omega]
            have hle1 : 2 ^ uVal ≤ (ea.eval ys1 ρ).toNat := two_pow_log2_le (by omega)
            have hlt2 : (ea.eval ys1 ρ).toNat < 2 ^ (uVal + 1) := lt_two_pow_log2_succ _
            have hpow2 : 2 ^ (uVal + 1) = 2 * 2 ^ uVal := by rw [Nat.pow_succ]; omega
            refine ⟨_, List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
              ys2, fun i hi => (hagree i (Nat.lt_of_lt_of_le hi hn1)).trans (hys1_eq i hi), ?_, ?_⟩
            · have hblk1 := (FlatBlock.evalAt_agree hwf1 hagree ρ).mpr hys1_ev
              refine ⟨?_, ⟨?_, hblk1.2.2⟩⟩
              · intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hrest
                · simp [ys2, updNat, show blk1.nVars ≠ blk1.nVars + 1 by omega]
                · exact hblk1.1 q hrest
              · intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | rfl | hrest
                · rw [LinExpr.eval_sub, LinExpr.eval_ofVar, LinExpr.eval_agree hba hagree]
                  simp only [ys2, updNat, ↓reduceIte]; omega
                · rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_ofVar,
                      LinExpr.eval_ofConst, LinExpr.eval_agree hba hagree]
                  simp only [ys2, updNat, ↓reduceIte]; omega
                · exact hblk1.2.1 e hrest
            · rw [LinExpr.eval_ofVar]
              simp only [ys2, updNat, show blk1.nVars ≠ blk1.nVars + 1 by omega, ↓reduceIte,
                SemTerm.eval, ← hea_ev, hpos, uVal, natLog2_eq]
          · refine ⟨_, List.mem_flatMap.mpr ⟨(ea, blk1), h1, List.mem_cons_self ..⟩, ys1,
              fun i hi => hys1_eq i hi, ?_, ?_⟩
            · refine ⟨hys1_ev.1, ⟨?_, hys1_ev.2.2⟩⟩
              intro e he
              simp only [FlatBlock.addIneq, List.mem_cons] at he
              rcases he with rfl | hrest
              · rw [LinExpr.eval_neg]; omega
              · exact hys1_ev.2.1 e hrest
            · have hz : LinExpr.zero.eval ys1 ρ = 0 := by simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]
              rw [hz]; simp only [SemTerm.eval, ← hea_ev, hpos, ↓reduceIte]
        · intro p hp ys hys
          simp only [List.mem_flatMap, List.mem_cons] at hp
          rcases hp with ⟨⟨ea, blk1⟩, h1, rfl | rfl | hfalse⟩
          · dsimp only at hys
            have hblk1 : blk1.evalAt ys ρ :=
              ⟨hys.1, ⟨fun e he => hys.2.1 e (by simp [FlatBlock.addIneq, he]), hys.2.2⟩⟩
            have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
            dsimp only at hea
            have hle := hys.2.1 _ (List.mem_cons_self ..)
            rw [LinExpr.eval_neg] at hle
            refine ⟨hblk, ?_⟩
            have hz : LinExpr.zero.eval ys ρ = 0 := by simp [LinExpr.zero, LinExpr.eval, evalCoeffs, SemTerm.eval]
            have hlt : ¬ (1 ≤ ea.eval ys ρ) := by omega
            rw [hz]; simp only [SemTerm.eval, ← hea, hlt, ↓reduceIte]
          · dsimp only at hys
            have hblk1 : blk1.evalAt ys ρ :=
              ⟨fun q hq => hys.1 q (List.mem_cons_of_mem _ hq),
               ⟨fun e he => hys.2.1 e (by simp [he]), hys.2.2⟩⟩
            have ⟨hblk, hea⟩ := ha_bwd (ea, blk1) h1 ys hblk1
            dsimp only at hea
            have hexp : ys (blk1.nVars + 1) = 2 ^ ys blk1.nVars := hys.1 _ (List.mem_cons_self ..)
            have hi1 := hys.2.1 _ (List.mem_cons_self ..)
            have hi2 := hys.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [LinExpr.eval_sub, LinExpr.eval_ofVar] at hi1
            rw [LinExpr.eval_sub, LinExpr.eval_add, LinExpr.eval_smul, LinExpr.eval_ofVar, LinExpr.eval_ofConst] at hi2
            have hpowpos : 1 ≤ 2 ^ ys blk1.nVars := Nat.one_le_pow _ _ (by omega)
            have hpos : 1 ≤ ea.eval ys ρ := by omega
            refine ⟨hblk, ?_⟩
            rw [LinExpr.eval_ofVar]
            simp only [SemTerm.eval, ← hea, hpos, ↓reduceIte, natLog2_eq]
            have hlo : 2 ^ ys blk1.nVars ≤ (ea.eval ys ρ).toNat := by omega
            have hhi : (ea.eval ys ρ).toNat < 2 ^ (ys blk1.nVars + 1) := by
              rw [Nat.pow_succ]; omega
            have hlog_ge : ys blk1.nVars ≤ Nat.log2 (ea.eval ys ρ).toNat := by
              have hlt := lt_two_pow_log2_succ (ea.eval ys ρ).toNat
              apply Classical.byContradiction
              intro hlt'
              have hle' : Nat.log2 (ea.eval ys ρ).toNat + 1 ≤ ys blk1.nVars := by omega
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle'
              omega
            have hlog_le : Nat.log2 (ea.eval ys ρ).toNat ≤ ys blk1.nVars := by
              have hge := two_pow_log2_le (by omega : 1 ≤ (ea.eval ys ρ).toNat)
              apply Classical.byContradiction
              intro hgt'
              have hle' : ys blk1.nVars + 1 ≤ Nat.log2 (ea.eval ys ρ).toNat := by omega
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle'
              omega
            omega
          · exact absurd hfalse List.not_mem_nil

/-- Correctness of `flattenInto` on NNF formulas. -/
theorem flattenInto_spec (ρ : Nat → Int) :
    ∀ (φ : SemForm), φ.isNNF = true →
      ∀ (blk : FlatBlock), blk.wf → 1 ≤ blk.nVars →
        (∀ blk' ∈ flattenInto blk φ, blk'.wf ∧ blk.nVars ≤ blk'.nVars) ∧
        (∀ xs : Nat → Nat, blk.evalAt xs ρ → φ.eval (envCons (xs 0) ρ) →
          ∃ blk' ∈ flattenInto blk φ, ∃ ys : Nat → Nat,
            (∀ i < blk.nVars, ys i = xs i) ∧ blk'.evalAt ys ρ) ∧
        (∀ blk' ∈ flattenInto blk φ, ∀ ys : Nat → Nat, blk'.evalAt ys ρ →
          blk.evalAt ys ρ ∧ φ.eval (envCons (ys 0) ρ)) := by
  intro φ
  induction φ with
  | tt =>
      intro _ blk hwf hn
      simp only [flattenInto, List.mem_singleton, SemForm.eval]
      exact ⟨fun _ h => by subst h; exact ⟨hwf, Nat.le_refl _⟩,
             fun xs hxs _ => ⟨blk, rfl, xs, fun _ _ => rfl, hxs⟩,
             fun _ h ys hys => ⟨by subst h; exact hys, trivial⟩⟩
  | ff =>
      intro _ blk _ _
      simp [flattenInto, SemForm.eval]
  | le0 t =>
      intro _ blk hwf hn
      have ⟨ht_wf, ht_fwd, ht_bwd⟩ := flattenTerm_spec ρ t blk hwf hn
      refine ⟨?_, ?_, ?_⟩
      · intro blk' hblk'
        simp only [flattenInto, List.mem_map] at hblk'
        rcases hblk' with ⟨⟨e, blk1⟩, h1, rfl⟩
        have ⟨hwf1, hn1, hbe⟩ := ht_wf (e, blk1) h1
        refine ⟨⟨hwf1.1, ⟨?_, hwf1.2.2⟩⟩, hn1⟩
        intro e' he'
        simp only [FlatBlock.addIneq, List.mem_cons] at he'
        rcases he' with rfl | hrest
        · exact hbe
        · exact hwf1.2.1 e' hrest
      · intro xs hxs hφ
        rcases ht_fwd xs hxs with ⟨⟨e, blk1⟩, h1, ys, hys_eq, hys_ev, he_ev⟩
        refine ⟨blk1.addIneq e, List.mem_map.mpr ⟨(e, blk1), h1, rfl⟩, ys, hys_eq, ?_⟩
        refine ⟨hys_ev.1, ⟨?_, hys_ev.2.2⟩⟩
        intro e' he'
        simp only [FlatBlock.addIneq, List.mem_cons] at he'
        rcases he' with rfl | hrest
        · rw [he_ev]; exact hφ
        · exact hys_ev.2.1 e' hrest
      · intro blk' hblk' ys hys
        simp only [flattenInto, List.mem_map] at hblk'
        rcases hblk' with ⟨⟨e, blk1⟩, h1, rfl⟩
        have hblk1 : blk1.evalAt ys ρ :=
          ⟨hys.1, ⟨fun e' he' => hys.2.1 e' (by simp [FlatBlock.addIneq, he']), hys.2.2⟩⟩
        have ⟨hblk, he⟩ := ht_bwd (e, blk1) h1 ys hblk1
        have he0 := hys.2.1 e (List.mem_cons_self ..)
        rw [he] at he0
        exact ⟨hblk, he0⟩
  | dvd m t =>
      intro _ blk hwf hn
      have ⟨ht_wf, ht_fwd, ht_bwd⟩ := flattenTerm_spec ρ t blk hwf hn
      refine ⟨?_, ?_, ?_⟩
      · intro blk' hblk'
        simp only [flattenInto, List.mem_map] at hblk'
        rcases hblk' with ⟨⟨e, blk1⟩, h1, rfl⟩
        have ⟨hwf1, hn1, hbe⟩ := ht_wf (e, blk1) h1
        refine ⟨⟨hwf1.1, ⟨hwf1.2.1, ?_⟩⟩, hn1⟩
        intro c hc
        simp only [FlatBlock.addCong, List.mem_cons] at hc
        rcases hc with rfl | hrest
        · exact hbe
        · exact hwf1.2.2 c hrest
      · intro xs hxs hφ
        rcases ht_fwd xs hxs with ⟨⟨e, blk1⟩, h1, ys, hys_eq, hys_ev, he_ev⟩
        refine ⟨blk1.addCong ⟨m, e⟩, List.mem_map.mpr ⟨(e, blk1), h1, rfl⟩, ys, hys_eq, ?_⟩
        refine ⟨hys_ev.1, ⟨hys_ev.2.1, ?_⟩⟩
        intro c hc
        simp only [FlatBlock.addCong, List.mem_cons] at hc
        rcases hc with rfl | hrest
        · simp only [LinCong.eval, he_ev]; exact hφ
        · exact hys_ev.2.2 c hrest
      · intro blk' hblk' ys hys
        simp only [flattenInto, List.mem_map] at hblk'
        rcases hblk' with ⟨⟨e, blk1⟩, h1, rfl⟩
        have hblk1 : blk1.evalAt ys ρ :=
          ⟨hys.1, ⟨hys.2.1, fun c hc => hys.2.2 c (by simp [FlatBlock.addCong, hc])⟩⟩
        have ⟨hblk, he⟩ := ht_bwd (e, blk1) h1 ys hblk1
        have hc0 := hys.2.2 ⟨m, e⟩ (List.mem_cons_self ..)
        simp only [LinCong.eval, he] at hc0
        exact ⟨hblk, hc0⟩
  | and φ ψ ih1 ih2 =>
      intro hnnf blk hwf hn
      simp only [SemForm.isNNF, Bool.and_eq_true] at hnnf
      have ⟨h1_wf, h1_fwd, h1_bwd⟩ := ih1 hnnf.1 blk hwf hn
      refine ⟨?_, ?_, ?_⟩
      · intro blk' hblk'
        simp only [flattenInto, List.mem_flatMap] at hblk'
        rcases hblk' with ⟨blk1, h1, h2⟩
        have ⟨hwf1, hn1⟩ := h1_wf blk1 h1
        have ⟨h2_wf, _, _⟩ := ih2 hnnf.2 blk1 hwf1 (Nat.le_trans hn hn1)
        have ⟨hwf2, hn2⟩ := h2_wf blk' h2
        exact ⟨hwf2, Nat.le_trans hn1 hn2⟩
      · intro xs hxs ⟨hφ, hψ⟩
        rcases h1_fwd xs hxs hφ with ⟨blk1, h1, ys1, hys1_eq, hys1_ev⟩
        have ⟨hwf1, hn1⟩ := h1_wf blk1 h1
        have ⟨_, h2_fwd, _⟩ := ih2 hnnf.2 blk1 hwf1 (Nat.le_trans hn hn1)
        have hψ' : ψ.eval (envCons (ys1 0) ρ) := by rw [hys1_eq 0 hn]; exact hψ
        rcases h2_fwd ys1 hys1_ev hψ' with ⟨blk2, h2, ys2, hys2_eq, hys2_ev⟩
        exact ⟨blk2, List.mem_flatMap.mpr ⟨blk1, h1, h2⟩, ys2,
          fun i hi => (hys2_eq i (Nat.lt_of_lt_of_le hi hn1)).trans (hys1_eq i hi), hys2_ev⟩
      · intro blk' hblk' ys hys
        simp only [flattenInto, List.mem_flatMap] at hblk'
        rcases hblk' with ⟨blk1, h1, h2⟩
        have ⟨hwf1, hn1⟩ := h1_wf blk1 h1
        have ⟨_, _, h2_bwd⟩ := ih2 hnnf.2 blk1 hwf1 (Nat.le_trans hn hn1)
        have ⟨hblk1, hψ⟩ := h2_bwd blk' h2 ys hys
        have ⟨hblk, hφ⟩ := h1_bwd blk1 h1 ys hblk1
        exact ⟨hblk, ⟨hφ, hψ⟩⟩
  | or φ ψ ih1 ih2 =>
      intro hnnf blk hwf hn
      simp only [SemForm.isNNF, Bool.and_eq_true] at hnnf
      have ⟨h1_wf, h1_fwd, h1_bwd⟩ := ih1 hnnf.1 blk hwf hn
      have ⟨h2_wf, h2_fwd, h2_bwd⟩ := ih2 hnnf.2 blk hwf hn
      refine ⟨?_, ?_, ?_⟩
      · intro blk' hblk'
        simp only [flattenInto, List.mem_append] at hblk'
        rcases hblk' with h1 | h2
        · exact h1_wf blk' h1
        · exact h2_wf blk' h2
      · intro xs hxs hφψ
        rcases hφψ with hφ | hψ
        · rcases h1_fwd xs hxs hφ with ⟨blk', h1, ys, hys_eq, hys_ev⟩
          exact ⟨blk', List.mem_append_left _ h1, ys, hys_eq, hys_ev⟩
        · rcases h2_fwd xs hxs hψ with ⟨blk', h2, ys, hys_eq, hys_ev⟩
          exact ⟨blk', List.mem_append_right _ h2, ys, hys_eq, hys_ev⟩
      · intro blk' hblk' ys hys
        simp only [flattenInto, List.mem_append] at hblk'
        rcases hblk' with h1 | h2
        · have ⟨hblk, hφ⟩ := h1_bwd blk' h1 ys hys
          exact ⟨hblk, Or.inl hφ⟩
        · have ⟨hblk, hψ⟩ := h2_bwd blk' h2 ys hys
          exact ⟨hblk, Or.inr hψ⟩
  | not _ => intro h; simp [SemForm.isNNF] at h
  | ex _ => intro h; simp [SemForm.isNNF] at h

/-- Main flattening theorem: for any quantifier-free `φ`,
`(∃ x : Nat, φ.eval (envCons x ρ)) ↔ (∃ blk ∈ flattenForm φ, blk.sat ρ)`. -/
theorem flattenForm_iff (ρ : Nat → Int) (φ : SemForm) (hqf : φ.isQF = true) :
    (∃ x : Nat, φ.eval (envCons x ρ)) ↔ (∃ blk ∈ flattenForm φ, blk.sat ρ) := by
  have hnnf := toNNF_isNNF true φ hqf
  have hwf0 : (FlatBlock.mk 1 [] ⟨[], []⟩).wf :=
    ⟨fun _ h => absurd h List.not_mem_nil,
     ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩⟩
  have ⟨_, hfwd, hbwd⟩ := flattenInto_spec ρ (toNNF true φ) hnnf ⟨1, [], ⟨[], []⟩⟩ hwf0 (Nat.le_refl 1)
  unfold flattenForm
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (toNNF true φ).eval (envCons x ρ) := by
      rw [toNNF_iff (envCons x ρ) true φ hqf]; exact hx
    let xs0 : Nat → Nat := fun _ => x
    have hxs0 : (FlatBlock.mk 1 [] ⟨[], []⟩).evalAt xs0 ρ :=
      ⟨fun _ h => absurd h List.not_mem_nil,
       ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩⟩
    rcases hfwd xs0 hxs0 hx' with ⟨blk, hblk, ys, _, hys⟩
    exact ⟨blk, hblk, ys, hys⟩
  · rintro ⟨blk, hblk, ys, hys⟩
    have ⟨_, hφ'⟩ := hbwd blk hblk ys hys
    rw [toNNF_iff (envCons (ys 0) ρ) true φ hqf] at hφ'
    exact ⟨ys 0, hφ'⟩

end FODecide.Semenov
