module

public import NotWrong.Tactics.Procedures.RealExpRobinson
public import NotWrong.Tactics.Procedures.RealExpValRing
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiAxiom

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Existential Normal Form Reduction for `IsExistentiallyClosed`

This module reduces Robinson's existential closedness condition `IsExistentiallyClosed mwFullAxioms`
to polynomial systems in `(x_0, ..., x_{n-1}, exp(x_0), ..., exp(x_{n-1}))` with coefficients in `M`:
- Step 1: Extract a satisfied conjunction of atomic literals (`s = t` or `s ≠ t`) from any
  quantifier-free `REForm` satisfied at `b ∈ N^k`.
- Step 2: Eliminate disequalities `s ≠ t` via Rabinowitsch's trick `∃ u, (s - t) * u - 1 = 0`.
- Step 3: Flatten arbitrarily nested `exp(s)` terms into `MvPolynomial (Fin (n + n)) M` equations.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories

/-- Existential closedness restricted to systems of exponential polynomial equations
`P_i(x_0, ..., x_{n-1}, exp(x_0), ..., exp(x_{n-1})) = 0` with coefficients in `M`. -/
def IsPolySysEC (ax : ℕ → Option REForm)
    (hExt : ∀ idx φ, mwAxioms idx = some φ → ∃ idx', ax idx' = some φ) : Prop :=
  ∀ (M N : Type) [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (hM : ModelsAx ax M) (hN : ModelsAx ax N)
    (ι : M ↪[ringUnaryLang] N),
    have hM_mw : ModelsMW M := fun idx φ h => by
      obtain ⟨idx', h'⟩ := hExt idx φ h; exact hM idx' φ h'
    have hN_mw : ModelsMW N := fun idx φ h => by
      obtain ⟨idx', h'⟩ := hExt idx φ h; exact hN idx' φ h'
    letI : Field M := mwField hM_mw
    letI : Field N := mwField hN_mw
    ∀ (n r : ℕ) (P : Fin r → MvPolynomial (Fin (n + n)) M),
      (∃ b : Fin n → N, ∀ i : Fin r,
        aeval (expLiftRing (mExp (M := N)) n b)
          (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (P i)) = 0) →
      (∃ c : Fin n → M, ∀ i : Fin r,
        aeval (expLiftRing (mExp (M := M)) n c) (P i) = 0)

/-! ## Step 1: Literal Extraction from Quantifier-Free `REForm` -/

/-- A literal `(s, t, pos)` represents `s = t` if `pos = true` and `s ≠ t` if `pos = false`. -/
abbrev RELiteral := RETerm × RETerm × Bool

def evalLiteral {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M)
    (lit : RELiteral) : Prop :=
  if lit.2.2 then lit.1.eval fenv benv = lit.2.1.eval fenv benv
  else lit.1.eval fenv benv ≠ lit.2.1.eval fenv benv

lemma extract_literals {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (fM : ℕ → M) (fN : ℕ → N) (benvN : List N) (k : ℕ) :
    ∀ (φ : REForm) (_hqf : φ.isQF = true) (_hlc : φ.lcAt k = true)
      (pol : Bool),
      (if pol then φ.eval fN benvN else ¬ φ.eval fN benvN) →
      ∃ lits : List RELiteral,
        (∀ lit ∈ lits, lit.1.lcAt k = true ∧ lit.2.1.lcAt k = true ∧ evalLiteral fN benvN lit) ∧
        (∀ benvM : List M, (∀ lit ∈ lits, evalLiteral fM benvM lit) →
          if pol then φ.eval fM benvM else ¬ φ.eval fM benvM)
  | .bot, _, _, pol, h => by
      cases pol
      · refine ⟨[], by simp, fun _ _ => by simp [REForm.eval]⟩
      · simp [REForm.eval] at h
  | .eq s t, _, hlc, pol, h => by
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      refine ⟨[(s, t, pol)], ?_, ?_⟩
      · intro lit hlit
        rw [List.mem_singleton] at hlit; subst hlit
        refine ⟨hlc.1, hlc.2, ?_⟩
        cases pol <;> simpa [evalLiteral, REForm.eval] using h
      · intro benvM hM
        have h1 := hM (s, t, pol) List.mem_cons_self
        cases pol <;> simpa [evalLiteral, REForm.eval] using h1
  | .imp ψ₁ ψ₂, hqf, hlc, pol, h => by
      simp only [REForm.isQF, Bool.and_eq_true] at hqf
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      cases pol
      · simp only [Bool.false_eq_true, ↓reduceIte, REForm.eval, Classical.not_imp] at h
        obtain ⟨l1, hl1_ok, hl1_imp⟩ :=
          extract_literals fM fN benvN k ψ₁ hqf.1 hlc.1 true h.1
        obtain ⟨l2, hl2_ok, hl2_imp⟩ :=
          extract_literals fM fN benvN k ψ₂ hqf.2 hlc.2 false h.2
        refine ⟨l1 ++ l2, ?_, ?_⟩
        · intro lit hlit
          rcases List.mem_append.mp hlit with h1 | h2
          · exact hl1_ok lit h1
          · exact hl2_ok lit h2
        · intro benvM hM
          simp only [Bool.false_eq_true, ↓reduceIte, REForm.eval, Classical.not_imp]
          exact ⟨hl1_imp benvM fun l hl => hM l (List.mem_append_left l2 hl),
            hl2_imp benvM fun l hl => hM l (List.mem_append_right l1 hl)⟩
      · simp only [↓reduceIte, REForm.eval] at h
        by_cases h1 : ψ₁.eval fN benvN
        · obtain ⟨l2, hl2_ok, hl2_imp⟩ :=
            extract_literals fM fN benvN k ψ₂ hqf.2 hlc.2 true (h h1)
          exact ⟨l2, hl2_ok, fun benvM hM _ => hl2_imp benvM hM⟩
        · obtain ⟨l1, hl1_ok, hl1_imp⟩ :=
            extract_literals fM fN benvN k ψ₁ hqf.1 hlc.1 false h1
          exact ⟨l1, hl1_ok, fun benvM hM hM1 => absurd hM1 (hl1_imp benvM hM)⟩
  | .all _, hqf, _, _, _ => by simp [REForm.isQF] at hqf

/-! ## Step 2: Flattening `RETerm`s into `MvPolynomial (Fin (n + n)) M` -/

/-- Reindexing map `Fin (n + n) → Fin ((n + extra) + (n + extra))` sending `X_k ↦ X_k` and
`Y_k ↦ Y_k` (for `k < n`). -/
def embedVarIdx (n extra : ℕ) : Fin (n + n) → Fin ((n + extra) + (n + extra)) :=
  fun k =>
    if h : k.1 < n then ⟨k.1, by omega⟩
    else ⟨(n + extra) + (k.1 - n), by omega⟩

lemma expLiftRing_embedVarIdx {R : Type*} (f : R → R) (n extra : ℕ)
    (v : Fin (n + extra) → R) (k : Fin (n + n)) :
    expLiftRing f (n + extra) v (embedVarIdx n extra k) =
      expLiftRing f n (fun i => v (Fin.castAdd extra i)) k := by
  simp only [embedVarIdx, expLiftRing]
  by_cases h : k.1 < n
  · have h' : k.1 < n + extra := by omega
    simp [dif_pos h, dif_pos h']
  · have h' : ¬ ((n + extra) + (k.1 - n) < n + extra) := by omega
    have hsub : (n + extra) + (k.1 - n) - (n + extra) = k.1 - n := by omega
    simp only [dif_neg h, dif_neg h']
    congr 2
    ext; simpa using hsub

lemma aeval_rename_embedVarIdx {R : Type*} [CommRing R] (f : R → R) (n extra : ℕ)
    (v : Fin (n + extra) → R) (P : MvPolynomial (Fin (n + n)) R) :
    aeval (expLiftRing f (n + extra) v) (MvPolynomial.rename (embedVarIdx n extra) P) =
      aeval (expLiftRing f n (fun i => v (Fin.castAdd extra i))) P := by
  rw [MvPolynomial.aeval_rename]
  have hfun : expLiftRing f (n + extra) v ∘ embedVarIdx n extra =
      expLiftRing f n (fun i => v (Fin.castAdd extra i)) :=
    funext fun k => expLiftRing_embedVarIdx f n extra v k
  rw [hfun]

lemma expLiftRing_finCongr {R : Type*} (f : R → R) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (v : Fin n₂ → R) :
    expLiftRing f n₁ (fun i => v (finCongr h i)) ∘ finCongr (congr_arg (fun x => x + x) h.symm) =
      expLiftRing f n₂ v := by
  subst h; rfl

/-- Helper: structure equality `inferInstance = ringUnaryStructure M mExp` for `ModelsMW M`. -/
lemma mw_structure_eq' {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M) :
    letI : CommRing M := mwCommRing hM
    (inferInstance : ringUnaryLang.Structure M) = ringUnaryStructure M (mExp (M := M)) := by
  letI : CommRing M := mwCommRing hM
  ext n fn v
  · cases fn with
    | zero => have hv : v = ![] := Subsingleton.elim _ _; subst hv; rfl
    | one => have hv : v = ![] := Subsingleton.elim _ _; subst hv; rfl
    | neg => have hv : v = ![v 0] := by ext i; fin_cases i; rfl
             rw [hv]; rfl
    | add => have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
             rw [hv]; rfl
    | mul => have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
             rw [hv]; rfl
    | f => have hv : v = ![v 0] := by ext i; fin_cases i; rfl
           rw [hv]; rfl
  · cases fn

/-- Flatten a single `RETerm` with `k` variable bvars and free-variable environment `fenv : ℕ → M`
into a polynomial in `MvPolynomial (Fin ((n + extra) + (n + extra))) M` plus auxiliary equations. -/
lemma flatten_reTerm {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {k : ℕ} (fenv : ℕ → M) :
    letI : Field M := mwField hM
    letI : Field N := mwField hN
    ∀ (t : RETerm) (_hlc : t.lcAt k = true)
      (n : ℕ) (_hkn : k ≤ n) (b : Fin n → N),
      ∃ (extra : ℕ) (b_ext : Fin (n + extra) → N)
        (eqs : List (MvPolynomial (Fin ((n + extra) + (n + extra))) M))
        (P : MvPolynomial (Fin ((n + extra) + (n + extra))) M),
        (∀ i : Fin n, b_ext (Fin.castAdd extra i) = b i) ∧
        (∀ E ∈ eqs, aeval (expLiftRing (mExp (M := N)) (n + extra) b_ext)
          (MvPolynomial.map (embRingHom hM hN ι) E) = 0) ∧
        aeval (expLiftRing (mExp (M := N)) (n + extra) b_ext)
          (MvPolynomial.map (embRingHom hM hN ι) P) =
          t.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) ∧
        (∀ c_ext : Fin (n + extra) → M,
          (∀ E ∈ eqs, aeval (expLiftRing (mExp (M := M)) (n + extra) c_ext) E = 0) →
          aeval (expLiftRing (mExp (M := M)) (n + extra) c_ext) P =
            t.eval fenv (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩))) := by
  letI : Field M := mwField hM
  letI : Field N := mwField hN
  let emb : M →+* N := embRingHom hM hN ι
  intro t
  induction t with
  | fvar idx =>
      intro _ n _ b
      refine ⟨0, b, [], MvPolynomial.C (fenv idx), fun _ => rfl, by simp, ?_, ?_⟩
      · rw [MvPolynomial.map_C, aeval_C]; rfl
      · intro _ _; rw [aeval_C]; rfl
  | bvar idx =>
      intro hlc n hkn b
      simp only [RETerm.lcAt, decide_eq_true_eq] at hlc
      refine ⟨0, b, [], MvPolynomial.X ⟨idx, by omega⟩, fun _ => rfl, by simp, ?_, ?_⟩
      · rw [MvPolynomial.map_X, aeval_X]
        simp only [expLiftRing, show idx < n + 0 by omega, ↓reduceDIte]
        change b ⟨idx, _⟩ = (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)).getD idx _
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlc]; rfl
      · intro c_ext _
        rw [aeval_X]
        simp only [expLiftRing, show idx < n + 0 by omega, ↓reduceDIte]
        change c_ext ⟨idx, _⟩ = (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)).getD idx _
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlc]; rfl
  | zero =>
      intro _ n _ b
      refine ⟨0, b, [], 0, fun _ => rfl, by simp, ?_, ?_⟩
      · rw [map_zero, map_zero]; rfl
      · intro _ _; rw [map_zero]; rfl
  | one =>
      intro _ n _ b
      refine ⟨0, b, [], 1, fun _ => rfl, by simp, ?_, ?_⟩
      · rw [map_one, map_one]; rfl
      · intro _ _; rw [map_one]; rfl
  | neg s ih =>
      intro hlc n hkn b
      obtain ⟨extra, b_ext, eqs, P, hbe, heqs, hN_ev, hM_ev⟩ := ih hlc n hkn b
      refine ⟨extra, b_ext, eqs, -P, hbe, heqs, ?_, ?_⟩
      · rw [map_neg, map_neg, hN_ev]; rfl
      · intro c_ext hc; rw [map_neg, hM_ev c_ext hc]; rfl
  | add s₁ s₂ ih₁ ih₂ =>
      intro hlc n hkn b
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      obtain ⟨e1, b1, eqs1, P1, hb1, heqs1, hN1, hM1⟩ := ih₁ hlc.1 n hkn b
      obtain ⟨e2, b2, eqs2, P2, hb2, heqs2, hN2, hM2⟩ := ih₂ hlc.2 (n + e1) (by omega) b1
      let eqs1' := eqs1.map (MvPolynomial.rename (embedVarIdx (n + e1) e2))
      let P1' := MvPolynomial.rename (embedVarIdx (n + e1) e2) P1
      have hcast_eq : n + (e1 + e2) = (n + e1) + e2 := (Nat.add_assoc n e1 e2).symm
      have hcast : ∀ i : Fin n, b2 (finCongr hcast_eq (Fin.castAdd (e1 + e2) i)) = b i := fun i => by
        have : finCongr hcast_eq (Fin.castAdd (e1 + e2) i) = Fin.castAdd e2 (Fin.castAdd e1 i) := by
          ext; simp
        rw [this, hb2, hb1]
      have hcast_k : (fun i : Fin k => b1 ⟨i.1, by omega⟩) = (fun i : Fin k => b ⟨i.1, by omega⟩) := by
        funext i; exact hb1 ⟨i.1, by omega⟩
      let eqv := finCongr (congr_arg (fun x => x + x) hcast_eq.symm)
      let b2' : Fin (n + (e1 + e2)) → N := fun i => b2 (finCongr hcast_eq i)
      refine ⟨e1 + e2, b2',
        (eqs1' ++ eqs2).map (MvPolynomial.rename eqv),
        MvPolynomial.rename eqv (P1' + P2), ?_, ?_, ?_, ?_⟩
      · intro i; exact hcast i
      · intro E hE
        rw [List.mem_map] at hE
        obtain ⟨E0, hE0, rfl⟩ := hE
        rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b2]
        rcases List.mem_append.mp hE0 with h1 | h2
        · rw [List.mem_map] at h1
          obtain ⟨E1, hE1, rfl⟩ := h1
          rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx]
          have hb2_eq : (fun i : Fin (n + e1) => b2 (Fin.castAdd e2 i)) = b1 := funext hb2
          rw [hb2_eq]; exact heqs1 E1 hE1
        · exact heqs2 E0 h2
      · rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b2, map_add, map_add]
        have hP1' : aeval (expLiftRing (mExp (M := N)) ((n + e1) + e2) b2)
            (MvPolynomial.map emb P1') =
            s₁.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) := by
          dsimp only [P1']
          rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx]
          have hb2_eq : (fun i : Fin (n + e1) => b2 (Fin.castAdd e2 i)) = b1 := funext hb2
          rw [hb2_eq]; exact hN1
        rw [hP1', hN2, hcast_k]; rfl
      · intro c_ext hc
        let c2 : Fin ((n + e1) + e2) → M := fun i => c_ext (finCongr hcast_eq.symm i)
        let c1 : Fin (n + e1) → M := fun i => c2 (Fin.castAdd e2 i)
        have hlift_eq : expLiftRing (mExp (M := M)) (n + (e1 + e2)) c_ext ∘ eqv =
            expLiftRing (mExp (M := M)) ((n + e1) + e2) c2 := by
          have hc_eq : c_ext = fun i => c2 (finCongr hcast_eq i) := by
            funext i; simp [c2]
          conv_lhs => rw [hc_eq]
          exact expLiftRing_finCongr (mExp (M := M)) hcast_eq c2
        rw [MvPolynomial.aeval_rename, hlift_eq, map_add]
        have hc1 : ∀ E ∈ eqs1, aeval (expLiftRing (mExp (M := M)) (n + e1) c1) E = 0 := by
          intro E hE
          have hmem : MvPolynomial.rename eqv (MvPolynomial.rename (embedVarIdx (n + e1) e2) E) ∈
              (eqs1' ++ eqs2).map (MvPolynomial.rename eqv) :=
            List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨E, hE, rfl⟩), rfl⟩
          have h0 := hc _ hmem
          rw [MvPolynomial.aeval_rename, hlift_eq, aeval_rename_embedVarIdx] at h0
          exact h0
        have hc2 : ∀ E ∈ eqs2, aeval (expLiftRing (mExp (M := M)) ((n + e1) + e2) c2) E = 0 := by
          intro E hE
          have hmem : MvPolynomial.rename eqv E ∈ (eqs1' ++ eqs2).map (MvPolynomial.rename eqv) :=
            List.mem_map.mpr ⟨E, List.mem_append_right _ hE, rfl⟩
          have h0 := hc _ hmem
          rw [MvPolynomial.aeval_rename, hlift_eq] at h0
          exact h0
        have hP1' : aeval (expLiftRing (mExp (M := M)) ((n + e1) + e2) c2) P1' =
            s₁.eval fenv (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)) := by
          dsimp only [P1']
          rw [aeval_rename_embedVarIdx]
          exact hM1 c1 hc1
        have hP2' : aeval (expLiftRing (mExp (M := M)) ((n + e1) + e2) c2) P2 =
            s₂.eval fenv (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)) :=
          hM2 c2 hc2
        rw [hP1', hP2']; rfl
  | mul s₁ s₂ ih₁ ih₂ =>
      intro hlc n hkn b
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      obtain ⟨e1, b1, eqs1, P1, hb1, heqs1, hN1, hM1⟩ := ih₁ hlc.1 n hkn b
      obtain ⟨e2, b2, eqs2, P2, hb2, heqs2, hN2, hM2⟩ := ih₂ hlc.2 (n + e1) (by omega) b1
      let eqs1' := eqs1.map (MvPolynomial.rename (embedVarIdx (n + e1) e2))
      let P1' := MvPolynomial.rename (embedVarIdx (n + e1) e2) P1
      have hcast_eq : n + (e1 + e2) = (n + e1) + e2 := (Nat.add_assoc n e1 e2).symm
      have hcast : ∀ i : Fin n, b2 (finCongr hcast_eq (Fin.castAdd (e1 + e2) i)) = b i := fun i => by
        have : finCongr hcast_eq (Fin.castAdd (e1 + e2) i) = Fin.castAdd e2 (Fin.castAdd e1 i) := by
          ext; simp
        rw [this, hb2, hb1]
      have hcast_k : (fun i : Fin k => b1 ⟨i.1, by omega⟩) = (fun i : Fin k => b ⟨i.1, by omega⟩) := by
        funext i; exact hb1 ⟨i.1, by omega⟩
      let eqv := finCongr (congr_arg (fun x => x + x) hcast_eq.symm)
      let b2' : Fin (n + (e1 + e2)) → N := fun i => b2 (finCongr hcast_eq i)
      refine ⟨e1 + e2, b2',
        (eqs1' ++ eqs2).map (MvPolynomial.rename eqv),
        MvPolynomial.rename eqv (P1' * P2), ?_, ?_, ?_, ?_⟩
      · intro i; exact hcast i
      · intro E hE
        rw [List.mem_map] at hE
        obtain ⟨E0, hE0, rfl⟩ := hE
        rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b2]
        rcases List.mem_append.mp hE0 with h1 | h2
        · rw [List.mem_map] at h1
          obtain ⟨E1, hE1, rfl⟩ := h1
          rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx]
          have hb2_eq : (fun i : Fin (n + e1) => b2 (Fin.castAdd e2 i)) = b1 := funext hb2
          rw [hb2_eq]; exact heqs1 E1 hE1
        · exact heqs2 E0 h2
      · rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b2, map_mul, map_mul]
        have hP1' : aeval (expLiftRing (mExp (M := N)) ((n + e1) + e2) b2)
            (MvPolynomial.map emb P1') =
            s₁.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) := by
          dsimp only [P1']
          rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx]
          have hb2_eq : (fun i : Fin (n + e1) => b2 (Fin.castAdd e2 i)) = b1 := funext hb2
          rw [hb2_eq]; exact hN1
        rw [hP1', hN2, hcast_k]; rfl
      · intro c_ext hc
        let c2 : Fin ((n + e1) + e2) → M := fun i => c_ext (finCongr hcast_eq.symm i)
        let c1 : Fin (n + e1) → M := fun i => c2 (Fin.castAdd e2 i)
        have hlift_eq : expLiftRing (mExp (M := M)) (n + (e1 + e2)) c_ext ∘ eqv =
            expLiftRing (mExp (M := M)) ((n + e1) + e2) c2 := by
          have hc_eq : c_ext = fun i => c2 (finCongr hcast_eq i) := by
            funext i; simp [c2]
          conv_lhs => rw [hc_eq]
          exact expLiftRing_finCongr (mExp (M := M)) hcast_eq c2
        rw [MvPolynomial.aeval_rename, hlift_eq, map_mul]
        have hc1 : ∀ E ∈ eqs1, aeval (expLiftRing (mExp (M := M)) (n + e1) c1) E = 0 := by
          intro E hE
          have hmem : MvPolynomial.rename eqv (MvPolynomial.rename (embedVarIdx (n + e1) e2) E) ∈
              (eqs1' ++ eqs2).map (MvPolynomial.rename eqv) :=
            List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨E, hE, rfl⟩), rfl⟩
          have h0 := hc _ hmem
          rw [MvPolynomial.aeval_rename, hlift_eq, aeval_rename_embedVarIdx] at h0
          exact h0
        have hc2 : ∀ E ∈ eqs2, aeval (expLiftRing (mExp (M := M)) ((n + e1) + e2) c2) E = 0 := by
          intro E hE
          have hmem : MvPolynomial.rename eqv E ∈ (eqs1' ++ eqs2).map (MvPolynomial.rename eqv) :=
            List.mem_map.mpr ⟨E, List.mem_append_right _ hE, rfl⟩
          have h0 := hc _ hmem
          rw [MvPolynomial.aeval_rename, hlift_eq] at h0
          exact h0
        have hP1' : aeval (expLiftRing (mExp (M := M)) ((n + e1) + e2) c2) P1' =
            s₁.eval fenv (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)) := by
          dsimp only [P1']
          rw [aeval_rename_embedVarIdx]
          exact hM1 c1 hc1
        have hP2' : aeval (expLiftRing (mExp (M := M)) ((n + e1) + e2) c2) P2 =
            s₂.eval fenv (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)) :=
          hM2 c2 hc2
        rw [hP1', hP2']; rfl
  | exp s ih =>
      intro hlc n hkn b
      obtain ⟨e1, b1, eqs1, P1, hb1, heqs1, hN1, hM1⟩ := ih hlc n hkn b
      let s_val : N := s.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩))
      let b2 : Fin ((n + e1) + 1) → N := Fin.snoc b1 s_val
      have hcast_eq : n + (e1 + 1) = (n + e1) + 1 := (Nat.add_assoc n e1 1).symm
      let eqv := finCongr (congr_arg (fun x => x + x) hcast_eq.symm)
      let b2' : Fin (n + (e1 + 1)) → N := fun i => b2 (finCongr hcast_eq i)
      let newEq : MvPolynomial (Fin (((n + e1) + 1) + ((n + e1) + 1))) M :=
        MvPolynomial.X ⟨n + e1, by omega⟩ - MvPolynomial.rename (embedVarIdx (n + e1) 1) P1
      let eqs2 := (eqs1.map (MvPolynomial.rename (embedVarIdx (n + e1) 1))) ++ [newEq]
      let P2 : MvPolynomial (Fin (((n + e1) + 1) + ((n + e1) + 1))) M :=
        MvPolynomial.X ⟨((n + e1) + 1) + (n + e1), by omega⟩
      have hb2_cast : (fun i : Fin (n + e1) => b2 (Fin.castAdd 1 i)) = b1 := by
        funext i; simp [b2, Fin.snoc]
      refine ⟨e1 + 1, b2', eqs2.map (MvPolynomial.rename eqv), MvPolynomial.rename eqv P2, ?_, ?_, ?_, ?_⟩
      · intro i
        have : finCongr hcast_eq (Fin.castAdd (e1 + 1) i) = Fin.castSucc (Fin.castAdd e1 i) := by
          ext; simp
        dsimp only [b2', b2]
        rw [this, Fin.snoc_castSucc, hb1]
      · intro E hE
        rw [List.mem_map] at hE
        obtain ⟨E0, hE0, rfl⟩ := hE
        rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b2]
        rcases List.mem_append.mp hE0 with h1 | h2
        · rw [List.mem_map] at h1
          obtain ⟨E1, hE1, rfl⟩ := h1
          rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb2_cast]
          exact heqs1 E1 hE1
        · rw [List.mem_singleton] at h2; subst h2
          dsimp only [newEq]
          rw [map_sub, map_sub, MvPolynomial.map_X, aeval_X, MvPolynomial.map_rename,
            aeval_rename_embedVarIdx, hb2_cast, hN1]
          simp only [expLiftRing, show n + e1 < (n + e1) + 1 by omega, ↓reduceDIte]
          have hlast : b2 ⟨n + e1, by omega⟩ = s_val := by
            simp [b2, Fin.snoc]
          rw [hlast, sub_self]
      · rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b2]
        dsimp only [P2]
        rw [MvPolynomial.map_X, aeval_X]
        have hnot : ¬ (((n + e1) + 1) + (n + e1) < (n + e1) + 1) := by omega
        simp only [expLiftRing, dif_neg hnot]
        have hlast : b2 ⟨((n + e1) + 1) + (n + e1) - ((n + e1) + 1), by omega⟩ = s_val := by
          simp [b2, Fin.snoc]
        rw [hlast]; rfl
      · intro c_ext hc
        let c2 : Fin ((n + e1) + 1) → M := fun i => c_ext (finCongr hcast_eq.symm i)
        let c1 : Fin (n + e1) → M := fun i => c2 (Fin.castAdd 1 i)
        have hlift_eq : expLiftRing (mExp (M := M)) (n + (e1 + 1)) c_ext ∘ eqv =
            expLiftRing (mExp (M := M)) ((n + e1) + 1) c2 := by
          have hc_eq : c_ext = fun i => c2 (finCongr hcast_eq i) := by
            funext i; simp [c2]
          conv_lhs => rw [hc_eq]
          exact expLiftRing_finCongr (mExp (M := M)) hcast_eq c2
        have hc1 : ∀ E ∈ eqs1, aeval (expLiftRing (mExp (M := M)) (n + e1) c1) E = 0 := by
          intro E hE
          have hmem : MvPolynomial.rename eqv (MvPolynomial.rename (embedVarIdx (n + e1) 1) E) ∈
              eqs2.map (MvPolynomial.rename eqv) :=
            List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨E, hE, rfl⟩), rfl⟩
          have h0 := hc _ hmem
          rw [MvPolynomial.aeval_rename, hlift_eq, aeval_rename_embedVarIdx] at h0
          exact h0
        have hnew : c2 ⟨n + e1, by omega⟩ =
            s.eval fenv (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)) := by
          have hmem : MvPolynomial.rename eqv newEq ∈ eqs2.map (MvPolynomial.rename eqv) :=
            List.mem_map.mpr ⟨newEq, List.mem_append_right _ List.mem_cons_self, rfl⟩
          have h0 := hc _ hmem
          rw [MvPolynomial.aeval_rename, hlift_eq] at h0
          dsimp only [newEq] at h0
          rw [map_sub, aeval_X, aeval_rename_embedVarIdx] at h0
          simp only [expLiftRing, show n + e1 < (n + e1) + 1 by omega, ↓reduceDIte] at h0
          exact (sub_eq_zero.mp h0).trans (hM1 c1 hc1)
        rw [MvPolynomial.aeval_rename, hlift_eq]
        dsimp only [P2]
        rw [aeval_X]
        have hnot : ¬ (((n + e1) + 1) + (n + e1) < (n + e1) + 1) := by omega
        simp only [expLiftRing, dif_neg hnot]
        have hidx : (⟨((n + e1) + 1) + (n + e1) - ((n + e1) + 1), by omega⟩ : Fin ((n + e1) + 1)) =
            ⟨n + e1, by omega⟩ := by ext; simp
        rw [hidx, hnew]; rfl

/-- Flatten a list of `RELiteral`s into a single polynomial system over `M`. -/
lemma flatten_literals {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)
    {k : ℕ} (fenv : ℕ → M) :
    letI : Field M := mwField hM
    letI : Field N := mwField hN
    ∀ (lits : List RELiteral) (n : ℕ) (_hkn : k ≤ n) (b : Fin n → N),
      (∀ lit ∈ lits, lit.1.lcAt k = true ∧ lit.2.1.lcAt k = true ∧
        evalLiteral (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) lit) →
      ∃ (extra : ℕ) (b_ext : Fin (n + extra) → N)
        (eqs : List (MvPolynomial (Fin ((n + extra) + (n + extra))) M)),
        (∀ i : Fin n, b_ext (Fin.castAdd extra i) = b i) ∧
        (∀ E ∈ eqs, aeval (expLiftRing (mExp (M := N)) (n + extra) b_ext)
          (MvPolynomial.map (embRingHom hM hN ι) E) = 0) ∧
        (∀ c_ext : Fin (n + extra) → M,
          (∀ E ∈ eqs, aeval (expLiftRing (mExp (M := M)) (n + extra) c_ext) E = 0) →
          ∀ lit ∈ lits, evalLiteral fenv
            (List.ofFn (fun i : Fin k => c_ext ⟨i.1, by omega⟩)) lit) := by
  letI : Field M := mwField hM
  letI : Field N := mwField hN
  let emb : M →+* N := embRingHom hM hN ι
  intro lits
  induction lits with
  | nil =>
      intro n _ b _
      exact ⟨0, b, [], fun _ => rfl, by simp, fun _ _ _ h => absurd h (List.not_mem_nil)⟩
  | cons lit rest ih =>
      intro n hkn b hlits
      have hlit := hlits lit List.mem_cons_self
      obtain ⟨e1, b1, eqs1, P1, hb1, heqs1, hN1, hM1⟩ :=
        flatten_reTerm hM hN ι fenv lit.1 hlit.1 n hkn b
      obtain ⟨e2, b2, eqs2, P2, hb2, heqs2, hN2, hM2⟩ :=
        flatten_reTerm hM hN ι fenv lit.2.1 hlit.2.1 (n + e1) (by omega) b1
      have hcast_k1 : (fun i : Fin k => b1 ⟨i.1, by omega⟩) = (fun i : Fin k => b ⟨i.1, by omega⟩) := by
        funext i; exact hb1 ⟨i.1, by omega⟩
      have hcast_k2 : (fun i : Fin k => b2 ⟨i.1, by omega⟩) = (fun i : Fin k => b ⟨i.1, by omega⟩) := by
        funext i; exact (hb2 ⟨i.1, by omega⟩).trans (hb1 ⟨i.1, by omega⟩)
      have hlit_step : ∃ (e3 : ℕ) (b3 : Fin ((n + e1 + e2) + e3) → N)
          (eqs3 : List (MvPolynomial (Fin (((n + e1 + e2) + e3) + ((n + e1 + e2) + e3))) M)),
          (∀ i : Fin (n + e1 + e2), b3 (Fin.castAdd e3 i) = b2 i) ∧
          (∀ E ∈ eqs3, aeval (expLiftRing (mExp (M := N)) ((n + e1 + e2) + e3) b3)
            (MvPolynomial.map emb E) = 0) ∧
          (∀ c3 : Fin ((n + e1 + e2) + e3) → M,
            (∀ E ∈ eqs3, aeval (expLiftRing (mExp (M := M)) ((n + e1 + e2) + e3) c3) E = 0) →
            evalLiteral fenv (List.ofFn (fun i : Fin k => c3 ⟨i.1, by omega⟩)) lit) := by
        let P1' := MvPolynomial.rename (embedVarIdx (n + e1) e2) P1
        let eqs1' := eqs1.map (MvPolynomial.rename (embedVarIdx (n + e1) e2))
        have hb2_cast : (fun i : Fin (n + e1) => b2 (Fin.castAdd e2 i)) = b1 := funext hb2
        cases hpol : lit.2.2
        · have hne : lit.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) ≠
              lit.2.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) := by
            simpa [evalLiteral, hpol] using hlit.2.2
          let diff : N := lit.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) -
              lit.2.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩))
          have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hne
          let b3 : Fin ((n + e1 + e2) + 1) → N := Fin.snoc b2 diff⁻¹
          let rab : MvPolynomial (Fin (((n + e1 + e2) + 1) + ((n + e1 + e2) + 1))) M :=
            (MvPolynomial.rename (embedVarIdx (n + e1 + e2) 1) (P1' - P2)) *
              MvPolynomial.X ⟨n + e1 + e2, by omega⟩ - 1
          let eqs3 := ((eqs1' ++ eqs2).map (MvPolynomial.rename (embedVarIdx (n + e1 + e2) 1))) ++ [rab]
          have hb3_cast : (fun i : Fin (n + e1 + e2) => b3 (Fin.castAdd 1 i)) = b2 := by
            funext i; simp [b3, Fin.snoc]
          refine ⟨1, b3, eqs3, fun i => by simp [b3, Fin.snoc], ?_, ?_⟩
          · intro E hE
            rcases List.mem_append.mp hE with h1 | h2
            · rw [List.mem_map] at h1
              obtain ⟨E0, hE0, rfl⟩ := h1
              rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb3_cast]
              rcases List.mem_append.mp hE0 with ha' | hb'
              · rw [List.mem_map] at ha'
                obtain ⟨E1, hE1, rfl⟩ := ha'
                rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb2_cast]
                exact heqs1 E1 hE1
              · exact heqs2 E0 hb'
            · rw [List.mem_singleton] at h2; subst h2
              dsimp only [rab]
              rw [map_sub, map_mul, map_one, MvPolynomial.map_rename, MvPolynomial.map_X,
                map_sub, map_mul, map_one, aeval_rename_embedVarIdx, hb3_cast, aeval_X,
                map_sub, map_sub]
              have hP1' : aeval (expLiftRing (mExp (M := N)) (n + e1 + e2) b2)
                  (MvPolynomial.map emb P1') =
                  lit.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) := by
                dsimp only [P1']
                rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb2_cast]; exact hN1
              rw [hP1', hN2, hcast_k1]
              simp only [expLiftRing, show n + e1 + e2 < (n + e1 + e2) + 1 by omega, ↓reduceDIte]
              have hlast : b3 ⟨n + e1 + e2, by omega⟩ = diff⁻¹ := by simp [b3, Fin.snoc]
              rw [hlast]
              change diff * diff⁻¹ - 1 = 0
              rw [mul_inv_cancel₀ hdiff_ne, sub_self]
          · intro c3 hc3
            let c2 : Fin (n + e1 + e2) → M := fun i => c3 (Fin.castAdd 1 i)
            let c1 : Fin (n + e1) → M := fun i => c2 (Fin.castAdd e2 i)
            have hc1 : ∀ E ∈ eqs1, aeval (expLiftRing (mExp (M := M)) (n + e1) c1) E = 0 := by
              intro E hE
              have h0 := hc3 _ (List.mem_append_left _ (List.mem_map.mpr
                ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨E, hE, rfl⟩), rfl⟩))
              rw [aeval_rename_embedVarIdx, aeval_rename_embedVarIdx] at h0
              exact h0
            have hc2 : ∀ E ∈ eqs2, aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) E = 0 := by
              intro E hE
              have h0 := hc3 _ (List.mem_append_left _ (List.mem_map.mpr
                ⟨E, List.mem_append_right _ hE, rfl⟩))
              rw [aeval_rename_embedVarIdx] at h0
              exact h0
            have hrab := hc3 rab (List.mem_append_right _ List.mem_cons_self)
            dsimp only [rab] at hrab
            rw [map_sub, map_mul, map_one, aeval_rename_embedVarIdx, map_sub, aeval_X] at hrab
            have hP1' : aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) P1' =
                lit.1.eval fenv (List.ofFn (fun i : Fin k => c3 ⟨i.1, by omega⟩)) := by
              dsimp only [P1']; rw [aeval_rename_embedVarIdx]; exact hM1 c1 hc1
            have hP2' : aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) P2 =
                lit.2.1.eval fenv (List.ofFn (fun i : Fin k => c3 ⟨i.1, by omega⟩)) :=
              hM2 c2 hc2
            rw [hP1', hP2'] at hrab
            simp only [evalLiteral, hpol, Bool.false_eq_true, ↓reduceIte]
            intro heq
            rw [heq, sub_self, zero_mul, zero_sub] at hrab
            have h10 : (1 : M) = 0 := neg_eq_zero.mp hrab
            exact one_ne_zero h10
        · have heq : lit.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) =
              lit.2.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) := by
            simpa [evalLiteral, hpol] using hlit.2.2
          refine ⟨0, b2, eqs1' ++ eqs2 ++ [P1' - P2], fun _ => rfl, ?_, ?_⟩
          · intro E hE
            change aeval (expLiftRing (mExp (M := N)) (n + e1 + e2) b2) (MvPolynomial.map emb E) = 0
            rcases List.mem_append.mp hE with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · rw [List.mem_map] at h1
                obtain ⟨E1, hE1, rfl⟩ := h1
                rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb2_cast]
                exact heqs1 E1 hE1
              · exact heqs2 E h2
            · rw [List.mem_singleton] at h3; subst h3
              rw [map_sub, map_sub]
              have hP1' : aeval (expLiftRing (mExp (M := N)) (n + e1 + e2) b2)
                  (MvPolynomial.map emb P1') =
                  lit.1.eval (ι ∘ fenv) (List.ofFn (fun i : Fin k => b ⟨i.1, by omega⟩)) := by
                dsimp only [P1']
                rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb2_cast]; exact hN1
              rw [hP1', hN2, hcast_k1, heq, sub_self]
          · intro c2 hc2
            have hc2_clean : ∀ E ∈ eqs1' ++ eqs2 ++ [P1' - P2],
                aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) E = 0 := hc2
            let c1 : Fin (n + e1) → M := fun i => c2 (Fin.castAdd e2 i)
            have hc1 : ∀ E ∈ eqs1, aeval (expLiftRing (mExp (M := M)) (n + e1) c1) E = 0 := by
              intro E hE
              have h0 := hc2_clean _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.mpr ⟨E, hE, rfl⟩)))
              rw [aeval_rename_embedVarIdx] at h0; exact h0
            have hc2' : ∀ E ∈ eqs2, aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) E = 0 :=
              fun E hE => hc2_clean E (List.mem_append_left _ (List.mem_append_right _ hE))
            have hdiff := hc2_clean (P1' - P2) (List.mem_append_right _ List.mem_cons_self)
            rw [map_sub] at hdiff
            have hP1' : aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) P1' =
                lit.1.eval fenv (List.ofFn (fun i : Fin k => c2 ⟨i.1, by omega⟩)) := by
              dsimp only [P1']; rw [aeval_rename_embedVarIdx]; exact hM1 c1 hc1
            have hP2' : aeval (expLiftRing (mExp (M := M)) (n + e1 + e2) c2) P2 =
                lit.2.1.eval fenv (List.ofFn (fun i : Fin k => c2 ⟨i.1, by omega⟩)) :=
              hM2 c2 hc2'
            rw [hP1', hP2'] at hdiff
            simp only [evalLiteral, hpol, ↓reduceIte]
            exact sub_eq_zero.mp hdiff
      obtain ⟨e3, b3, eqs3, hb3, heqs3, hM3⟩ := hlit_step
      have hcast_k3 : (fun i : Fin k => b3 ⟨i.1, by omega⟩) = (fun i : Fin k => b ⟨i.1, by omega⟩) := by
        funext i; exact (hb3 ⟨i.1, by omega⟩).trans ((hb2 ⟨i.1, by omega⟩).trans (hb1 ⟨i.1, by omega⟩))
      have hrest_ok : ∀ lit' ∈ rest, lit'.1.lcAt k = true ∧ lit'.2.1.lcAt k = true ∧
          evalLiteral (ι ∘ fenv) (List.ofFn (fun i : Fin k => b3 ⟨i.1, by omega⟩)) lit' := by
        intro lit' hlit'
        rw [hcast_k3]
        exact hlits lit' (List.mem_cons_of_mem lit hlit')
      obtain ⟨e4, b4, eqs4, hb4, heqs4, hM4⟩ :=
        ih ((n + e1 + e2) + e3) (by omega) b3 hrest_ok
      have hcast_eq : n + (e1 + e2 + e3 + e4) = ((n + e1 + e2) + e3) + e4 := by omega
      let eqv := finCongr (congr_arg (fun x => x + x) hcast_eq.symm)
      let b4' : Fin (n + (e1 + e2 + e3 + e4)) → N := fun i => b4 (finCongr hcast_eq i)
      let eqs3' := eqs3.map (MvPolynomial.rename (embedVarIdx ((n + e1 + e2) + e3) e4))
      have hb4_cast : (fun i : Fin ((n + e1 + e2) + e3) => b4 (Fin.castAdd e4 i)) = b3 := funext hb4
      refine ⟨e1 + e2 + e3 + e4, b4', (eqs3' ++ eqs4).map (MvPolynomial.rename eqv), ?_, ?_, ?_⟩
      · intro i
        have hidx : finCongr hcast_eq (Fin.castAdd (e1 + e2 + e3 + e4) i) =
            Fin.castAdd e4 (Fin.castAdd e3 (Fin.castAdd e2 (Fin.castAdd e1 i))) := by
          ext; simp
        dsimp only [b4']
        rw [hidx, hb4, hb3, hb2, hb1]
      · intro E hE
        rw [List.mem_map] at hE
        obtain ⟨E0, hE0, rfl⟩ := hE
        rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename,
          expLiftRing_finCongr (mExp (M := N)) hcast_eq b4]
        rcases List.mem_append.mp hE0 with h1 | h2
        · rw [List.mem_map] at h1
          obtain ⟨E3, hE3, rfl⟩ := h1
          rw [MvPolynomial.map_rename, aeval_rename_embedVarIdx, hb4_cast]
          exact heqs3 E3 hE3
        · exact heqs4 E0 h2
      · intro c_ext hc lit' hlit'
        let c4 : Fin (((n + e1 + e2) + e3) + e4) → M := fun i => c_ext (finCongr hcast_eq.symm i)
        let c3 : Fin ((n + e1 + e2) + e3) → M := fun i => c4 (Fin.castAdd e4 i)
        have hlift_eq : expLiftRing (mExp (M := M)) (n + (e1 + e2 + e3 + e4)) c_ext ∘ eqv =
            expLiftRing (mExp (M := M)) (((n + e1 + e2) + e3) + e4) c4 := by
          have hc_eq : c_ext = fun i => c4 (finCongr hcast_eq i) := by
            funext i; simp [c4]
          conv_lhs => rw [hc_eq]
          exact expLiftRing_finCongr (mExp (M := M)) hcast_eq c4
        rcases List.mem_cons.mp hlit' with rfl | hmem_rest
        · have hc3 : ∀ E ∈ eqs3, aeval (expLiftRing (mExp (M := M)) ((n + e1 + e2) + e3) c3) E = 0 := by
            intro E hE
            have h0 := hc _ (List.mem_map.mpr
              ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨E, hE, rfl⟩), rfl⟩)
            rw [MvPolynomial.aeval_rename, hlift_eq, aeval_rename_embedVarIdx] at h0
            exact h0
          exact hM3 c3 hc3
        · have hc4 : ∀ E ∈ eqs4, aeval (expLiftRing (mExp (M := M)) (((n + e1 + e2) + e3) + e4) c4) E = 0 := by
            intro E hE
            have h0 := hc _ (List.mem_map.mpr ⟨E, List.mem_append_right _ hE, rfl⟩)
            rw [MvPolynomial.aeval_rename, hlift_eq] at h0
            exact h0
          exact hM4 c4 hc4 lit' hmem_rest

/-! ## Step 3: Main Reduction Theorem -/

/-- `IsPolySysEC ax hExt` implies `IsExistentiallyClosed ax`. -/
theorem isExistentiallyClosed_of_isPolySysEC {ax : ℕ → Option REForm}
    (hExt : ∀ idx φ, mwAxioms idx = some φ → ∃ idx', ax idx' = some φ)
    (hPoly : IsPolySysEC ax hExt) :
    IsExistentiallyClosed ax := by
  intro M N _ _ _ _ hM hN ι k φ hqf hlc fenv hexN
  have hM_mw : ModelsMW M := fun idx ψ h => by
    obtain ⟨idx', h'⟩ := hExt idx ψ h; exact hM idx' ψ h'
  have hN_mw : ModelsMW N := fun idx ψ h => by
    obtain ⟨idx', h'⟩ := hExt idx ψ h; exact hN idx' ψ h'
  letI : Field M := mwField hM_mw
  letI : Field N := mwField hN_mw
  rw [REForm.eval_exN] at hexN ⊢
  obtain ⟨b, hb⟩ := hexN
  rw [List.append_nil] at hb
  obtain ⟨lits, hlits_ok, hlits_imp⟩ :=
    extract_literals fenv (ι ∘ fenv) (List.ofFn b) k φ hqf hlc true hb
  obtain ⟨extra, b_ext, eqs, _, heqsN, heqsM⟩ :=
    flatten_literals hM_mw hN_mw ι fenv lits k (le_refl k) b (by
      intro lit hlit
      have h := hlits_ok lit hlit
      exact ⟨h.1, h.2.1, h.2.2⟩)
  let P : Fin eqs.length → MvPolynomial (Fin ((k + extra) + (k + extra))) M := fun i => eqs.get i
  have hsolN : ∃ b' : Fin (k + extra) → N, ∀ i : Fin eqs.length,
      aeval (expLiftRing (mExp (M := N)) (k + extra) b')
        (MvPolynomial.map (embRingHom hM_mw hN_mw ι) (P i)) = 0 :=
    ⟨b_ext, fun i => heqsN (eqs.get i) (List.get_mem eqs i)⟩
  obtain ⟨c_ext, hc_ext⟩ := hPoly M N hM hN ι (k + extra) eqs.length P hsolN
  refine ⟨fun i : Fin k => c_ext ⟨i.1, by omega⟩, ?_⟩
  rw [List.append_nil]
  apply hlits_imp
  exact heqsM c_ext fun E hE => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hE
    exact hc_ext i

end FODecide.RealExp
