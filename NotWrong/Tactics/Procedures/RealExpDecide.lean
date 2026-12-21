module

public import EvenWrong.Tactics.DecisionProcedure
public import NotWrong.Tactics.Procedures.RealExpRobinson
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiAxiom

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Computable Decision Procedure for `(ℝ, 0, 1, +, ×, -, exp)` (Macintyre–Wilkie)

This module defines the computable, structurally recursive decision procedure `dp (fuel : ℕ)`
for `ringUnaryLang` over `(ℝ, Real.exp)`:
- First translates `ringUnaryLang.Sentence` into our concrete locally-nameless `REForm`.
- Runs a fast computable ground evaluator for ground quantifier-free sentences (handling
  rational arithmetic and `exp(0) = 1` instantaneously in `decide +kernel`).
- Otherwise searches `k < fuel` via `decodeSeqProof k` for a `SeqProof` from `mwFullAxioms`
  of either `ψ` or `ψ.not`.
- Proves **unconditional soundness** for every `fuel` from `SeqProof.sound` and
  `mwFullAxioms_sound`.
- Proves **conditional completeness** (`dp_isComplete_of_EC`) given `RealSchanuelProp` and
  `IsExistentiallyClosed mwFullAxioms`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ## Section 1: Translating `ringUnaryLang.Sentence` to `REForm` -/

/-- Translate a `ringUnaryLang` term with `n` bound variables (and no free variables) into
an `RETerm` using de Bruijn indexing (`0` = innermost). -/
def RETerm.ofTerm {n : ℕ} : ringUnaryLang.Term (Empty ⊕ Fin n) → RETerm
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .bvar (n - 1 - i.1)
  | .func RingUnaryFunc.zero _ => .zero
  | .func RingUnaryFunc.one _ => .one
  | .func RingUnaryFunc.add ts => .add (ofTerm (ts 0)) (ofTerm (ts 1))
  | .func RingUnaryFunc.mul ts => .mul (ofTerm (ts 0)) (ofTerm (ts 1))
  | .func RingUnaryFunc.neg ts => .neg (ofTerm (ts 0))
  | .func RingUnaryFunc.f ts => .exp (ofTerm (ts 0))

/-- Translate a `ringUnaryLang.BoundedFormula Empty n` into an `REForm`. -/
def REForm.ofBoundedFormula {n : ℕ} : ringUnaryLang.BoundedFormula Empty n → REForm
  | .falsum => .bot
  | .equal s t => .eq (RETerm.ofTerm s) (RETerm.ofTerm t)
  | .rel r _ => Empty.elim r
  | .imp φ ψ => .imp (ofBoundedFormula φ) (ofBoundedFormula ψ)
  | .all φ => .all (ofBoundedFormula φ)

/-- Translate a `ringUnaryLang.Sentence` into a closed `REForm`. -/
def REForm.ofSentence (φ : ringUnaryLang.Sentence) : REForm :=
  REForm.ofBoundedFormula φ

lemma RETerm.lcAt_ofTerm {n : ℕ} :
    ∀ (t : ringUnaryLang.Term (Empty ⊕ Fin n)), (RETerm.ofTerm t).lcAt n = true
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => by simp only [ofTerm, lcAt, decide_eq_true_eq]; omega
  | .func RingUnaryFunc.zero _ => rfl
  | .func RingUnaryFunc.one _ => rfl
  | .func RingUnaryFunc.add ts => by
      simp only [ofTerm, lcAt, Bool.and_eq_true]
      exact ⟨lcAt_ofTerm (ts 0), lcAt_ofTerm (ts 1)⟩
  | .func RingUnaryFunc.mul ts => by
      simp only [ofTerm, lcAt, Bool.and_eq_true]
      exact ⟨lcAt_ofTerm (ts 0), lcAt_ofTerm (ts 1)⟩
  | .func RingUnaryFunc.neg ts => lcAt_ofTerm (ts 0)
  | .func RingUnaryFunc.f ts => lcAt_ofTerm (ts 0)

lemma RETerm.maxFVar_ofTerm {n : ℕ} :
    ∀ (t : ringUnaryLang.Term (Empty ⊕ Fin n)), (RETerm.ofTerm t).maxFVar = 0
  | .var (.inl e) => Empty.elim e
  | .var (.inr _) => rfl
  | .func RingUnaryFunc.zero _ => rfl
  | .func RingUnaryFunc.one _ => rfl
  | .func RingUnaryFunc.add ts => by
      simp only [ofTerm, maxFVar, maxFVar_ofTerm (ts 0), maxFVar_ofTerm (ts 1), max_self]
  | .func RingUnaryFunc.mul ts => by
      simp only [ofTerm, maxFVar, maxFVar_ofTerm (ts 0), maxFVar_ofTerm (ts 1), max_self]
  | .func RingUnaryFunc.neg ts => maxFVar_ofTerm (ts 0)
  | .func RingUnaryFunc.f ts => maxFVar_ofTerm (ts 0)

lemma REForm.lcAt_ofBoundedFormula {n : ℕ} :
    ∀ (φ : ringUnaryLang.BoundedFormula Empty n), (REForm.ofBoundedFormula φ).lcAt n = true
  | .falsum => rfl
  | .equal s t => by
      simp only [ofBoundedFormula, lcAt, Bool.and_eq_true]
      exact ⟨RETerm.lcAt_ofTerm s, RETerm.lcAt_ofTerm t⟩
  | .rel r _ => Empty.elim r
  | .imp φ ψ => by
      simp only [ofBoundedFormula, lcAt, Bool.and_eq_true]
      exact ⟨lcAt_ofBoundedFormula φ, lcAt_ofBoundedFormula ψ⟩
  | .all φ => lcAt_ofBoundedFormula φ

lemma REForm.maxFVar_ofBoundedFormula {n : ℕ} :
    ∀ (φ : ringUnaryLang.BoundedFormula Empty n), (REForm.ofBoundedFormula φ).maxFVar = 0
  | .falsum => rfl
  | .equal s t => by
      simp only [ofBoundedFormula, maxFVar, RETerm.maxFVar_ofTerm s, RETerm.maxFVar_ofTerm t,
        max_self]
  | .rel r _ => Empty.elim r
  | .imp φ ψ => by
      simp only [ofBoundedFormula, maxFVar, maxFVar_ofBoundedFormula φ,
        maxFVar_ofBoundedFormula ψ, max_self]
  | .all φ => maxFVar_ofBoundedFormula φ

/-- Reverse list of a `Fin n → M` vector so index `n - 1 - i` is at position `i` from the end
(i.e. `benv.getD (n - 1 - i.1) _ = xs i`). -/
def revVec {M : Type*} : ∀ {n : ℕ}, (Fin n → M) → List M
  | 0, _ => []
  | _ + 1, xs => xs (Fin.last _) :: revVec (Fin.init xs)

lemma revVec_snoc {M : Type*} {n : ℕ} (xs : Fin n → M) (a : M) :
    revVec (Fin.snoc xs a) = a :: revVec xs := by
  simp only [revVec, Fin.snoc_last, Fin.init_snoc]

lemma getD_revVec {M : Type*} (d : M) :
    ∀ {n : ℕ} (xs : Fin n → M) (i : Fin n), (revVec xs).getD (n - 1 - i.1) d = xs i
  | 0, _, i => Fin.elim0 i
  | n + 1, xs, i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [revVec]
      · have hsub : n + 1 - 1 - j.castSucc.1 = (n - 1 - j.1) + 1 := by
          simp only [Fin.val_castSucc]; omega
        rw [hsub]
        simp only [revVec, List.getD_cons_succ]
        exact getD_revVec d (Fin.init xs) j

lemma RETerm.eval_ofTerm {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M)
    {n : ℕ} (xs : Fin n → M) :
    ∀ (t : ringUnaryLang.Term (Empty ⊕ Fin n)),
      (RETerm.ofTerm t).eval fenv (revVec xs) = Term.realize (Sum.elim Empty.elim xs) t
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => by
      simp only [ofTerm, eval, Term.realize, Sum.elim_inr]
      exact getD_revVec _ xs i
  | .func RingUnaryFunc.zero ts => by
      simp only [ofTerm, eval, Term.realize]
      congr 1; exact Subsingleton.elim _ _
  | .func RingUnaryFunc.one ts => by
      simp only [ofTerm, eval, Term.realize]
      congr 1; exact Subsingleton.elim _ _
  | .func RingUnaryFunc.add ts => by
      simp only [ofTerm, eval, Term.realize, eval_ofTerm fenv xs (ts 0), eval_ofTerm fenv xs (ts 1)]
      congr 1; ext i; fin_cases i <;> rfl
  | .func RingUnaryFunc.mul ts => by
      simp only [ofTerm, eval, Term.realize, eval_ofTerm fenv xs (ts 0), eval_ofTerm fenv xs (ts 1)]
      congr 1; ext i; fin_cases i <;> rfl
  | .func RingUnaryFunc.neg ts => by
      simp only [ofTerm, eval, Term.realize, eval_ofTerm fenv xs (ts 0)]
      congr 1; ext i; fin_cases i; rfl
  | .func RingUnaryFunc.f ts => by
      simp only [ofTerm, eval, Term.realize, eval_ofTerm fenv xs (ts 0)]
      congr 1; ext i; fin_cases i; rfl

lemma REForm.eval_ofBoundedFormula {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) :
    ∀ {n : ℕ} (xs : Fin n → M) (φ : ringUnaryLang.BoundedFormula Empty n),
      (REForm.ofBoundedFormula φ).eval fenv (revVec xs) ↔
        BoundedFormula.Realize φ Empty.elim xs
  | _, _, .falsum => Iff.rfl
  | _, xs, .equal s t => by
      change (RETerm.ofTerm s).eval fenv (revVec xs) = (RETerm.ofTerm t).eval fenv (revVec xs) ↔
        Term.realize (Sum.elim Empty.elim xs) s = Term.realize (Sum.elim Empty.elim xs) t
      rw [RETerm.eval_ofTerm fenv xs s, RETerm.eval_ofTerm fenv xs t]
  | _, _, .rel r _ => Empty.elim r
  | _, xs, .imp φ ψ => by
      simp only [ofBoundedFormula, eval, BoundedFormula.realize_imp,
        eval_ofBoundedFormula fenv xs φ, eval_ofBoundedFormula fenv xs ψ]
  | _, xs, .all φ => by
      simp only [ofBoundedFormula, eval, BoundedFormula.realize_all]
      constructor
      · intro h a
        exact (eval_ofBoundedFormula fenv (Fin.snoc xs a) φ).mp (by rw [revVec_snoc]; exact h a)
      · intro h a
        rw [← revVec_snoc xs a]
        exact (eval_ofBoundedFormula fenv (Fin.snoc xs a) φ).mpr (h a)

lemma REForm.eval_ofSentence {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M)
    (φ : ringUnaryLang.Sentence) :
    (REForm.ofSentence φ).eval fenv [] ↔ M ⊨ φ := by
  have h := REForm.eval_ofBoundedFormula (M := M) fenv (default : Fin 0 → M) φ
  simpa [ofSentence, revVec, Sentence.Realize, Formula.Realize, Subsingleton.elim Empty.elim default] using h

/-! ## Section 2: Fast Computable Ground Evaluator -/

/-- Fast computable evaluator for ground terms involving rational arithmetic and `exp(0) = 1`. -/
def evalGroundTerm : RETerm → Option ℚ
  | .zero => some 0
  | .one => some 1
  | .add s t =>
      match evalGroundTerm s, evalGroundTerm t with
      | some a, some b => some (a + b)
      | _, _ => none
  | .mul s t =>
      match evalGroundTerm s, evalGroundTerm t with
      | some a, some b => some (a * b)
      | _, _ => none
  | .neg s => (evalGroundTerm s).map (-·)
  | .exp s =>
      match evalGroundTerm s with
      | some a => if a == 0 then some 1 else none
      | none => none
  | _ => none

/-- Fast computable evaluator for ground quantifier-free `REForm`s. -/
def evalGroundForm : REForm → Option Bool
  | .bot => some false
  | .eq s t =>
      match evalGroundTerm s, evalGroundTerm t with
      | some a, some b => some (a == b)
      | _, _ => none
  | .imp φ ψ =>
      match evalGroundForm φ, evalGroundForm ψ with
      | some false, _ => some true
      | _, some true => some true
      | some true, some false => some false
      | _, _ => none
  | .all _ => none

lemma evalGroundTerm_sound (fenv : ℕ → ℝ) (benv : List ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ (t : RETerm) (q : ℚ), evalGroundTerm t = some q → t.eval fenv benv = (q : ℝ) := by
  letI := ringUnaryStructure ℝ Real.exp
  intro t
  induction t with
  | bvar _ => intro q h; simp [evalGroundTerm] at h
  | fvar _ => intro q h; simp [evalGroundTerm] at h
  | zero =>
      intro q h; simp [evalGroundTerm] at h; subst h; change (0 : ℝ) = ((0 : ℚ) : ℝ); simp
  | one =>
      intro q h; simp [evalGroundTerm] at h; subst h; change (1 : ℝ) = ((1 : ℚ) : ℝ); simp
  | add s t ihs iht =>
      intro q h
      simp only [evalGroundTerm] at h
      cases hs : evalGroundTerm s with
      | none => simp [hs] at h
      | some a =>
          cases ht : evalGroundTerm t with
          | none => simp [hs, ht] at h
          | some b =>
              simp [hs, ht] at h; subst h
              change s.eval fenv benv + t.eval fenv benv = ((a + b : ℚ) : ℝ)
              rw [ihs a hs, iht b ht, Rat.cast_add]
  | mul s t ihs iht =>
      intro q h
      simp only [evalGroundTerm] at h
      cases hs : evalGroundTerm s with
      | none => simp [hs] at h
      | some a =>
          cases ht : evalGroundTerm t with
          | none => simp [hs, ht] at h
          | some b =>
              simp [hs, ht] at h; subst h
              change s.eval fenv benv * t.eval fenv benv = ((a * b : ℚ) : ℝ)
              rw [ihs a hs, iht b ht, Rat.cast_mul]
  | neg s ihs =>
      intro q h
      simp only [evalGroundTerm] at h
      cases hs : evalGroundTerm s with
      | none => simp [hs] at h
      | some a =>
          simp [hs] at h; subst h
          change -(s.eval fenv benv) = ((-a : ℚ) : ℝ)
          rw [ihs a hs, Rat.cast_neg]
  | exp s ihs =>
      intro q h
      simp only [evalGroundTerm] at h
      cases hs : evalGroundTerm s with
      | none => simp [hs] at h
      | some a =>
          simp only [hs] at h
          by_cases ha : (a == 0) = true
          · rw [if_pos ha] at h
            injection h with hq; subst hq
            have ha0 : a = 0 := beq_iff_eq.mp ha
            subst ha0
            change Real.exp (s.eval fenv benv) = ((1 : ℚ) : ℝ)
            rw [ihs 0 hs, Rat.cast_zero, Real.exp_zero, Rat.cast_one]
          · rw [if_neg ha] at h; cases h

lemma evalGroundForm_sound (fenv : ℕ → ℝ) (benv : List ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ (φ : REForm) (b : Bool), evalGroundForm φ = some b → (φ.eval fenv benv ↔ b = true) := by
  letI := ringUnaryStructure ℝ Real.exp
  intro φ
  induction φ with
  | bot =>
      intro b h; simp [evalGroundForm] at h; subst h; simp [REForm.eval]
  | eq s t =>
      intro b h
      simp only [evalGroundForm] at h
      cases hs : evalGroundTerm s with
      | none => simp [hs] at h
      | some p =>
          cases ht : evalGroundTerm t with
          | none => simp [hs, ht] at h
          | some q =>
              simp [hs, ht] at h; subst h
              simp only [REForm.eval, evalGroundTerm_sound fenv benv s p hs,
                evalGroundTerm_sound fenv benv t q ht, Rat.cast_inj, beq_iff_eq]
  | imp φ ψ ihφ ihψ =>
      intro b h
      simp only [evalGroundForm] at h
      cases hφ : evalGroundForm φ with
      | none =>
          cases hψ : evalGroundForm ψ with
          | none => simp [hφ, hψ] at h
          | some b₂ =>
              cases b₂
              · simp [hφ, hψ] at h
              · simp [hφ, hψ] at h; subst h
                have h2 := (ihψ true hψ).mpr rfl
                simp [REForm.eval, h2]
      | some b₁ =>
          cases b₁
          · simp [hφ] at h; subst h
            have h1 : ¬ φ.eval fenv benv := fun hc => Bool.false_ne_true ((ihφ false hφ).mp hc)
            simp [REForm.eval, h1]
          · cases hψ : evalGroundForm ψ with
            | none => simp [hφ, hψ] at h
            | some b₂ =>
                cases b₂
                · simp [hφ, hψ] at h; subst h
                  have h1 : φ.eval fenv benv := (ihφ true hφ).mpr rfl
                  have h2 : ¬ ψ.eval fenv benv := fun hc => Bool.false_ne_true ((ihψ false hψ).mp hc)
                  simp [REForm.eval, h1, h2]
                · simp [hφ, hψ] at h; subst h
                  have h2 : ψ.eval fenv benv := (ihψ true hψ).mpr rfl
                  simp [REForm.eval, h2]
  | all _ => intro b h; simp [evalGroundForm] at h

/-! ## Section 3: Computable Proof Search and `dp` -/

/-- Structurally recursive proof search over `mwFullAxioms` up to `fuel` proof codes. -/
def searchProofAux (ψ : REForm) : ℕ → Option Bool
  | 0 => none
  | k + 1 =>
      match decodeSeqProof k with
      | some p =>
          if p.check mwFullAxioms [] [ψ] then some true
          else if p.check mwFullAxioms [] [ψ.not] then some false
          else searchProofAux ψ k
      | none => searchProofAux ψ k

lemma searchProofAux_sound (ψ : REForm) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ (fuel : ℕ) (b : Bool), searchProofAux ψ fuel = some b →
      (ψ.eval (fun _ => (0 : ℝ)) [] ↔ b = true) := by
  letI := ringUnaryStructure ℝ Real.exp
  intro fuel
  induction fuel with
  | zero => intro b h; simp [searchProofAux] at h
  | succ k ih =>
      intro b h
      simp only [searchProofAux] at h
      cases hd : decodeSeqProof k with
      | none => rw [hd] at h; exact ih b h
      | some p =>
          rw [hd] at h
          dsimp only at h
          by_cases h1 : p.check mwFullAxioms [] [ψ] = true
          · rw [if_pos h1] at h
            injection h with hb; subst hb
            have hs := SeqProof.sound (M := ℝ) (ax := mwFullAxioms)
              (fun idx χ hχ fenv => mwFullAxioms_sound fenv idx χ hχ)
              p [] [ψ] h1 (fun _ => 0) (fun _ hm => by simp at hm)
            obtain ⟨χ, hχ, hχ_ev⟩ := hs
            simp only [List.mem_singleton] at hχ; subst hχ
            exact ⟨fun _ => rfl, fun _ => hχ_ev⟩
          · rw [if_neg h1] at h
            by_cases h2 : p.check mwFullAxioms [] [ψ.not] = true
            · rw [if_pos h2] at h
              injection h with hb; subst hb
              have hs := SeqProof.sound (M := ℝ) (ax := mwFullAxioms)
                (fun idx χ hχ fenv => mwFullAxioms_sound fenv idx χ hχ)
                p [] [ψ.not] h2 (fun _ => 0) (fun _ hm => by simp at hm)
              obtain ⟨χ, hχ, hχ_ev⟩ := hs
              simp only [List.mem_singleton] at hχ; subst hχ
              rw [REForm.eval_not] at hχ_ev
              exact ⟨fun hψ => absurd hψ hχ_ev, fun h => Bool.noConfusion h⟩
            · rw [if_neg h2] at h
              exact ih b h

lemma searchProofAux_isSome_of_le (ψ : REForm) {k fuel : ℕ} (hk : k < fuel)
    (p : SeqProof) (hd : decodeSeqProof k = some p)
    (hp : p.check mwFullAxioms [] [ψ] = true ∨ p.check mwFullAxioms [] [ψ.not] = true) :
    (searchProofAux ψ fuel).isSome = true := by
  induction fuel with
  | zero => omega
  | succ m ih =>
      simp only [searchProofAux]
      by_cases hkm : k = m
      · subst hkm
        rw [hd]
        dsimp only
        rcases hp with h1 | h2
        · simp [h1]
        · split_ifs <;> simp [h2]
      · have hlt : k < m := by omega
        cases decodeSeqProof m with
        | none => exact ih hlt
        | some q =>
            dsimp only
            split_ifs
            · rfl
            · rfl
            · exact ih hlt

/-- Computable, structurally recursive, unconditionally sound decision procedure for
`(ℝ, 0, 1, +, ×, -, exp)` parameterized by `fuel : ℕ`. -/
def dp (fuel : ℕ) :
    letI := ringUnaryStructure ℝ Real.exp
    DecisionProcedure ringUnaryLang ℝ :=
  letI := ringUnaryStructure ℝ Real.exp
  { run := fun φ =>
      let ψ := REForm.ofSentence φ
      match evalGroundForm ψ with
      | some b => some b
      | none => searchProofAux ψ fuel
    sound := fun φ b hb => by
      dsimp only at hb
      rw [← REForm.eval_ofSentence (fun _ => (0 : ℝ)) φ]
      cases hg : evalGroundForm (REForm.ofSentence φ) with
      | some b' =>
          rw [hg] at hb
          injection hb with hbb; subst hbb
          exact evalGroundForm_sound (fun _ => (0 : ℝ)) [] (REForm.ofSentence φ) b' hg
      | none =>
          rw [hg] at hb
          exact searchProofAux_sound (REForm.ofSentence φ) fuel b hb }

lemma maxFVar_toRETerm (n : ℕ) : ∀ p : ExpPoly, (p.toRETerm n).maxFVar = 0
  | .const z => RETerm.maxFVar_ofInt z
  | .varX _ => by simp only [ExpPoly.toRETerm]; split_ifs <;> rfl
  | .varY _ => by simp only [ExpPoly.toRETerm]; split_ifs <;> rfl
  | .add p q => by simp [ExpPoly.toRETerm, RETerm.maxFVar, maxFVar_toRETerm n p, maxFVar_toRETerm n q]
  | .mul p q => by simp [ExpPoly.toRETerm, RETerm.maxFVar, maxFVar_toRETerm n p, maxFVar_toRETerm n q]

lemma maxFVar_certSentence (cert : KantorovichCert) : (certSentence cert).maxFVar = 0 := by
  unfold certSentence
  apply maxFVar_exN
  simp only [REForm.and, REForm.not, REForm.maxFVar, Nat.max_zero, Nat.max_eq_zero_iff]
  constructor
  · apply maxFVar_andList
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    simp [REForm.maxFVar, RETerm.maxFVar, maxFVar_toRETerm]
  · apply maxFVar_andList
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    simp [REForm.posForm, REForm.and, REForm.not, REForm.ex, REForm.maxFVar,
      RETerm.maxFVar, RETerm.maxFVar_shift, maxFVar_toRETerm]

lemma maxFVar_dedekindSentence {m : ℕ} {φ : REForm} (hfv : φ.maxFVar = 0) :
    (dedekindSentence m φ).maxFVar = 0 := by
  unfold dedekindSentence
  apply maxFVar_allN
  simp only [REForm.and, REForm.not, REForm.ex, REForm.leForm, REForm.maxFVar,
    RETerm.maxFVar, RETerm.maxFVar_shift, REForm.maxFVar_shift, hfv, Nat.max_zero]

lemma mwAxioms_maxFVar : ∀ idx ψ, mwAxioms idx = some ψ → ψ.maxFVar = 0 := by
  intro idx ψ h
  unfold mwAxioms at h
  split at h
  · have hmem := List.mem_of_getElem? h
    have hcore : ∀ χ ∈ coreAxioms, χ.maxFVar = 0 := by decide
    exact hcore ψ hmem
  · dsimp only at h
    split at h
    · split_ifs at h with hc
      · simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact maxFVar_dedekindSentence hc.2
    · cases h
  · dsimp only at h
    split at h
    · split_ifs at h with hc
      · simp only [Option.some.injEq] at h; subst h
        exact maxFVar_certSentence _
    · cases h

lemma mwFullAxioms_maxFVar (idx : ℕ) (φ : REForm) (h : mwFullAxioms idx = some φ) :
    φ.maxFVar = 0 := by
  unfold mwFullAxioms at h
  split_ifs at h with heven
  · exact mwAxioms_maxFVar (idx / 2) φ h
  · dsimp only at h
    injection h with hφ; subst hφ
    exact khovanskiiSentence_maxFVar _ _

/-- Conditional completeness of `dp` given `IsExistentiallyClosed mwFullAxioms` and
`RealSchanuelProp`. -/
theorem dp_isComplete_of_EC (hec : IsExistentiallyClosed mwFullAxioms)
    (hSchanuel : RealSchanuelProp) (φ : ringUnaryLang.Sentence) :
    letI := ringUnaryStructure ℝ Real.exp
    ∃ fuel, ((dp fuel).run φ).isSome := by
  let _ := ringUnaryStructure ℝ Real.exp
  let ψ := REForm.ofSentence φ
  have hlc : ψ.lcAt 0 = true := REForm.lcAt_ofBoundedFormula φ
  have hfv : ψ.maxFVar = 0 := REForm.maxFVar_ofBoundedFormula φ
  have hclosed : ∀ idx χ, mwFullAxioms idx = some χ → χ.lcAt 0 = true ∧ χ.maxFVar = 0 := by
    intro idx χ hχ
    exact ⟨mwFullAxioms_lc idx χ hχ, mwFullAxioms_maxFVar idx χ hχ⟩
  have hext : ∀ idx χ, mwAxioms idx = some χ → ∃ idx', mwFullAxioms idx' = some χ :=
    fun idx χ hχ => ⟨2 * idx, mwAxioms_subset_mwFullAxioms idx χ hχ⟩
  have hsound : ModelsAx mwFullAxioms ℝ :=
    fun idx χ hχ fenv => mwFullAxioms_sound fenv idx χ hχ
  have hprov : Provable mwFullAxioms [] [ψ] ∨ Provable mwFullAxioms [] [ψ.not] := by
    by_cases hreal : ψ.eval (fun _ => (0 : ℝ)) []
    · exact Or.inl (complete_of_existentiallyClosed hclosed hext hsound hec hSchanuel ψ hlc hfv hreal)
    · have hnot : ψ.not.eval (fun _ => (0 : ℝ)) [] := by rwa [REForm.eval_not]
      have hlc_not : ψ.not.lcAt 0 = true := by simp [REForm.not, REForm.lcAt, hlc]
      have hfv_not : ψ.not.maxFVar = 0 := by simp [REForm.not, REForm.maxFVar, hfv]
      exact Or.inr (complete_of_existentiallyClosed hclosed hext hsound hec hSchanuel ψ.not
        hlc_not hfv_not hnot)
  rcases hprov with ⟨p, hp⟩ | ⟨p, hp⟩
  · refine ⟨encodeSeqProof p + 1, ?_⟩
    change (match evalGroundForm ψ with | some b => some b | none => searchProofAux ψ (encodeSeqProof p + 1)).isSome = true
    cases evalGroundForm ψ with
    | some _ => rfl
    | none =>
        exact searchProofAux_isSome_of_le ψ (Nat.lt_succ_self _) p
          (decodeSeqProof_encode p) (Or.inl hp)
  · refine ⟨encodeSeqProof p + 1, ?_⟩
    change (match evalGroundForm ψ with | some b => some b | none => searchProofAux ψ (encodeSeqProof p + 1)).isSome = true
    cases evalGroundForm ψ with
    | some _ => rfl
    | none =>
        exact searchProofAux_isSome_of_le ψ (Nat.lt_succ_self _) p
          (decodeSeqProof_encode p) (Or.inr hp)

end FODecide.RealExp
