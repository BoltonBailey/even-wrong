module

public import NotWrong.Tactics.Procedures.RealExpSchanuel
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Robinson's Model Completeness Test for `REForm`

This module proves Robinson's Model Completeness Test for any axiom system `ax : ℕ → Option REForm`
of `ringUnaryLang` sentences:

If `ax` is **existentially closed under extensions** (`IsExistentiallyClosed ax`) — meaning that for
every pair of models `M ↪[ringUnaryLang] N` of `ax`, every existential `REForm` with parameters in
`M` that holds in `N` also holds in `M` — then every `REForm` formula `φ` (locally closed at `0`)
is equivalent modulo `ax` to an existential `REForm` (`REForm.exN m ψ` with `ψ.isQF = true`).

As an immediate corollary (`complete_of_existentiallyClosed`), if `ax` extends `mwAxioms`, is sound
in `(ℝ, Real.exp)`, and satisfies `IsExistentiallyClosed ax`, then assuming `RealSchanuelProp`,
every sentence true in `(ℝ, Real.exp)` is provable from `ax` in `SeqProof`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ## Section 1: Syntax Helpers (`closeAt`, `shiftBVar`, `orExN`, `disjExN`) -/

namespace RETerm

/-- Replace free variable `c` with bound variable `k`. -/
def closeAt (k c : ℕ) : RETerm → RETerm
  | .bvar i => .bvar i
  | .fvar j => if j == c then .bvar k else .fvar j
  | .zero => .zero
  | .one => .one
  | .add s t => .add (closeAt k c s) (closeAt k c t)
  | .mul s t => .mul (closeAt k c s) (closeAt k c t)
  | .neg s => .neg (closeAt k c s)
  | .exp s => .exp (closeAt k c s)

/-- Shift all bound variables up by `d`. -/
def shiftBVar (d : ℕ) : RETerm → RETerm
  | .bvar i => .bvar (i + d)
  | .fvar j => .fvar j
  | .zero => .zero
  | .one => .one
  | .add s t => .add (shiftBVar d s) (shiftBVar d t)
  | .mul s t => .mul (shiftBVar d s) (shiftBVar d t)
  | .neg s => .neg (shiftBVar d s)
  | .exp s => .exp (shiftBVar d s)

lemma lcAt_closeAt {k n c : ℕ} (hk : k < n) :
    ∀ t : RETerm, t.lcAt n = true → (t.closeAt k c).lcAt n = true
  | .bvar _, h => h
  | .fvar j, _ => by
      dsimp only [closeAt]; split_ifs
      · simp [lcAt, hk]
      · rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [closeAt, lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨lcAt_closeAt hk s h.1, lcAt_closeAt hk t h.2⟩
  | .mul s t, h => by
      simp only [closeAt, lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨lcAt_closeAt hk s h.1, lcAt_closeAt hk t h.2⟩
  | .neg s, h => lcAt_closeAt hk s h
  | .exp s, h => lcAt_closeAt hk s h

lemma maxFVar_closeAt_le {k c : ℕ} :
    ∀ t : RETerm, t.maxFVar ≤ c + 1 → (t.closeAt k c).maxFVar ≤ c
  | .bvar _, _ => Nat.zero_le _
  | .fvar j, h => by
      dsimp only [maxFVar] at h
      dsimp only [closeAt]
      by_cases hj : j = c
      · subst hj; simp [maxFVar]
      · have hne : (j == c) = false := beq_false_of_ne hj
        rw [hne]
        change j + 1 ≤ c
        omega
  | .zero, _ => Nat.zero_le _
  | .one, _ => Nat.zero_le _
  | .add s t, h => by
      dsimp only [maxFVar, closeAt] at h ⊢
      exact max_le (maxFVar_closeAt_le s (le_trans (le_max_left _ _) h))
        (maxFVar_closeAt_le t (le_trans (le_max_right _ _) h))
  | .mul s t, h => by
      dsimp only [maxFVar, closeAt] at h ⊢
      exact max_le (maxFVar_closeAt_le s (le_trans (le_max_left _ _) h))
        (maxFVar_closeAt_le t (le_trans (le_max_right _ _) h))
  | .neg s, h => maxFVar_closeAt_le s h
  | .exp s, h => maxFVar_closeAt_le s h

lemma eval_closeAt {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (benv : List M) (c : ℕ) (x : M) :
    ∀ t : RETerm, t.lcAt benv.length = true →
      (t.closeAt benv.length c).eval fenv (benv ++ [x]) =
        t.eval (fun j => if j = c then x else fenv j) benv
  | .bvar i, h => by
      simp only [lcAt, decide_eq_true_eq] at h
      simp only [closeAt, eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | .fvar j, _ => by
      dsimp only [closeAt, eval]
      by_cases hj : j = c
      · subst hj
        simp [eval, List.getD_eq_getElem?_getD]
      · have hne : (j == c) = false := beq_false_of_ne hj
        simp [hne, hj, eval]
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [closeAt, eval, eval_closeAt fenv benv c x s h.1, eval_closeAt fenv benv c x t h.2]
  | .mul s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [closeAt, eval, eval_closeAt fenv benv c x s h.1, eval_closeAt fenv benv c x t h.2]
  | .neg s, h => by
      simp only [closeAt, eval, eval_closeAt fenv benv c x s h]
  | .exp s, h => by
      simp only [closeAt, eval, eval_closeAt fenv benv c x s h]

lemma lcAt_shiftBVar {d n : ℕ} :
    ∀ t : RETerm, t.lcAt n = true → (t.shiftBVar d).lcAt (n + d) = true
  | .bvar i, h => by simp only [lcAt, shiftBVar, decide_eq_true_eq] at h ⊢; omega
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [shiftBVar, lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨lcAt_shiftBVar s h.1, lcAt_shiftBVar t h.2⟩
  | .mul s t, h => by
      simp only [shiftBVar, lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨lcAt_shiftBVar s h.1, lcAt_shiftBVar t h.2⟩
  | .neg s, h => lcAt_shiftBVar s h
  | .exp s, h => lcAt_shiftBVar s h

lemma maxFVar_shiftBVar (d : ℕ) : ∀ t : RETerm, (t.shiftBVar d).maxFVar = t.maxFVar
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .zero => rfl
  | .one => rfl
  | .add s t => by simp [shiftBVar, maxFVar, maxFVar_shiftBVar d s, maxFVar_shiftBVar d t]
  | .mul s t => by simp [shiftBVar, maxFVar, maxFVar_shiftBVar d s, maxFVar_shiftBVar d t]
  | .neg s => maxFVar_shiftBVar d s
  | .exp s => maxFVar_shiftBVar d s

lemma eval_shiftBVar {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (pref benv : List M) :
    ∀ t : RETerm, (t.shiftBVar pref.length).eval fenv (pref ++ benv) = t.eval fenv benv
  | .bvar i => by
      simp only [shiftBVar, eval, List.getD_eq_getElem?_getD]
      rw [Nat.add_comm, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp
  | .fvar _ => rfl
  | .zero => rfl
  | .one => rfl
  | .add s t => by simp only [shiftBVar, eval, eval_shiftBVar fenv pref benv s, eval_shiftBVar fenv pref benv t]
  | .mul s t => by simp only [shiftBVar, eval, eval_shiftBVar fenv pref benv s, eval_shiftBVar fenv pref benv t]
  | .neg s => by simp only [shiftBVar, eval, eval_shiftBVar fenv pref benv s]
  | .exp s => by simp only [shiftBVar, eval, eval_shiftBVar fenv pref benv s]

lemma eval_append_right {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (benv suff : List M) :
    ∀ t : RETerm, t.lcAt benv.length = true →
      t.eval fenv (benv ++ suff) = t.eval fenv benv
  | .bvar i, h => by
      simp only [lcAt, decide_eq_true_eq] at h
      simp only [eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [eval, eval_append_right fenv benv suff s h.1, eval_append_right fenv benv suff t h.2]
  | .mul s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [eval, eval_append_right fenv benv suff s h.1, eval_append_right fenv benv suff t h.2]
  | .neg s, h => by simp only [eval, eval_append_right fenv benv suff s h]
  | .exp s, h => by simp only [eval, eval_append_right fenv benv suff s h]

lemma maxFVar_openAt_le {k : ℕ} {u : RETerm} :
    ∀ t : RETerm, (openAt k u t).maxFVar ≤ max t.maxFVar u.maxFVar
  | .bvar i => by
      dsimp only [openAt]; split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
  | .fvar _ => le_max_left _ _
  | .zero => Nat.zero_le _
  | .one => Nat.zero_le _
  | .add s t => by
      simp only [openAt, maxFVar]
      exact max_le (le_trans (maxFVar_openAt_le s) (max_le_max_right _ (le_max_left _ _)))
        (le_trans (maxFVar_openAt_le t) (max_le_max_right _ (le_max_right _ _)))
  | .mul s t => by
      simp only [openAt, maxFVar]
      exact max_le (le_trans (maxFVar_openAt_le s) (max_le_max_right _ (le_max_left _ _)))
        (le_trans (maxFVar_openAt_le t) (max_le_max_right _ (le_max_right _ _)))
  | .neg s => by simp only [openAt, maxFVar]; exact maxFVar_openAt_le s
  | .exp s => by simp only [openAt, maxFVar]; exact maxFVar_openAt_le s

end RETerm

namespace REForm

/-- Replace free variable `c` with bound variable `k`. -/
def closeAt (k c : ℕ) : REForm → REForm
  | .bot => .bot
  | .eq s t => .eq (s.closeAt k c) (t.closeAt k c)
  | .imp φ₁ φ₂ => .imp (closeAt k c φ₁) (closeAt k c φ₂)
  | .all χ => .all (closeAt (k + 1) c χ)

/-- Shift all bound variables up by `d`. -/
def shiftBVar (d : ℕ) : REForm → REForm
  | .bot => .bot
  | .eq s t => .eq (s.shiftBVar d) (t.shiftBVar d)
  | .imp φ₁ φ₂ => .imp (shiftBVar d φ₁) (shiftBVar d φ₂)
  | .all χ => .all (shiftBVar d χ)

lemma isQF_closeAt (k c : ℕ) : ∀ φ : REForm, φ.isQF = true → (φ.closeAt k c).isQF = true
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .imp φ₁ φ₂, h => by
      simp only [closeAt, isQF, Bool.and_eq_true] at h ⊢
      exact ⟨isQF_closeAt k c φ₁ h.1, isQF_closeAt k c φ₂ h.2⟩
  | .all _, h => by simp [isQF] at h

lemma lcAt_closeAt {k n c : ℕ} (hk : k < n) :
    ∀ φ : REForm, φ.isQF = true → φ.lcAt n = true → (φ.closeAt k c).lcAt n = true
  | .bot, _, _ => rfl
  | .eq s t, _, h => by
      simp only [closeAt, lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨RETerm.lcAt_closeAt hk s h.1, RETerm.lcAt_closeAt hk t h.2⟩
  | .imp φ₁ φ₂, hqf, h => by
      simp only [closeAt, isQF, lcAt, Bool.and_eq_true] at hqf h ⊢
      exact ⟨lcAt_closeAt hk φ₁ hqf.1 h.1, lcAt_closeAt hk φ₂ hqf.2 h.2⟩
  | .all _, hqf, _ => by simp [isQF] at hqf

lemma maxFVar_closeAt_le {k c : ℕ} :
    ∀ φ : REForm, φ.maxFVar ≤ c + 1 → (φ.closeAt k c).maxFVar ≤ c
  | .bot, _ => Nat.zero_le _
  | .eq s t, h => by
      dsimp only [maxFVar, closeAt] at h ⊢
      exact max_le (RETerm.maxFVar_closeAt_le s (le_trans (le_max_left _ _) h))
        (RETerm.maxFVar_closeAt_le t (le_trans (le_max_right _ _) h))
  | .imp φ₁ φ₂, h => by
      dsimp only [maxFVar, closeAt] at h ⊢
      exact max_le (maxFVar_closeAt_le φ₁ (le_trans (le_max_left _ _) h))
        (maxFVar_closeAt_le φ₂ (le_trans (le_max_right _ _) h))
  | .all χ, h => maxFVar_closeAt_le χ h

lemma eval_closeAt_qf {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (benv : List M) (c : ℕ) (x : M) :
    ∀ φ : REForm, φ.isQF = true → φ.lcAt benv.length = true →
      ((φ.closeAt benv.length c).eval fenv (benv ++ [x]) ↔
        φ.eval (fun j => if j = c then x else fenv j) benv)
  | .bot, _, _ => Iff.rfl
  | .eq s t, _, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [closeAt, eval, RETerm.eval_closeAt fenv benv c x s h.1,
        RETerm.eval_closeAt fenv benv c x t h.2]
  | .imp φ₁ φ₂, hqf, h => by
      simp only [isQF, lcAt, Bool.and_eq_true] at hqf h
      simp only [closeAt, eval, eval_closeAt_qf fenv benv c x φ₁ hqf.1 h.1,
        eval_closeAt_qf fenv benv c x φ₂ hqf.2 h.2]
  | .all _, hqf, _ => by simp [isQF] at hqf

lemma isQF_shiftBVar (d : ℕ) : ∀ φ : REForm, φ.isQF = true → (φ.shiftBVar d).isQF = true
  | .bot, _ => rfl
  | .eq _ _, _ => rfl
  | .imp φ₁ φ₂, h => by
      simp only [shiftBVar, isQF, Bool.and_eq_true] at h ⊢
      exact ⟨isQF_shiftBVar d φ₁ h.1, isQF_shiftBVar d φ₂ h.2⟩
  | .all _, h => by simp [isQF] at h

lemma lcAt_shiftBVar {d n : ℕ} :
    ∀ φ : REForm, φ.isQF = true → φ.lcAt n = true → (φ.shiftBVar d).lcAt (n + d) = true
  | .bot, _, _ => rfl
  | .eq s t, _, h => by
      simp only [shiftBVar, lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨RETerm.lcAt_shiftBVar s h.1, RETerm.lcAt_shiftBVar t h.2⟩
  | .imp φ₁ φ₂, hqf, h => by
      simp only [shiftBVar, isQF, lcAt, Bool.and_eq_true] at hqf h ⊢
      exact ⟨lcAt_shiftBVar φ₁ hqf.1 h.1, lcAt_shiftBVar φ₂ hqf.2 h.2⟩
  | .all _, hqf, _ => by simp [isQF] at hqf

lemma maxFVar_shiftBVar (d : ℕ) : ∀ φ : REForm, (φ.shiftBVar d).maxFVar = φ.maxFVar
  | .bot => rfl
  | .eq s t => by simp [shiftBVar, maxFVar, RETerm.maxFVar_shiftBVar]
  | .imp φ₁ φ₂ => by simp [shiftBVar, maxFVar, maxFVar_shiftBVar d φ₁, maxFVar_shiftBVar d φ₂]
  | .all χ => maxFVar_shiftBVar d χ

lemma eval_shiftBVar_qf {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (pref benv : List M) :
    ∀ φ : REForm, φ.isQF = true →
      ((φ.shiftBVar pref.length).eval fenv (pref ++ benv) ↔ φ.eval fenv benv)
  | .bot, _ => Iff.rfl
  | .eq s t, _ => by simp only [shiftBVar, eval, RETerm.eval_shiftBVar]
  | .imp φ₁ φ₂, hqf => by
      simp only [isQF, Bool.and_eq_true] at hqf
      simp only [shiftBVar, eval, eval_shiftBVar_qf fenv pref benv φ₁ hqf.1,
        eval_shiftBVar_qf fenv pref benv φ₂ hqf.2]
  | .all _, hqf => by simp [isQF] at hqf

lemma lcAt_mono_qf {n m : ℕ} (hnm : n ≤ m) :
    ∀ φ : REForm, φ.isQF = true → φ.lcAt n = true → φ.lcAt m = true
  | .bot, _, _ => rfl
  | .eq s t, _, h => by
      simp only [lcAt, Bool.and_eq_true] at h ⊢
      exact ⟨RETerm.lcAt_mono hnm s h.1, RETerm.lcAt_mono hnm t h.2⟩
  | .imp φ₁ φ₂, hqf, h => by
      simp only [isQF, lcAt, Bool.and_eq_true] at hqf h ⊢
      exact ⟨lcAt_mono_qf hnm φ₁ hqf.1 h.1, lcAt_mono_qf hnm φ₂ hqf.2 h.2⟩
  | .all _, hqf, _ => by simp [isQF] at hqf

lemma eval_append_right_qf {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (benv suff : List M) :
    ∀ φ : REForm, φ.isQF = true → φ.lcAt benv.length = true →
      (φ.eval fenv (benv ++ suff) ↔ φ.eval fenv benv)
  | .bot, _, _ => Iff.rfl
  | .eq s t, _, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [eval, RETerm.eval_append_right fenv benv suff s h.1,
        RETerm.eval_append_right fenv benv suff t h.2]
  | .imp φ₁ φ₂, hqf, h => by
      simp only [isQF, lcAt, Bool.and_eq_true] at hqf h
      simp only [eval, eval_append_right_qf fenv benv suff φ₁ hqf.1 h.1,
        eval_append_right_qf fenv benv suff φ₂ hqf.2 h.2]
  | .all _, hqf, _ => by simp [isQF] at hqf

lemma maxFVar_openAt_le {k : ℕ} {u : RETerm} :
    ∀ φ : REForm, (φ.openAt k u).maxFVar ≤ max φ.maxFVar u.maxFVar
  | .bot => Nat.zero_le _
  | .eq s t => by
      simp only [openAt, maxFVar]
      exact max_le (le_trans (RETerm.maxFVar_openAt_le s) (max_le_max_right _ (le_max_left _ _)))
        (le_trans (RETerm.maxFVar_openAt_le t) (max_le_max_right _ (le_max_right _ _)))
  | .imp φ₁ φ₂ => by
      simp only [openAt, maxFVar]
      exact max_le (le_trans (maxFVar_openAt_le φ₁) (max_le_max_right _ (le_max_left _ _)))
        (le_trans (maxFVar_openAt_le φ₂) (max_le_max_right _ (le_max_right _ _)))
  | .all χ => maxFVar_openAt_le χ

lemma maxFVar_exN (n : ℕ) (ψ : REForm) : (REForm.exN n ψ).maxFVar = ψ.maxFVar := by
  induction n generalizing ψ with
  | zero => rfl
  | succ m ih =>
      simp only [REForm.exN, REForm.ex, REForm.not, maxFVar]
      rw [ih ψ]; omega

/-- Disjunction of two existential formulas `exN n₁ ψ₁` and `exN n₂ ψ₂` as a single `exN`. -/
lemma exists_or_exN {k n₁ n₂ : ℕ} (ψ₁ ψ₂ : REForm)
    (hqf₁ : ψ₁.isQF = true) (hlc₁ : ψ₁.lcAt n₁ = true) (hfv₁ : ψ₁.maxFVar ≤ k)
    (hqf₂ : ψ₂.isQF = true) (hlc₂ : ψ₂.lcAt n₂ = true) (hfv₂ : ψ₂.maxFVar ≤ k) :
    ∃ (m : ℕ) (χ : REForm), χ.isQF = true ∧ χ.lcAt m = true ∧ χ.maxFVar ≤ k ∧
      ∀ (M : Type*) [Nonempty M] [ringUnaryLang.Structure M] (fenv : ℕ → M),
        (REForm.exN m χ).eval fenv [] ↔
          ((REForm.exN n₁ ψ₁).eval fenv [] ∨ (REForm.exN n₂ ψ₂).eval fenv []) := by
  refine ⟨n₁ + n₂, REForm.or ψ₁ (ψ₂.shiftBVar n₁), ?_, ?_, ?_, ?_⟩
  · simp [REForm.or, REForm.not, isQF, hqf₁, isQF_shiftBVar n₁ ψ₂ hqf₂]
  · simp only [REForm.or, REForm.not, lcAt, Bool.and_eq_true, Bool.and_true]
    exact ⟨lcAt_mono_qf (Nat.le_add_right n₁ n₂) ψ₁ hqf₁ hlc₁,
      by rw [Nat.add_comm]; exact lcAt_shiftBVar ψ₂ hqf₂ hlc₂⟩
  · simp [REForm.or, REForm.not, maxFVar, maxFVar_shiftBVar, hfv₁, hfv₂]
  · intro M _ _ fenv
    simp only [eval_exN, List.append_nil, REForm.eval_or]
    constructor
    · rintro ⟨x, hx⟩
      let x₁ : Fin n₁ → M := fun i => x (Fin.castAdd n₂ i)
      let x₂ : Fin n₂ → M := fun i => x (Fin.natAdd n₁ i)
      have hlist : List.ofFn x = List.ofFn x₁ ++ List.ofFn x₂ := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        by_cases h1 : i < n₁
        · rw [List.getElem_append_left (by simp [h1])]; simp [x₁]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_ofFn, List.length_ofFn, x₂, Fin.natAdd]
          congr 1; ext; dsimp; omega
      rw [hlist] at hx
      rcases hx with h1 | h2
      · left; refine ⟨x₁, ?_⟩
        rwa [eval_append_right_qf fenv (List.ofFn x₁) (List.ofFn x₂) ψ₁ hqf₁ (by simpa)] at h1
      · right; refine ⟨x₂, ?_⟩
        have hlen : (List.ofFn x₁).length = n₁ := List.length_ofFn
        have h2' : (ψ₂.shiftBVar (List.ofFn x₁).length).eval fenv (List.ofFn x₁ ++ List.ofFn x₂) := by
          simpa [hlen] using h2
        exact (eval_shiftBVar_qf fenv (List.ofFn x₁) (List.ofFn x₂) ψ₂ hqf₂).mp h2'
    · rintro (⟨x₁, hx₁⟩ | ⟨x₂, hx₂⟩)
      · obtain ⟨m0⟩ := ‹Nonempty M›
        let x : Fin (n₁ + n₂) → M := Fin.append x₁ (fun _ => m0)
        refine ⟨x, Or.inl ?_⟩
        have hlist : List.ofFn x = List.ofFn x₁ ++ List.ofFn (fun _ : Fin n₂ => m0) := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          by_cases h1 : i < n₁
          · rw [List.getElem_append_left (by simp [h1])]
            simp only [List.getElem_ofFn, x]
            have : (⟨i, by simp at hi1; exact hi1⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨i, h1⟩ :=
              Fin.ext rfl
            rw [this, Fin.append_left]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn, x]
            have : (⟨i, by simp at hi1; exact hi1⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ ⟨i - n₁, by simp at hi1; omega⟩ := Fin.ext (by simp; omega)
            rw [this, Fin.append_right]
        rw [hlist, eval_append_right_qf fenv (List.ofFn x₁) _ ψ₁ hqf₁ (by simpa)]
        exact hx₁
      · obtain ⟨m0⟩ := ‹Nonempty M›
        let x : Fin (n₁ + n₂) → M := Fin.append (fun _ => m0) x₂
        refine ⟨x, Or.inr ?_⟩
        have hlist : List.ofFn x = List.ofFn (fun _ : Fin n₁ => m0) ++ List.ofFn x₂ := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          by_cases h1 : i < n₁
          · rw [List.getElem_append_left (by simp [h1])]
            simp only [List.getElem_ofFn, x]
            have : (⟨i, by simp at hi1; exact hi1⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨i, h1⟩ :=
              Fin.ext rfl
            rw [this, Fin.append_left]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn, x]
            have : (⟨i, by simp at hi1; exact hi1⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ ⟨i - n₁, by simp at hi1; omega⟩ := Fin.ext (by simp; omega)
            rw [this, Fin.append_right]
        rw [hlist]
        have hlen : (List.ofFn (fun _ : Fin n₁ => m0)).length = n₁ := List.length_ofFn
        have h2 := (eval_shiftBVar_qf fenv (List.ofFn (fun _ : Fin n₁ => m0)) (List.ofFn x₂) ψ₂ hqf₂).mpr hx₂
        simpa [hlen] using h2

/-- Finite disjunction of existential formulas as a single `exN`. -/
lemma exists_disj_exN {k : ℕ} (L : List (Σ m : ℕ, REForm))
    (hL : ∀ p ∈ L, p.2.isQF = true ∧ p.2.lcAt p.1 = true ∧ p.2.maxFVar ≤ k) :
    ∃ (m : ℕ) (χ : REForm), χ.isQF = true ∧ χ.lcAt m = true ∧ χ.maxFVar ≤ k ∧
      ∀ (M : Type*) [Nonempty M] [ringUnaryLang.Structure M] (fenv : ℕ → M),
        (REForm.exN m χ).eval fenv [] ↔ ∃ p ∈ L, (REForm.exN p.1 p.2).eval fenv [] := by
  induction L with
  | nil =>
      refine ⟨0, .bot, rfl, rfl, Nat.zero_le _, fun M _ _ fenv => ?_⟩
      simp [REForm.exN, REForm.eval]
  | cons p tl ih =>
      obtain ⟨hqf1, hlc1, hfv1⟩ := hL p (List.mem_cons_self ..)
      obtain ⟨m2, χ2, hqf2, hlc2, hfv2, hev2⟩ :=
        ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      obtain ⟨m, χ, hqf, hlc, hfv, hev⟩ :=
        exists_or_exN p.2 χ2 hqf1 hlc1 hfv1 hqf2 hlc2 hfv2
      refine ⟨m, χ, hqf, hlc, hfv, fun M _ _ fenv => ?_⟩
      rw [hev M fenv, hev2 M fenv]
      simp

end REForm

/-! ## Section 2: Translation `REForm` → Mathlib `ringUnaryLang[[α]].BoundedFormula` -/

/-- Constant function symbol `i : α` in `ringUnaryLang[[α]]`. -/
abbrev constSym {α : Type*} (a : α) : (ringUnaryLang[[α]]).Functions 0 := Sum.inr a

/-- Translate `RETerm` to a Mathlib `ringUnaryLang[[Fin k]].Term (Empty ⊕ Fin n)`. -/
def RETerm.toLTerm (k n : ℕ) : RETerm → (ringUnaryLang[[Fin k]]).Term (Empty ⊕ Fin n)
  | .bvar i =>
      if h : i < n then Term.var (Sum.inr ⟨n - 1 - i, by omega⟩)
      else Term.func (Sum.inl RingUnaryFunc.zero) ![]
  | .fvar j =>
      if h : j < k then Term.func (constSym (⟨j, h⟩ : Fin k)) ![]
      else Term.func (Sum.inl RingUnaryFunc.zero) ![]
  | .zero => Term.func (Sum.inl RingUnaryFunc.zero) ![]
  | .one => Term.func (Sum.inl RingUnaryFunc.one) ![]
  | .add s t => Term.func (Sum.inl RingUnaryFunc.add) ![s.toLTerm k n, t.toLTerm k n]
  | .mul s t => Term.func (Sum.inl RingUnaryFunc.mul) ![s.toLTerm k n, t.toLTerm k n]
  | .neg s => Term.func (Sum.inl RingUnaryFunc.neg) ![s.toLTerm k n]
  | .exp s => Term.func (Sum.inl RingUnaryFunc.f) ![s.toLTerm k n]

/-- Translate `REForm` to a Mathlib `ringUnaryLang[[Fin k]].BoundedFormula Empty n`. -/
def REForm.toLBForm (k : ℕ) : (n : ℕ) → REForm → (ringUnaryLang[[Fin k]]).BoundedFormula Empty n
  | _, .bot => BoundedFormula.falsum
  | n, .eq s t => (s.toLTerm k n).bdEqual (t.toLTerm k n)
  | n, .imp φ₁ φ₂ => (φ₁.toLBForm k n).imp (φ₂.toLBForm k n)
  | n, .all χ => (χ.toLBForm k (n + 1)).all

/-- Convert a `Fin n → M` tuple (Mathlib `xs`, innermost at `Fin.last`) to a reversed `List M`
(our `REForm.eval` `benv`, innermost at index `0`). -/
def tupleToBEnv {M : Type*} {n : ℕ} (xs : Fin n → M) : List M :=
  List.ofFn (fun i : Fin n => xs ⟨n - 1 - i.1, by omega⟩)

lemma tupleToBEnv_snoc {M : Type*} {n : ℕ} (xs : Fin n → M) (x : M) :
    tupleToBEnv (Fin.snoc xs x) = x :: tupleToBEnv xs := by
  apply List.ext_getElem (by simp [tupleToBEnv])
  intro i hi1 hi2
  cases i with
  | zero =>
      simp only [tupleToBEnv, List.getElem_ofFn, List.getElem_cons_zero]
      have hlast : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast, Fin.snoc_last]
  | succ j =>
      simp only [tupleToBEnv, List.getElem_ofFn, List.getElem_cons_succ]
      have hcast : (⟨n + 1 - 1 - (j + 1), by omega⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨n - 1 - j, by simp [tupleToBEnv] at hi2; omega⟩ := Fin.ext (by simp; omega)
      rw [hcast, Fin.snoc_castSucc]

/-- Evaluation of `RETerm.toLTerm` in ANY `ringUnaryLang[[Fin k]].Structure M`, using the
`ringUnaryLang`-reduct on `M`. -/
lemma realize_toLTerm_any {M : Type*} {k n : ℕ} [ringUnaryLang[[Fin k]].Structure M]
    (fenv : ℕ → M)
    (hfenv : ∀ i : Fin k, fenv i.1 = Structure.funMap (L := ringUnaryLang[[Fin k]]) (constSym i) ![])
    (xs : Fin n → M) :
    letI : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
    ∀ (t : RETerm), t.lcAt n = true → t.maxFVar ≤ k →
      (t.toLTerm k n).realize (Sum.elim Empty.elim xs) = t.eval fenv (tupleToBEnv xs) := by
  let _ : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
  intro t
  induction t with
  | bvar i =>
      intro hlc _
      simp only [RETerm.lcAt, decide_eq_true_eq] at hlc
      simp only [RETerm.toLTerm, hlc, dite_true, Term.realize_var, Sum.elim_inr,
        RETerm.eval, tupleToBEnv, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hlc]
  | fvar j =>
      intro _ hfv
      dsimp only [RETerm.maxFVar] at hfv
      have hj : j < k := by omega
      simp only [RETerm.toLTerm, hj, dite_true, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (constSym (⟨j, hj⟩ : Fin k)) _ = fenv j
      have h0 : (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[Fin k]])
          (Sum.elim Empty.elim xs) (![] i)) = ![] := Subsingleton.elim _ _
      rw [h0]; exact (hfenv ⟨j, hj⟩).symm
  | zero =>
      intro _ _
      simp only [RETerm.toLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.zero) _ =
        Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.zero) ![]
      congr 1; exact Subsingleton.elim _ _
  | one =>
      intro _ _
      simp only [RETerm.toLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.one) _ =
        Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.one) ![]
      congr 1; exact Subsingleton.elim _ _
  | add s t ihs iht =>
      intro hlc hfv
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      dsimp only [RETerm.maxFVar] at hfv
      simp only [RETerm.toLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.add) _ =
        Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.add) _
      congr 1; ext i; fin_cases i
      · exact ihs hlc.1 (le_trans (le_max_left _ _) hfv)
      · exact iht hlc.2 (le_trans (le_max_right _ _) hfv)
  | mul s t ihs iht =>
      intro hlc hfv
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      dsimp only [RETerm.maxFVar] at hfv
      simp only [RETerm.toLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.mul) _ =
        Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.mul) _
      congr 1; ext i; fin_cases i
      · exact ihs hlc.1 (le_trans (le_max_left _ _) hfv)
      · exact iht hlc.2 (le_trans (le_max_right _ _) hfv)
  | neg s ihs =>
      intro hlc hfv
      simp only [RETerm.toLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.neg) _ =
        Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.neg) _
      congr 1; ext i; fin_cases i
      exact ihs hlc hfv
  | exp s ihs =>
      intro hlc hfv
      simp only [RETerm.toLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.f) _ =
        Structure.funMap (L := ringUnaryLang[[Fin k]]) (Sum.inl RingUnaryFunc.f) _
      congr 1; ext i; fin_cases i
      exact ihs hlc hfv

lemma realize_toLBForm_any {M : Type*} {k : ℕ} [ringUnaryLang[[Fin k]].Structure M]
    (fenv : ℕ → M)
    (hfenv : ∀ i : Fin k, fenv i.1 = Structure.funMap (L := ringUnaryLang[[Fin k]]) (constSym i) ![]) :
    letI : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
    ∀ (φ : REForm) (n : ℕ) (xs : Fin n → M), φ.lcAt n = true → φ.maxFVar ≤ k →
      ((φ.toLBForm k n).Realize Empty.elim xs ↔ φ.eval fenv (tupleToBEnv xs)) := by
  let _ : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
  intro φ
  induction φ with
  | bot => intro _ _ _ _; simp [REForm.toLBForm, REForm.eval, BoundedFormula.Realize]
  | eq s t =>
      intro n xs hlc hfv
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      dsimp only [REForm.maxFVar] at hfv
      simp only [REForm.toLBForm, BoundedFormula.realize_bdEqual, REForm.eval,
        realize_toLTerm_any fenv hfenv xs s hlc.1 (le_trans (le_max_left _ _) hfv),
        realize_toLTerm_any fenv hfenv xs t hlc.2 (le_trans (le_max_right _ _) hfv)]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      intro n xs hlc hfv
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      dsimp only [REForm.maxFVar] at hfv
      simp only [REForm.toLBForm, BoundedFormula.realize_imp, REForm.eval,
        ih₁ n xs hlc.1 (le_trans (le_max_left _ _) hfv),
        ih₂ n xs hlc.2 (le_trans (le_max_right _ _) hfv)]
  | all χ ih =>
      intro n xs hlc hfv
      simp only [REForm.toLBForm, BoundedFormula.realize_all, REForm.eval]
      constructor
      · intro h x
        rw [← tupleToBEnv_snoc xs x]
        exact (ih (n + 1) (Fin.snoc xs x) hlc hfv).mp (h x)
      · intro h x
        exact (ih (n + 1) (Fin.snoc xs x) hlc hfv).mpr (by rw [tupleToBEnv_snoc]; exact h x)

def REForm.toLSentence (k : ℕ) (φ : REForm) : (ringUnaryLang[[Fin k]]).Sentence :=
  φ.toLBForm k 0

lemma realize_toLSentence_any {M : Type*} {k : ℕ} [ringUnaryLang[[Fin k]].Structure M]
    (fenv : ℕ → M)
    (hfenv : ∀ i : Fin k, fenv i.1 = Structure.funMap (L := ringUnaryLang[[Fin k]]) (constSym i) ![])
    (φ : REForm) (hlc : φ.lcAt 0 = true) (hfv : φ.maxFVar ≤ k) :
    letI : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
    (M ⊨ φ.toLSentence k) ↔ φ.eval fenv [] := by
  let _ : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
  have h := realize_toLBForm_any fenv hfenv φ 0 ![] hlc hfv
  have hfin : (default : Fin 0 → M) = ![] := Subsingleton.elim _ _
  have hem : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
  simpa [Sentence.Realize, Formula.Realize, REForm.toLSentence, tupleToBEnv, hfin, hem] using h

/-- Pure `ringUnaryLang.Sentence` for a closed `REForm` (`maxFVar = 0`). -/
def RETerm.toClosedLTerm (n : ℕ) : RETerm → ringUnaryLang.Term (Empty ⊕ Fin n)
  | .bvar i =>
      if h : i < n then Term.var (Sum.inr ⟨n - 1 - i, by omega⟩)
      else Term.func RingUnaryFunc.zero ![]
  | .fvar _ => Term.func RingUnaryFunc.zero ![]
  | .zero => Term.func RingUnaryFunc.zero ![]
  | .one => Term.func RingUnaryFunc.one ![]
  | .add s t => Term.func RingUnaryFunc.add ![s.toClosedLTerm n, t.toClosedLTerm n]
  | .mul s t => Term.func RingUnaryFunc.mul ![s.toClosedLTerm n, t.toClosedLTerm n]
  | .neg s => Term.func RingUnaryFunc.neg ![s.toClosedLTerm n]
  | .exp s => Term.func RingUnaryFunc.f ![s.toClosedLTerm n]

def REForm.toClosedLBForm : (n : ℕ) → REForm → ringUnaryLang.BoundedFormula Empty n
  | _, .bot => BoundedFormula.falsum
  | n, .eq s t => (s.toClosedLTerm n).bdEqual (t.toClosedLTerm n)
  | n, .imp φ₁ φ₂ => (φ₁.toClosedLBForm n).imp (φ₂.toClosedLBForm n)
  | n, .all χ => (χ.toClosedLBForm (n + 1)).all

def REForm.toClosedLSentence (φ : REForm) : ringUnaryLang.Sentence :=
  φ.toClosedLBForm 0

lemma realize_toClosedLTerm {M : Type*} [ringUnaryLang.Structure M]
    {n : ℕ} (fenv : ℕ → M) (xs : Fin n → M) :
    ∀ (t : RETerm), t.lcAt n = true → t.maxFVar = 0 →
      (t.toClosedLTerm n).realize (Sum.elim Empty.elim xs) = t.eval fenv (tupleToBEnv xs)
  | .bvar i, hlc, _ => by
      simp only [RETerm.lcAt, decide_eq_true_eq] at hlc
      simp only [RETerm.toClosedLTerm, hlc, dite_true, Term.realize_var, Sum.elim_inr,
        RETerm.eval, tupleToBEnv, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hlc]
  | .fvar _, _, hfv => by simp [RETerm.maxFVar] at hfv
  | .zero, _, _ => by
      simp only [RETerm.toClosedLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero _ =
        Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero ![]
      congr 1; exact Subsingleton.elim _ _
  | .one, _, _ => by
      simp only [RETerm.toClosedLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.one _ =
        Structure.funMap (L := ringUnaryLang) RingUnaryFunc.one ![]
      congr 1; exact Subsingleton.elim _ _
  | .add s t, hlc, hfv => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      simp only [RETerm.maxFVar, Nat.max_eq_zero_iff] at hfv
      simp only [RETerm.toClosedLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add _ =
        Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add _
      congr 1; ext i; fin_cases i
      · exact realize_toClosedLTerm fenv xs s hlc.1 hfv.1
      · exact realize_toClosedLTerm fenv xs t hlc.2 hfv.2
  | .mul s t, hlc, hfv => by
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      simp only [RETerm.maxFVar, Nat.max_eq_zero_iff] at hfv
      simp only [RETerm.toClosedLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul _ =
        Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul _
      congr 1; ext i; fin_cases i
      · exact realize_toClosedLTerm fenv xs s hlc.1 hfv.1
      · exact realize_toClosedLTerm fenv xs t hlc.2 hfv.2
  | .neg s, hlc, hfv => by
      simp only [RETerm.toClosedLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg _ =
        Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg _
      congr 1; ext i; fin_cases i
      exact realize_toClosedLTerm fenv xs s hlc hfv
  | .exp s, hlc, hfv => by
      simp only [RETerm.toClosedLTerm, RETerm.eval]
      change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f _ =
        Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f _
      congr 1; ext i; fin_cases i
      exact realize_toClosedLTerm fenv xs s hlc hfv

lemma realize_toClosedLBForm {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) :
    ∀ (φ : REForm) (n : ℕ) (xs : Fin n → M), φ.lcAt n = true → φ.maxFVar = 0 →
      ((φ.toClosedLBForm n).Realize Empty.elim xs ↔ φ.eval fenv (tupleToBEnv xs))
  | .bot, _, _, _, _ => by simp [REForm.toClosedLBForm, REForm.eval, BoundedFormula.Realize]
  | .eq s t, n, xs, hlc, hfv => by
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      simp only [REForm.maxFVar, Nat.max_eq_zero_iff] at hfv
      simp only [REForm.toClosedLBForm, BoundedFormula.realize_bdEqual, REForm.eval,
        realize_toClosedLTerm fenv xs s hlc.1 hfv.1,
        realize_toClosedLTerm fenv xs t hlc.2 hfv.2]
  | .imp φ₁ φ₂, n, xs, hlc, hfv => by
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      simp only [REForm.maxFVar, Nat.max_eq_zero_iff] at hfv
      simp only [REForm.toClosedLBForm, BoundedFormula.realize_imp, REForm.eval,
        realize_toClosedLBForm fenv φ₁ n xs hlc.1 hfv.1,
        realize_toClosedLBForm fenv φ₂ n xs hlc.2 hfv.2]
  | .all χ, n, xs, hlc, hfv => by
      simp only [REForm.toClosedLBForm, BoundedFormula.realize_all, REForm.eval]
      constructor
      · intro h x
        rw [← tupleToBEnv_snoc xs x]
        exact (realize_toClosedLBForm fenv χ (n + 1) (Fin.snoc xs x) hlc hfv).mp (h x)
      · intro h x
        exact (realize_toClosedLBForm fenv χ (n + 1) (Fin.snoc xs x) hlc hfv).mpr
          (by rw [tupleToBEnv_snoc]; exact h x)

lemma realize_toClosedLSentence {M : Type*} [ringUnaryLang.Structure M]
    (fenv : ℕ → M) (φ : REForm) (hlc : φ.lcAt 0 = true) (hfv : φ.maxFVar = 0) :
    (M ⊨ φ.toClosedLSentence) ↔ φ.eval fenv [] := by
  have h := realize_toClosedLBForm fenv φ 0 ![] hlc hfv
  have hfin : (default : Fin 0 → M) = ![] := Subsingleton.elim _ _
  have hem : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
  simpa [Sentence.Realize, Formula.Realize, REForm.toClosedLSentence, tupleToBEnv, hfin, hem] using h

/-! ## Section 3: Models of `ax` and Existential Closedness -/

/-- A `ringUnaryLang`-structure `M` satisfies axiom list `ax`. -/
def ModelsAx (ax : ℕ → Option REForm) (M : Type*) [ringUnaryLang.Structure M] : Prop :=
  ∀ idx ψ, ax idx = some ψ → ∀ fenv : ℕ → M, ψ.eval fenv []

/-- The Mathlib `ringUnaryLang.Theory` corresponding to `ax`. -/
def axTheory (ax : ℕ → Option REForm) : ringUnaryLang.Theory :=
  { s | ∃ idx ψ, ax idx = some ψ ∧ s = ψ.toClosedLSentence }

lemma models_axTheory_iff {ax : ℕ → Option REForm}
    (hax_closed : ∀ idx ψ, ax idx = some ψ → ψ.lcAt 0 = true ∧ ψ.maxFVar = 0)
    (M : Type*) [Nonempty M] [ringUnaryLang.Structure M] :
    (M ⊨ axTheory ax) ↔ ModelsAx ax M := by
  constructor
  · intro hM idx ψ hψ fenv
    have hmem : ψ.toClosedLSentence ∈ axTheory ax := ⟨idx, ψ, hψ, rfl⟩
    have hsat := Theory.realize_sentence_of_mem (axTheory ax) hmem (M := M)
    exact (realize_toClosedLSentence fenv ψ (hax_closed idx ψ hψ).1 (hax_closed idx ψ hψ).2).mp hsat
  · intro hM
    refine ⟨fun s hs => ?_⟩
    obtain ⟨idx, ψ, hψ, rfl⟩ := hs
    obtain ⟨m0⟩ := ‹Nonempty M›
    exact (realize_toClosedLSentence (fun _ => m0) ψ (hax_closed idx ψ hψ).1
      (hax_closed idx ψ hψ).2).mpr (hM idx ψ hψ (fun _ => m0))

/-- `ax` is **existentially closed under extensions** if for every embedding `ι : M ↪[ringUnaryLang] N`
between models of `ax`, every existential `REForm` with parameters in `M` true in `N` is true in `M`. -/
def IsExistentiallyClosed (ax : ℕ → Option REForm) : Prop :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [ringUnaryLang.Structure M] [ringUnaryLang.Structure N],
    ModelsAx ax M → ModelsAx ax N → ∀ (ι : M ↪[ringUnaryLang] N),
      ∀ (n : ℕ) (ψ : REForm), ψ.isQF = true → ψ.lcAt n = true →
        ∀ (fenv : ℕ → M), (REForm.exN n ψ).eval (ι ∘ fenv) [] → (REForm.exN n ψ).eval fenv []

/-! ## Section 4: Atomic Diagram of a Model `M` in `ringUnaryLang[[M]]` -/

section AtomicDiagram

variable {M : Type} [ringUnaryLang.Structure M]

/-- Constant term for `m : M` in `ringUnaryLang[[M]]`. -/
def cM (m : M) : (ringUnaryLang[[M]]).Term (Empty ⊕ Fin 0) :=
  Term.func (constSym m) ![]

/-- Data representation of atomic diagram items of `M`. -/
inductive DiagItem (M : Type) : Type
  | neq (a b : M) (h : a ≠ b) : DiagItem M
  | zero : DiagItem M
  | one : DiagItem M
  | add (a b : M) : DiagItem M
  | mul (a b : M) : DiagItem M
  | neg (a : M) : DiagItem M
  | exp (a : M) : DiagItem M

/-- Sentence in `ringUnaryLang[[M]]` corresponding to a `DiagItem M`. -/
def DiagItem.toSentence : DiagItem M → (ringUnaryLang[[M]]).Sentence
  | .neq a b _ => ((cM a).bdEqual (cM b)).not
  | .zero => (Term.func (Sum.inl RingUnaryFunc.zero) ![]).bdEqual (cM mZero)
  | .one => (Term.func (Sum.inl RingUnaryFunc.one) ![]).bdEqual (cM mOne)
  | .add a b => (Term.func (Sum.inl RingUnaryFunc.add) ![cM a, cM b]).bdEqual (cM (mAdd a b))
  | .mul a b => (Term.func (Sum.inl RingUnaryFunc.mul) ![cM a, cM b]).bdEqual (cM (mMul a b))
  | .neg a => (Term.func (Sum.inl RingUnaryFunc.neg) ![cM a]).bdEqual (cM (mNeg a))
  | .exp a => (Term.func (Sum.inl RingUnaryFunc.f) ![cM a]).bdEqual (cM (mExp a))

def atomicDiag (M : Type) [ringUnaryLang.Structure M] : (ringUnaryLang[[M]]).Theory :=
  { s | ∃ d : DiagItem M, d.toSentence = s }

/-- Any `ringUnaryLang[[M]]`-structure `N` modeling `atomicDiag M` yields an embedding
`M ↪[ringUnaryLang] N` into its `ringUnaryLang`-reduct. -/
def embeddingOfAtomicDiag (N : Type) [ringUnaryLang[[M]].Structure N] [N ⊨ atomicDiag M] :
    letI : ringUnaryLang.Structure N := (ringUnaryLang.lhomWithConstants M).reduct N
    M ↪[ringUnaryLang] N :=
  letI : ringUnaryLang.Structure N := (ringUnaryLang.lhomWithConstants M).reduct N
  { toFun := fun m => Structure.funMap (L := ringUnaryLang[[M]]) (constSym m) ![]
    inj' := fun a b hab => by
      by_contra hne
      have hsat := Theory.realize_sentence_of_mem (atomicDiag M) ⟨DiagItem.neq a b hne, rfl⟩ (M := N)
      simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
      apply hsat
      convert hab using 1 <;> (congr 1; exact Subsingleton.elim _ _)
    map_fun' := fun {n} fn x => by
      cases fn with
      | zero =>
          have hsat := Theory.realize_sentence_of_mem (atomicDiag M) ⟨DiagItem.zero, rfl⟩ (M := N)
          simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
          have hx : x = ![] := Subsingleton.elim _ _
          subst hx
          have h1 : Structure.funMap (L := ringUnaryLang[[M]]) (constSym mZero) ![] =
              Structure.funMap (L := ringUnaryLang[[M]]) (constSym mZero)
                (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                  (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) := by
            congr 1; exact Subsingleton.elim _ _
          have h2 : Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.zero)
                (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                  (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) =
              Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.zero)
                ((fun m => Structure.funMap (L := ringUnaryLang[[M]]) (constSym m) ![]) ∘ ![]) := by
            congr 1; exact Subsingleton.elim _ _
          exact h1.trans (hsat.symm.trans h2)
      | one =>
          have hsat := Theory.realize_sentence_of_mem (atomicDiag M) ⟨DiagItem.one, rfl⟩ (M := N)
          simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
          have hx : x = ![] := Subsingleton.elim _ _
          subst hx
          have h1 : Structure.funMap (L := ringUnaryLang[[M]]) (constSym mOne) ![] =
              Structure.funMap (L := ringUnaryLang[[M]]) (constSym mOne)
                (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                  (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) := by
            congr 1; exact Subsingleton.elim _ _
          have h2 : Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.one)
                (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                  (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) =
              Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.one)
                ((fun m => Structure.funMap (L := ringUnaryLang[[M]]) (constSym m) ![]) ∘ ![]) := by
            congr 1; exact Subsingleton.elim _ _
          exact h1.trans (hsat.symm.trans h2)
      | add =>
          have hsat := Theory.realize_sentence_of_mem (atomicDiag M)
            ⟨DiagItem.add (x 0) (x 1), rfl⟩ (M := N)
          simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
          have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
          conv_lhs => rw [hx]
          refine Eq.trans ?_ (hsat.symm.trans ?_)
          · congr 1; exact Subsingleton.elim _ _
          · change Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.add) _ =
              Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.add) _
            congr 1; ext i; fin_cases i <;>
              (dsimp; congr 1; exact Subsingleton.elim _ _)
      | mul =>
          have hsat := Theory.realize_sentence_of_mem (atomicDiag M)
            ⟨DiagItem.mul (x 0) (x 1), rfl⟩ (M := N)
          simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
          have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
          conv_lhs => rw [hx]
          refine Eq.trans ?_ (hsat.symm.trans ?_)
          · congr 1; exact Subsingleton.elim _ _
          · change Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.mul) _ =
              Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.mul) _
            congr 1; ext i; fin_cases i <;>
              (dsimp; congr 1; exact Subsingleton.elim _ _)
      | neg =>
          have hsat := Theory.realize_sentence_of_mem (atomicDiag M)
            ⟨DiagItem.neg (x 0), rfl⟩ (M := N)
          simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
          have hx : x = ![x 0] := by ext i; fin_cases i; rfl
          conv_lhs => rw [hx]
          refine Eq.trans ?_ (hsat.symm.trans ?_)
          · congr 1; exact Subsingleton.elim _ _
          · change Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.neg) _ =
              Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.neg) _
            congr 1; ext i; fin_cases i
            dsimp; congr 1; exact Subsingleton.elim _ _
      | f =>
          have hsat := Theory.realize_sentence_of_mem (atomicDiag M)
            ⟨DiagItem.exp (x 0), rfl⟩ (M := N)
          simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_bdEqual, cM, Term.realize_func] at hsat
          have hx : x = ![x 0] := by ext i; fin_cases i; rfl
          conv_lhs => rw [hx]
          refine Eq.trans ?_ (hsat.symm.trans ?_)
          · congr 1; exact Subsingleton.elim _ _
          · change Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.f) _ =
              Structure.funMap (L := ringUnaryLang[[M]]) (Sum.inl RingUnaryFunc.f) _
            congr 1; ext i; fin_cases i
            dsimp; congr 1; exact Subsingleton.elim _ _
    map_rel' := fun r => Empty.elim r }

/-- Elements of `M` mentioned in a `DiagItem M`. -/
def DiagItem.elements : DiagItem M → List M
  | .neq x y _ => [x, y]
  | .zero => [mZero]
  | .one => [mOne]
  | .add x y => [x, y, mAdd x y]
  | .mul x y => [x, y, mMul x y]
  | .neg x => [x, mNeg x]
  | .exp x => [x, mExp x]

/-- Lookup term for `m : M` over `fvar 0 .. fvar (k-1)` and `bvar 0 .. bvar (ws.length - 1)`. -/
noncomputable def lookupTerm {k : ℕ} (a : Fin k → M) (ws : List M) (m : M) : RETerm := by
  classical
  exact match (List.finRange k).find? (fun i => decide (a i = m)) with
    | some i => .fvar i.1
    | none =>
        match ws.idxOf? m with
        | some j => .bvar j
        | none => .zero

/-- Convert a `DiagItem M` into a quantifier-free `REForm` over `fvar 0 .. fvar (k-1)`
and `bvar 0 .. bvar (ws.length - 1)`. -/
noncomputable def DiagItem.toREForm {k : ℕ} (a : Fin k → M) (ws : List M) (d : DiagItem M) : REForm :=
  match d with
  | .neq x y _ => REForm.not (.eq (lookupTerm a ws x) (lookupTerm a ws y))
  | .zero => .eq .zero (lookupTerm a ws mZero)
  | .one => .eq .one (lookupTerm a ws mOne)
  | .add x y => .eq (.add (lookupTerm a ws x) (lookupTerm a ws y)) (lookupTerm a ws (mAdd x y))
  | .mul x y => .eq (.mul (lookupTerm a ws x) (lookupTerm a ws y)) (lookupTerm a ws (mMul x y))
  | .neg x => .eq (.neg (lookupTerm a ws x)) (lookupTerm a ws (mNeg x))
  | .exp x => .eq (.exp (lookupTerm a ws x)) (lookupTerm a ws (mExp x))

/-- Value of `m : M` in `N` assigned by `(fenvN, benvN)`. -/
noncomputable def lookupValN {k : ℕ} {N : Type} [ringUnaryLang.Structure N]
    (a : Fin k → M) (ws : List M) (fenvN : ℕ → N) (benvN : List N) (m : M) : N :=
  (lookupTerm a ws m).eval fenvN benvN

lemma diagItem_toREForm_props {k : ℕ} (a : Fin k → M) (ws : List M) (d : DiagItem M)
    (hcov : ∀ m ∈ d.elements, (∃ i : Fin k, a i = m) ∨ m ∈ ws) :
    let φ := d.toREForm a ws
    φ.isQF = true ∧ φ.lcAt ws.length = true ∧ φ.maxFVar ≤ k ∧
    (∀ (fenv : ℕ → M), (∀ i : Fin k, fenv i.1 = a i) → φ.eval fenv ws) ∧
    (∀ (N : Type) [Nonempty N] [ringUnaryLang.Structure N] (fenvN : ℕ → N) (benvN : List N),
      φ.eval fenvN benvN →
      letI : (constantsOn M).Structure N :=
        constantsOn.structure (lookupValN a ws fenvN benvN)
      N ⊨ d.toSentence) := by
  classical
  have hlookup_lc : ∀ m, (lookupTerm a ws m).lcAt ws.length = true := by
    intro m; dsimp only [lookupTerm]
    cases (List.finRange k).find? (fun i => decide (a i = m)) with
    | some _ => rfl
    | none =>
        cases hidx : ws.idxOf? m with
        | none => rfl
        | some j =>
            simp only [RETerm.lcAt, decide_eq_true_eq]
            exact (List.idxOf?_eq_some_iff.mp hidx).1
  have hlookup_fv : ∀ m, (lookupTerm a ws m).maxFVar ≤ k := by
    intro m; dsimp only [lookupTerm]
    cases hf : (List.finRange k).find? (fun i => decide (a i = m)) with
    | some i => dsimp only [RETerm.maxFVar]; omega
    | none =>
        cases ws.idxOf? m with
        | none => exact Nat.zero_le _
        | some _ => exact Nat.zero_le _
  have hlookup_evalM : ∀ (fenv : ℕ → M), (∀ i : Fin k, fenv i.1 = a i) →
      ∀ m, ((∃ i : Fin k, a i = m) ∨ m ∈ ws) → (lookupTerm a ws m).eval fenv ws = m := by
    intro fenv hfenv m hm
    dsimp only [lookupTerm]
    cases hf : (List.finRange k).find? (fun i => decide (a i = m)) with
    | some i =>
        have hpred := List.find?_some hf
        simp only [decide_eq_true_eq] at hpred
        simp [RETerm.eval, hfenv i, hpred]
    | none =>
        rcases hm with ⟨i, hi⟩ | hmem
        · exfalso
          have := List.find?_eq_none.mp hf i (List.mem_finRange i)
          simp [hi] at this
        · obtain ⟨j, hj⟩ : ∃ j, ws.idxOf? m = some j := by
            cases hq : ws.idxOf? m with
            | none => exfalso; exact (List.idxOf?_eq_none_iff.mp hq) hmem
            | some j => exact ⟨j, rfl⟩
          rw [hj]
          obtain ⟨hjl, hget, _⟩ := List.idxOf?_eq_some_iff.mp hj
          simp [RETerm.eval, List.getD_eq_getElem?_getD, hjl, hget]
  have hlookup_evalN : ∀ (N : Type) [ringUnaryLang.Structure N] (fenvN : ℕ → N) (benvN : List N) (m : M),
      letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
      (lookupTerm a ws m).eval fenvN benvN =
        Structure.funMap (L := ringUnaryLang[[M]]) (constSym m) ![] := by
    intro N _ fenvN benvN m
    let _ : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
    exact (withConstants_funMap_sumInr (L := ringUnaryLang) (α := M) (M := N)
      (a := m) (x := ![])).symm
  cases d with
  | neq x y hne =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.not, REForm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.not, REForm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval_not, REForm.eval]
        rw [hlookup_evalM fenv hfenv x (hcov x (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv y (hcov y (by simp [DiagItem.elements]))]
        exact hne
      · intro N _ _ fenvN benvN hev
        simp only [DiagItem.toREForm, REForm.eval_not, REForm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, cM, Term.realize_func]
        intro heq; apply hev
        rw [hlookup_evalN N fenvN benvN x, hlookup_evalN N fenvN benvN y]
        convert heq using 1 <;> (congr 1; exact Subsingleton.elim _ _)
  | zero =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.lcAt, RETerm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.maxFVar, RETerm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval]
        rw [hlookup_evalM fenv hfenv mZero (hcov mZero (by simp [DiagItem.elements]))]; rfl
      · intro N _ _ fenvN benvN hev
        letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_bdEqual, cM, Term.realize_func, withConstants_funMap_sumInl]
        rw [hlookup_evalN N fenvN benvN mZero] at hev
        have h1 : Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero
              (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) =
            Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero ![] := by
          congr 1; exact Subsingleton.elim _ _
        have h2 : Structure.funMap (L := ringUnaryLang[[M]]) (constSym mZero) ![] =
            Structure.funMap (L := ringUnaryLang[[M]]) (constSym mZero)
              (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) := by
          congr 1; exact Subsingleton.elim _ _
        exact h1.trans (hev.trans h2)
  | one =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.lcAt, RETerm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.maxFVar, RETerm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval]
        rw [hlookup_evalM fenv hfenv mOne (hcov mOne (by simp [DiagItem.elements]))]; rfl
      · intro N _ _ fenvN benvN hev
        letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_bdEqual, cM, Term.realize_func, withConstants_funMap_sumInl]
        rw [hlookup_evalN N fenvN benvN mOne] at hev
        have h1 : Structure.funMap (L := ringUnaryLang) RingUnaryFunc.one
              (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) =
            Structure.funMap (L := ringUnaryLang) RingUnaryFunc.one ![] := by
          congr 1; exact Subsingleton.elim _ _
        have h2 : Structure.funMap (L := ringUnaryLang[[M]]) (constSym mOne) ![] =
            Structure.funMap (L := ringUnaryLang[[M]]) (constSym mOne)
              (fun i : Fin 0 => Term.realize (L := ringUnaryLang[[M]]) (M := N)
                (Sum.elim (default : Empty → N) (default : Fin 0 → N)) (![] i)) := by
          congr 1; exact Subsingleton.elim _ _
        exact h1.trans (hev.trans h2)
  | add x y =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.lcAt, RETerm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.maxFVar, RETerm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval]
        rw [hlookup_evalM fenv hfenv x (hcov x (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv y (hcov y (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv (mAdd x y) (hcov (mAdd x y) (by simp [DiagItem.elements]))]; rfl
      · intro N _ _ fenvN benvN hev
        letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_bdEqual, cM, Term.realize_func, withConstants_funMap_sumInl]
        rw [hlookup_evalN N fenvN benvN x, hlookup_evalN N fenvN benvN y,
          hlookup_evalN N fenvN benvN (mAdd x y)] at hev
        refine Eq.trans ?_ (hev.trans ?_)
        · change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add _ =
            Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add _
          congr 1; ext i; fin_cases i <;> (dsimp; congr 1; exact Subsingleton.elim _ _)
        · congr 1; exact Subsingleton.elim _ _
  | mul x y =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.lcAt, RETerm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.maxFVar, RETerm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval]
        rw [hlookup_evalM fenv hfenv x (hcov x (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv y (hcov y (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv (mMul x y) (hcov (mMul x y) (by simp [DiagItem.elements]))]; rfl
      · intro N _ _ fenvN benvN hev
        letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_bdEqual, cM, Term.realize_func, withConstants_funMap_sumInl]
        rw [hlookup_evalN N fenvN benvN x, hlookup_evalN N fenvN benvN y,
          hlookup_evalN N fenvN benvN (mMul x y)] at hev
        refine Eq.trans ?_ (hev.trans ?_)
        · change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul _ =
            Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul _
          congr 1; ext i; fin_cases i <;> (dsimp; congr 1; exact Subsingleton.elim _ _)
        · congr 1; exact Subsingleton.elim _ _
  | neg x =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.lcAt, RETerm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.maxFVar, RETerm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval]
        rw [hlookup_evalM fenv hfenv x (hcov x (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv (mNeg x) (hcov (mNeg x) (by simp [DiagItem.elements]))]; rfl
      · intro N _ _ fenvN benvN hev
        letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_bdEqual, cM, Term.realize_func, withConstants_funMap_sumInl]
        rw [hlookup_evalN N fenvN benvN x, hlookup_evalN N fenvN benvN (mNeg x)] at hev
        refine Eq.trans ?_ (hev.trans ?_)
        · change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg _ =
            Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg _
          congr 1; ext i; fin_cases i; dsimp; congr 1; exact Subsingleton.elim _ _
        · congr 1; exact Subsingleton.elim _ _
  | exp x =>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [DiagItem.toREForm, REForm.lcAt, RETerm.lcAt, hlookup_lc]
      · simp [DiagItem.toREForm, REForm.maxFVar, RETerm.maxFVar, hlookup_fv]
      · intro fenv hfenv
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval]
        rw [hlookup_evalM fenv hfenv x (hcov x (by simp [DiagItem.elements])),
          hlookup_evalM fenv hfenv (mExp x) (hcov (mExp x) (by simp [DiagItem.elements]))]; rfl
      · intro N _ _ fenvN benvN hev
        letI : (constantsOn M).Structure N := constantsOn.structure (lookupValN a ws fenvN benvN)
        simp only [DiagItem.toREForm, REForm.eval, RETerm.eval] at hev
        simp only [DiagItem.toSentence, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_bdEqual, cM, Term.realize_func, withConstants_funMap_sumInl]
        rw [hlookup_evalN N fenvN benvN x, hlookup_evalN N fenvN benvN (mExp x)] at hev
        refine Eq.trans ?_ (hev.trans ?_)
        · change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f _ =
            Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f _
          congr 1; ext i; fin_cases i; dsimp; congr 1; exact Subsingleton.elim _ _
        · congr 1; exact Subsingleton.elim _ _

end AtomicDiagram

/-! ## Section 5: Core Compactness Lemma (`robinson_neg_existential`) -/

/-- Translate an `L[[Fin k]]`-sentence along a map `a : Fin k → M` to an `L[[M]]`-sentence. -/
def lhomFinToM {k : ℕ} {M : Type} (a : Fin k → M) :
    ringUnaryLang[[Fin k]] →ᴸ ringUnaryLang[[M]] where
  onFunction {n} f := match n, f with
    | _, Sum.inl g => Sum.inl g
    | 0, Sum.inr i => Sum.inr (a i)
  onRelation {_} r := r.elim Empty.elim Empty.elim

lemma realize_lhomFinToM_sentence {k : ℕ} {M N : Type}
    [ringUnaryLang[[M]].Structure N] (a : Fin k → M) (φ : REForm)
    (hlc : φ.lcAt 0 = true) (hfv : φ.maxFVar ≤ k)
    (fenvN : ℕ → N)
    (hfenvN : ∀ i : Fin k, fenvN i.1 = Structure.funMap (L := ringUnaryLang[[M]]) (constSym (a i)) ![]) :
    letI : ringUnaryLang.Structure N := (ringUnaryLang.lhomWithConstants M).reduct N
    (N ⊨ (lhomFinToM a).onSentence (φ.toLSentence k)) ↔ φ.eval fenvN [] := by
  let _ : ringUnaryLang.Structure N := (ringUnaryLang.lhomWithConstants M).reduct N
  let strK : ringUnaryLang[[Fin k]].Structure N := (lhomFinToM a).reduct N
  have h1 : (N ⊨ (lhomFinToM a).onSentence (φ.toLSentence k)) ↔
      @Sentence.Realize _ N strK (φ.toLSentence k) := by
    have : @LHom.IsExpansionOn _ _ (lhomFinToM a) N strK _ :=
      { map_onFunction := fun _ _ => rfl
        map_onRelation := fun r => r.elim Empty.elim Empty.elim }
    exact @LHom.realize_onSentence _ _ N strK _ (lhomFinToM a) this (φ.toLSentence k)
  rw [h1]
  have hreduct : @LHom.reduct _ _ (ringUnaryLang.lhomWithConstants (Fin k)) N strK =
      (ringUnaryLang.lhomWithConstants M).reduct N := by
    ext n fn x
    · rfl
    · exact Empty.elim fn
  have h2 := @realize_toLSentence_any N k strK fenvN hfenvN φ hlc hfv
  rwa [hreduct] at h2

/-- Conjunction of a list of `REForm`s. -/
def conjREForm : List REForm → REForm
  | [] => REForm.top
  | φ :: tl => REForm.and φ (conjREForm tl)

lemma conjREForm_props (L : List REForm) {m k : ℕ}
    (hL : ∀ φ ∈ L, φ.isQF = true ∧ φ.lcAt m = true ∧ φ.maxFVar ≤ k) :
    (conjREForm L).isQF = true ∧ (conjREForm L).lcAt m = true ∧ (conjREForm L).maxFVar ≤ k ∧
    ∀ (M : Type*) [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M),
      (conjREForm L).eval fenv benv ↔ ∀ φ ∈ L, φ.eval fenv benv := by
  induction L with
  | nil =>
      refine ⟨rfl, rfl, Nat.zero_le _, fun M _ fenv benv => ?_⟩
      simp [conjREForm, REForm.top, REForm.eval]
  | cons φ tl ih =>
      obtain ⟨hqf1, hlc1, hfv1⟩ := hL φ (List.mem_cons_self ..)
      obtain ⟨hqf2, hlc2, hfv2, hev2⟩ := ih (fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ))
      refine ⟨?_, ?_, ?_, fun M _ fenv benv => ?_⟩
      · simp [conjREForm, REForm.and, REForm.not, REForm.isQF, hqf1, hqf2]
      · simp [conjREForm, REForm.and, REForm.not, REForm.lcAt, hlc1, hlc2]
      · simp [conjREForm, REForm.and, REForm.not, REForm.maxFVar, hfv1, hfv2]
      · simp [conjREForm, REForm.eval_and, hev2 M fenv benv]

/-- **Robinson's Negation Lemma**: under `IsExistentiallyClosed ax`, the negation of any
existential `REForm` is equivalent modulo `ax` to an existential `REForm`. -/
theorem robinson_neg_existential {ax : ℕ → Option REForm}
    (hax_closed : ∀ idx ψ, ax idx = some ψ → ψ.lcAt 0 = true ∧ ψ.maxFVar = 0)
    (hec : IsExistentiallyClosed ax)
    {k n : ℕ} (ψ : REForm) (hqf : ψ.isQF = true) (hlc : ψ.lcAt n = true) (hfv : ψ.maxFVar ≤ k) :
    ∃ (m : ℕ) (χ : REForm), χ.isQF = true ∧ χ.lcAt m = true ∧ χ.maxFVar ≤ k ∧
      ∀ (M : Type) [Nonempty M] [ringUnaryLang.Structure M], ModelsAx ax M →
        ∀ (fenv : ℕ → M),
          (REForm.exN m χ).eval fenv [] ↔ ¬ (REForm.exN n ψ).eval fenv [] := by
  classical
  let SigmaSet : Set (Σ m : ℕ, REForm) :=
    { p | p.2.isQF = true ∧ p.2.lcAt p.1 = true ∧ p.2.maxFVar ≤ k ∧
          ∀ (M : Type) [Nonempty M] [ringUnaryLang.Structure M], ModelsAx ax M →
            ∀ (fenv : ℕ → M), (REForm.exN p.1 p.2).eval fenv [] → ¬ (REForm.exN n ψ).eval fenv [] }
  let T_ax_k : (ringUnaryLang[[Fin k]]).Theory :=
    (ringUnaryLang.lhomWithConstants (Fin k)).onTheory (axTheory ax)
  let s_neg : (ringUnaryLang[[Fin k]]).Sentence := ((REForm.exN n ψ).toLSentence k).not
  let T_Sigma : (ringUnaryLang[[Fin k]]).Theory :=
    { s | ∃ p ∈ SigmaSet, s = ((REForm.exN p.1 p.2).toLSentence k).not }
  let T₁ : (ringUnaryLang[[Fin k]]).Theory := T_ax_k ∪ {s_neg} ∪ T_Sigma
  have hψ_lc0 : (REForm.exN n ψ).lcAt 0 = true :=
    REForm.lcAt_exN n 0 ψ (by simpa using hlc)
  have hψ_fv : (REForm.exN n ψ).maxFVar ≤ k := by rw [REForm.maxFVar_exN]; exact hfv
  -- Claim 1: T₁ is unsatisfiable!
  have hT₁_unsat : ¬ T₁.IsSatisfiable := by
    rintro ⟨M⟩
    letI : ringUnaryLang.Structure M := (ringUnaryLang.lhomWithConstants (Fin k)).reduct M
    let a : Fin k → M := fun i => Structure.funMap (L := ringUnaryLang[[Fin k]]) (constSym i) ![]
    let fenvM : ℕ → M := fun j => if h : j < k then a ⟨j, h⟩ else Classical.arbitrary M
    have hfenvM : ∀ i : Fin k, fenvM i.1 = a i := fun i => by simp [fenvM, i.2]
    have hM_ax : ModelsAx ax M := by
      have hM_th : M ⊨ axTheory ax := by
        refine ⟨fun s hs => ?_⟩
        have hmem : (ringUnaryLang.lhomWithConstants (Fin k)).onSentence s ∈ T₁ :=
          Or.inl (Or.inl ⟨s, hs, rfl⟩)
        have hsat := Theory.realize_sentence_of_mem T₁ hmem (M := M)
        have hexp : (ringUnaryLang.lhomWithConstants (Fin k)).IsExpansionOn M :=
          { map_onFunction := fun _ _ => rfl
            map_onRelation := fun r => Empty.elim r }
        exact (@LHom.realize_onSentence _ _ M _ _ (ringUnaryLang.lhomWithConstants (Fin k)) hexp s).mp hsat
      exact (models_axTheory_iff hax_closed M).mp hM_th
    have hM_not_ex : ¬ (REForm.exN n ψ).eval fenvM [] := by
      have hmem : s_neg ∈ T₁ := Or.inl (Or.inr rfl)
      have hsat := Theory.realize_sentence_of_mem T₁ hmem (M := M)
      simp only [s_neg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not] at hsat
      intro hex
      exact hsat ((realize_toLSentence_any fenvM hfenvM (REForm.exN n ψ) hψ_lc0 hψ_fv).mpr hex)
    -- Now consider T₂ in `ringUnaryLang[[M]]`: `ax ∪ atomicDiag M ∪ { (exN n ψ)(a) }`
    let T_ax_M : (ringUnaryLang[[M]]).Theory :=
      (ringUnaryLang.lhomWithConstants M).onTheory (axTheory ax)
    let s_pos : (ringUnaryLang[[M]]).Sentence :=
      (lhomFinToM a).onSentence ((REForm.exN n ψ).toLSentence k)
    let T₂ : (ringUnaryLang[[M]]).Theory := T_ax_M ∪ atomicDiag M ∪ {s_pos}
    have hT₂_unsat : ¬ T₂.IsSatisfiable := by
      rintro ⟨N⟩
      letI : ringUnaryLang.Structure N := (ringUnaryLang.lhomWithConstants M).reduct N
      have hN_ax : ModelsAx ax N := by
        have hN_th : N ⊨ axTheory ax := by
          refine ⟨fun s hs => ?_⟩
          have hmem : (ringUnaryLang.lhomWithConstants M).onSentence s ∈ T₂ :=
            Or.inl (Or.inl ⟨s, hs, rfl⟩)
          have hsat := Theory.realize_sentence_of_mem T₂ hmem (M := N)
          have hexp : (ringUnaryLang.lhomWithConstants M).IsExpansionOn N :=
            { map_onFunction := fun _ _ => rfl
              map_onRelation := fun r => Empty.elim r }
          exact (@LHom.realize_onSentence _ _ N _ _ (ringUnaryLang.lhomWithConstants M) hexp s).mp hsat
        exact (models_axTheory_iff hax_closed N).mp hN_th
      haveI hN_diag : N ⊨ atomicDiag M :=
        ⟨fun s hs => Theory.realize_sentence_of_mem T₂ (Or.inl (Or.inr hs)) (M := N)⟩
      let ι : M ↪[ringUnaryLang] N := embeddingOfAtomicDiag N
      have hN_pos : N ⊨ s_pos := Theory.realize_sentence_of_mem T₂ (Or.inr rfl) (M := N)
      have hN_ex : (REForm.exN n ψ).eval (ι ∘ fenvM) [] := by
        have hfa : ∀ i : Fin k, (ι ∘ fenvM) i.1 =
            Structure.funMap (L := ringUnaryLang[[M]]) (constSym (a i)) ![] := by
          intro i; change ι (fenvM i.1) = _; rw [hfenvM i]; rfl
        exact (realize_lhomFinToM_sentence a (REForm.exN n ψ) hψ_lc0 hψ_fv (ι ∘ fenvM) hfa).mp hN_pos
      exact hM_not_ex (hec M N hM_ax hN_ax ι n ψ hqf hlc fenvM hN_ex)
    -- By compactness, some finite subset `F ⊆ T₂` is unsatisfiable!
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hT₂_unsat
    simp only [Theory.IsFinitelySatisfiable] at hT₂_unsat
    push Not at hT₂_unsat
    obtain ⟨F, hF_sub, hF_unsat⟩ := hT₂_unsat
    -- Extract the finite list of `DiagItem M` witnesses for sentences in `F ∩ atomicDiag M`:
    let F_diag : List (DiagItem M) :=
      F.toList.filterMap (fun s => if h : ∃ d : DiagItem M, d.toSentence = s then some h.choose else none)
    let ws : List M := F_diag.flatMap (fun d => d.elements)
    let eqForms : List REForm :=
      (List.finRange k).flatMap fun i =>
        (List.finRange k).filterMap fun j =>
          if a j = a i then some (.eq (.fvar j.1) (.fvar i.1)) else none
    let reForms : List REForm :=
      eqForms ++ F_diag.map (fun d => d.toREForm a ws)
    let χ := conjREForm reForms
    have hreForms : ∀ φ ∈ reForms, φ.isQF = true ∧ φ.lcAt ws.length = true ∧ φ.maxFVar ≤ k := by
      intro φ hφ
      rcases List.mem_append.mp hφ with h1 | h2
      · simp only [eqForms, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at h1
        obtain ⟨i, j, hj⟩ := h1
        split_ifs at hj with heq
        · injection hj with hφeq; subst hφeq
          exact ⟨rfl, rfl, by dsimp [REForm.maxFVar, RETerm.maxFVar]; omega⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2
        have hcov : ∀ m ∈ d.elements, (∃ i : Fin k, a i = m) ∨ m ∈ ws := fun m hm =>
          Or.inr (List.mem_flatMap.mpr ⟨d, hd, hm⟩)
        have hpr := diagItem_toREForm_props a ws d hcov
        exact ⟨hpr.1, hpr.2.1, hpr.2.2.1⟩
    obtain ⟨hχ_qf, hχ_lc, hχ_fv, hχ_eval⟩ := conjREForm_props reForms hreForms
    -- Show `⟨ws.length, χ⟩ ∈ SigmaSet`:
    have hmem_Sigma : (⟨ws.length, χ⟩ : Σ m : ℕ, REForm) ∈ SigmaSet := by
      refine ⟨hχ_qf, hχ_lc, hχ_fv, fun N _ _ hN_ax fenvN hexχ hexψ => ?_⟩
      rw [REForm.eval_exN] at hexχ
      obtain ⟨xs, hxs⟩ := hexχ
      rw [List.append_nil] at hxs
      have hxs_all : ∀ φ ∈ reForms, φ.eval fenvN (List.ofFn xs) := (hχ_eval N fenvN _).mp hxs
      letI : (constantsOn M).Structure N :=
        constantsOn.structure (lookupValN a ws fenvN (List.ofFn xs))
      have hN_models_F : N ⊨ (F : (ringUnaryLang[[M]]).Theory) := by
        refine ⟨fun s hs => ?_⟩
        have hsT₂ := hF_sub hs
        rcases hsT₂ with (hs_ax | hs_diag) | hs_pos
        · obtain ⟨s0, hs0, rfl⟩ := hs_ax
          have hN_th := (models_axTheory_iff hax_closed N).mpr hN_ax
          have hsat := Theory.realize_sentence_of_mem (axTheory ax) hs0 (M := N)
          exact (@LHom.realize_onSentence _ _ N _ _ (ringUnaryLang.lhomWithConstants M) inferInstance s0).mpr hsat
        · have hs_ex : ∃ d : DiagItem M, d.toSentence = s := hs_diag
          have hd_mem : hs_ex.choose ∈ F_diag := by
            simp only [F_diag, List.mem_filterMap]
            exact ⟨s, Finset.mem_toList.mpr hs, by simp [hs_ex]⟩
          have hcov : ∀ m ∈ hs_ex.choose.elements, (∃ i : Fin k, a i = m) ∨ m ∈ ws :=
            fun m hm => Or.inr (List.mem_flatMap.mpr ⟨hs_ex.choose, hd_mem, hm⟩)
          have hpr := diagItem_toREForm_props a ws hs_ex.choose hcov
          have hev_p : (hs_ex.choose.toREForm a ws).eval fenvN (List.ofFn xs) :=
            hxs_all _ (List.mem_append_right _ (List.mem_map.mpr ⟨hs_ex.choose, hd_mem, rfl⟩))
          rw [← hs_ex.choose_spec]
          exact hpr.2.2.2.2 N fenvN (List.ofFn xs) hev_p
        · rw [Set.mem_singleton_iff] at hs_pos; subst hs_pos
          have hfenv_eq : ∀ i : Fin k,
              fenvN i.1 = Structure.funMap (L := ringUnaryLang[[M]]) (constSym (a i)) ![] := by
            intro i
            rw [withConstants_funMap_sumInr]
            change fenvN i.1 = lookupValN a ws fenvN (List.ofFn xs) (a i)
            simp only [lookupValN, lookupTerm]
            cases hf : (List.finRange k).find? (fun j => decide (a j = a i)) with
            | none =>
                exfalso
                have := List.find?_eq_none.mp hf i (List.mem_finRange i)
                simp at this
            | some j =>
                have hpred := List.find?_some hf
                simp only [decide_eq_true_eq] at hpred
                have hmem_eq : REForm.eq (.fvar j.1) (.fvar i.1) ∈ eqForms := by
                  simp only [eqForms, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
                  exact ⟨i, j, by simp [hpred]⟩
                have hev_eq := hxs_all _ (List.mem_append_left _ hmem_eq)
                exact hev_eq.symm
          exact (realize_lhomFinToM_sentence a (REForm.exN n ψ) hψ_lc0 hψ_fv fenvN hfenv_eq).mpr hexψ
      exact hF_unsat (Theory.Model.isSatisfiable N)
    -- Yet `M` satisfies `exN ws.length χ` at `fenvM`, contradicting `T_Sigma ⊆ T₁`!
    have hM_χ : (REForm.exN ws.length χ).eval fenvM [] := by
      rw [REForm.eval_exN]
      refine ⟨fun i : Fin ws.length => ws[i.1], ?_⟩
      rw [List.append_nil, List.ofFn_getElem]
      rw [hχ_eval M fenvM ws]
      intro φ hφ
      rcases List.mem_append.mp hφ with h1 | h2
      · simp only [eqForms, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at h1
        obtain ⟨i, j, hj⟩ := h1
        split_ifs at hj with heq
        · injection hj with hφeq; subst hφeq
          simp only [REForm.eval, RETerm.eval, hfenvM, heq]
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2
        have hcov : ∀ m ∈ d.elements, (∃ i : Fin k, a i = m) ∨ m ∈ ws :=
          fun m hm => Or.inr (List.mem_flatMap.mpr ⟨d, hd, hm⟩)
        exact (diagItem_toREForm_props a ws d hcov).2.2.2.1 fenvM hfenvM
    have hmem_T₁ : ((REForm.exN ws.length χ).toLSentence k).not ∈ T₁ :=
      Or.inr ⟨⟨ws.length, χ⟩, hmem_Sigma, rfl⟩
    have hsat := Theory.realize_sentence_of_mem T₁ hmem_T₁ (M := M)
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not] at hsat
    have hχ_lc0 : (REForm.exN ws.length χ).lcAt 0 = true :=
      REForm.lcAt_exN ws.length 0 χ (by simpa using hχ_lc)
    exact hsat ((realize_toLSentence_any fenvM hfenvM (REForm.exN ws.length χ)
      hχ_lc0 (by rw [REForm.maxFVar_exN]; exact hχ_fv)).mpr hM_χ)
  -- Claim 2: By compactness on T₁, finitely many `p ∈ SigmaSet` cover `¬ (exN n ψ)`!
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hT₁_unsat
  simp only [Theory.IsFinitelySatisfiable] at hT₁_unsat
  push Not at hT₁_unsat
  obtain ⟨F₁, hF₁_sub, hF₁_unsat⟩ := hT₁_unsat
  let ps : List (Σ m : ℕ, REForm) :=
    F₁.toList.filterMap (fun s =>
      if h : ∃ p ∈ SigmaSet, s = ((REForm.exN p.1 p.2).toLSentence k).not then some h.choose else none)
  have hps_mem : ∀ p ∈ ps, p ∈ SigmaSet := by
    intro p hp
    simp only [ps, List.mem_filterMap] at hp
    obtain ⟨s, _, hs⟩ := hp
    split_ifs at hs with h
    · injection hs with hpeq; subst hpeq; exact h.choose_spec.1
  obtain ⟨m, χ, hqfχ, hlcχ, hfvχ, hevχ⟩ :=
    REForm.exists_disj_exN ps (fun p hp =>
      let hp' := hps_mem p hp; ⟨hp'.1, hp'.2.1, hp'.2.2.1⟩)
  refine ⟨m, χ, hqfχ, hlcχ, hfvχ, fun M _ _ hM_ax fenv => ?_⟩
  rw [hevχ M fenv]
  constructor
  · rintro ⟨p, hp, hpeval⟩
    exact (hps_mem p hp).2.2.2 M hM_ax fenv hpeval
  · intro hnotψ
    by_contra hnone
    push Not at hnone
    letI : (constantsOn (Fin k)).Structure M := constantsOn.structure (fun i : Fin k => fenv i.1)
    have hfenv_eq : ∀ i : Fin k,
        fenv i.1 = Structure.funMap (L := ringUnaryLang[[Fin k]]) (constSym i) ![] :=
      fun i => (withConstants_funMap_sumInr (L := ringUnaryLang) (α := Fin k) (M := M)
        (a := i) (x := ![])).symm
    have hM_F₁ : M ⊨ (F₁ : (ringUnaryLang[[Fin k]]).Theory) := by
      refine ⟨fun s hs => ?_⟩
      have hsT₁ := hF₁_sub hs
      rcases hsT₁ with (hs_ax | hs_neg) | hs_Sigma
      · obtain ⟨s0, hs0, rfl⟩ := hs_ax
        have hM_th := (models_axTheory_iff hax_closed M).mpr hM_ax
        have hsat := Theory.realize_sentence_of_mem (axTheory ax) hs0 (M := M)
        exact (@LHom.realize_onSentence _ _ M _ _ (ringUnaryLang.lhomWithConstants (Fin k))
          inferInstance s0).mpr hsat
      · rw [Set.mem_singleton_iff] at hs_neg; subst hs_neg
        simp only [s_neg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not]
        intro hex
        exact hnotψ ((realize_toLSentence_any fenv hfenv_eq (REForm.exN n ψ) hψ_lc0 hψ_fv).mp hex)
      · have hex_s : ∃ p ∈ SigmaSet, s = ((REForm.exN p.1 p.2).toLSentence k).not := hs_Sigma
        have hp_in : hex_s.choose ∈ ps := by
          simp only [ps, List.mem_filterMap]
          exact ⟨s, Finset.mem_toList.mpr hs, by simp [hex_s]⟩
        have hs_eq : s = ((REForm.exN hex_s.choose.1 hex_s.choose.2).toLSentence k).not :=
          hex_s.choose_spec.2
        rw [hs_eq]
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not]
        intro hex
        have hp_s := hex_s.choose_spec.1
        have hp_lc0 : (REForm.exN hex_s.choose.1 hex_s.choose.2).lcAt 0 = true :=
          REForm.lcAt_exN _ 0 _ (by simpa using hp_s.2.1)
        exact hnone hex_s.choose hp_in
          ((realize_toLSentence_any fenv hfenv_eq (REForm.exN hex_s.choose.1 hex_s.choose.2)
            hp_lc0 (by rw [REForm.maxFVar_exN]; exact hp_s.2.2.1)).mp hex)
    exact hF₁_unsat (Theory.Model.isSatisfiable M)

/-! ## Section 6: Full Model Completeness & Completeness Corollary -/

/-- **Robinson's Model Completeness Test**: if `IsExistentiallyClosed ax`, then every locally closed
`REForm` is equivalent modulo `ax` to an existential `REForm` with no new free variables. -/
theorem robinson_modelComplete {ax : ℕ → Option REForm}
    (hax_closed : ∀ idx ψ, ax idx = some ψ → ψ.lcAt 0 = true ∧ ψ.maxFVar = 0)
    (hec : IsExistentiallyClosed ax) :
    ∀ (sz : ℕ) (φ : REForm), φ.size ≤ sz → φ.lcAt 0 = true →
      ∃ (m : ℕ) (χ : REForm), χ.isQF = true ∧ χ.lcAt m = true ∧ χ.maxFVar ≤ φ.maxFVar ∧
        ∀ (M : Type) [Nonempty M] [ringUnaryLang.Structure M], ModelsAx ax M →
          ∀ (fenv : ℕ → M), φ.eval fenv [] ↔ (REForm.exN m χ).eval fenv [] := by
  intro sz
  induction sz with
  | zero => intro φ hsz; cases φ <;> simp [REForm.size] at hsz
  | succ s ih =>
      intro φ hsz hlc
      cases φ with
      | bot =>
          exact ⟨0, .bot, rfl, rfl, le_rfl, fun _ _ _ _ _ => Iff.rfl⟩
      | eq t₁ t₂ =>
          exact ⟨0, .eq t₁ t₂, rfl, hlc, le_rfl, fun _ _ _ _ _ => Iff.rfl⟩
      | imp φ₁ φ₂ =>
          simp only [REForm.size] at hsz
          simp only [REForm.lcAt, Bool.and_eq_true] at hlc
          obtain ⟨m₁, χ₁, hqf₁, hlc₁, hfv₁, hev₁⟩ := ih φ₁ (by omega) hlc.1
          obtain ⟨m₂, χ₂, hqf₂, hlc₂, hfv₂, hev₂⟩ := ih φ₂ (by omega) hlc.2
          obtain ⟨m₁', χ₁', hqf₁', hlc₁', hfv₁', hev₁'⟩ :=
            robinson_neg_existential hax_closed hec χ₁ hqf₁ hlc₁
              (le_trans hfv₁ (le_max_left _ _))
          obtain ⟨m, χ, hqf, hlcχ, hfvχ, hevχ⟩ :=
            REForm.exists_or_exN χ₁' χ₂ hqf₁' hlc₁' hfv₁' hqf₂ hlc₂
              (le_trans hfv₂ (le_max_right _ _))
          refine ⟨m, χ, hqf, hlcχ, hfvχ, fun M _ _ hM fenv => ?_⟩
          rw [hevχ M fenv, hev₁' M hM fenv, ← hev₁ M hM fenv, ← hev₂ M hM fenv]
          simp only [REForm.eval]
          tauto
      | all ψ =>
          simp only [REForm.size] at hsz
          simp only [REForm.lcAt] at hlc
          let c := ψ.maxFVar
          let ψ' := ψ.openAt 0 (.fvar c)
          have hsz' : ψ'.size ≤ s := by rw [REForm.size_openAt]; omega
          have hlc' : ψ'.lcAt 0 = true := REForm.lcAt_openAt rfl ψ 0 hlc
          have hfv' : ψ'.maxFVar ≤ c + 1 := by
            have h1 := REForm.maxFVar_openAt_le (k := 0) (u := .fvar c) ψ
            dsimp only [RETerm.maxFVar] at h1
            exact le_trans h1 (max_le (Nat.le_succ c) le_rfl)
          obtain ⟨m₁, χ₁, hqf₁, hlc₁, hfv₁, hev₁⟩ := ih ψ' hsz' hlc'
          obtain ⟨m₂, χ₂, hqf₂, hlc₂, hfv₂, hev₂⟩ :=
            robinson_neg_existential hax_closed hec χ₁ hqf₁ hlc₁ (le_trans hfv₁ hfv')
          let χ₂' := χ₂.closeAt m₂ c
          have hqf₂' : χ₂'.isQF = true := REForm.isQF_closeAt m₂ c χ₂ hqf₂
          have hlc₂' : χ₂'.lcAt (m₂ + 1) = true :=
            REForm.lcAt_closeAt (Nat.lt_succ_self m₂) χ₂ hqf₂
              (REForm.lcAt_mono_qf (Nat.le_succ m₂) χ₂ hqf₂ hlc₂)
          have hfv₂' : χ₂'.maxFVar ≤ c := REForm.maxFVar_closeAt_le χ₂ hfv₂
          obtain ⟨m₃, χ₃, hqf₃, hlc₃, hfv₃, hev₃⟩ :=
            robinson_neg_existential hax_closed hec χ₂' hqf₂' hlc₂' hfv₂'
          refine ⟨m₃, χ₃, hqf₃, hlc₃, hfv₃, fun M _ _ hM fenv => ?_⟩
          rw [hev₃ M hM fenv]
          have hex_iff : (REForm.exN (m₂ + 1) χ₂').eval fenv [] ↔ ∃ x : M, ¬ ψ.eval fenv [x] := by
            rw [REForm.eval_exN]
            constructor
            · rintro ⟨ys, hys⟩
              rw [List.append_nil] at hys
              let xs : Fin m₂ → M := fun i => ys (Fin.castSucc i)
              let x : M := ys (Fin.last m₂)
              have hlist : List.ofFn ys = List.ofFn xs ++ [x] := by
                rw [List.ofFn_succ', List.concat_eq_append]
              rw [hlist] at hys
              have hlen : (List.ofFn xs).length = m₂ := List.length_ofFn
              have hcl := (REForm.eval_closeAt_qf fenv (List.ofFn xs) c x χ₂ hqf₂
                (by simpa [hlen] using hlc₂)).mp (by simpa [hlen] using hys)
              have hnotψ' : ¬ ψ'.eval (fun j => if j = c then x else fenv j) [] := by
                rw [hev₁ M hM (fun j => if j = c then x else fenv j),
                  ← hev₂ M hM (fun j => if j = c then x else fenv j), REForm.eval_exN]
                exact ⟨xs, by simpa using hcl⟩
              refine ⟨x, fun hψx => hnotψ' ?_⟩
              have hopen := REForm.eval_openAt (M := M) (fenv := fun j => if j = c then x else fenv j)
                (u := .fvar c) rfl ψ []
              change (ψ.openAt ([] : List M).length (.fvar c)).eval
                (fun j => if j = c then x else fenv j) []
              rw [hopen]
              simp only [RETerm.eval, ite_true, List.nil_append]
              rw [REForm.eval_congr_fvar ψ (fenv₁ := fun j => if j = c then x else fenv j) (fenv₂ := fenv)]
              · exact hψx
              · intro j hj
                have hne : j ≠ c := by
                  intro heq; subst heq
                  have := REForm.hasFVar_eq_false_of_maxFVar_le ψ (le_refl c)
                  rw [this] at hj; exact Bool.noConfusion hj
                simp [hne]
            · rintro ⟨x, hnotψx⟩
              have hnotψ' : ¬ ψ'.eval (fun j => if j = c then x else fenv j) [] := by
                intro h
                apply hnotψx
                have hopen := REForm.eval_openAt (M := M) (fenv := fun j => if j = c then x else fenv j)
                  (u := .fvar c) rfl ψ []
                have h1 := hopen.mp h
                simp only [RETerm.eval, ite_true, List.nil_append] at h1
                rw [REForm.eval_congr_fvar ψ (fenv₁ := fun j => if j = c then x else fenv j) (fenv₂ := fenv)] at h1
                · exact h1
                · intro j hj
                  have hne : j ≠ c := by
                    intro heq; subst heq
                    have := REForm.hasFVar_eq_false_of_maxFVar_le ψ (le_refl c)
                    rw [this] at hj; exact Bool.noConfusion hj
                  simp [hne]
              have hexχ₂ : (REForm.exN m₂ χ₂).eval (fun j => if j = c then x else fenv j) [] := by
                rw [hev₂ M hM, ← hev₁ M hM]; exact hnotψ'
              rw [REForm.eval_exN] at hexχ₂
              obtain ⟨xs, hxs⟩ := hexχ₂
              rw [List.append_nil] at hxs
              let ys : Fin (m₂ + 1) → M := Fin.snoc xs x
              refine ⟨ys, ?_⟩
              rw [List.append_nil]
              have hlist : List.ofFn ys = List.ofFn xs ++ [x] := by
                rw [List.ofFn_succ']
                simp [ys]
              rw [hlist]
              have hlen : (List.ofFn xs).length = m₂ := List.length_ofFn
              simpa [hlen] using (REForm.eval_closeAt_qf fenv (List.ofFn xs) c x χ₂ hqf₂
                (by simpa [hlen] using hlc₂)).mpr hxs
          rw [hex_iff]
          simp only [REForm.eval]
          push Not
          rfl

/-- **Main Completeness Corollary**: if `ax` extends `mwAxioms`, is sound in `(ℝ, Real.exp)`, and
satisfies `IsExistentiallyClosed ax`, then assuming `RealSchanuelProp`, every sentence true in
`(ℝ, Real.exp)` is provable from `ax` in `SeqProof`. -/
theorem complete_of_existentiallyClosed {ax : ℕ → Option REForm}
    (hax_closed : ∀ idx ψ, ax idx = some ψ → ψ.lcAt 0 = true ∧ ψ.maxFVar = 0)
    (hax_ext : ∀ idx ψ, mwAxioms idx = some ψ → ∃ idx', ax idx' = some ψ)
    (hax_sound : letI := ringUnaryStructure ℝ Real.exp; ModelsAx ax ℝ)
    (hec : IsExistentiallyClosed ax)
    (hSchanuel : RealSchanuelProp)
    (φ : REForm) (hlc : φ.lcAt 0 = true) (hfv : φ.maxFVar = 0)
    (hreal : letI := ringUnaryStructure ℝ Real.exp; φ.eval (fun _ => (0 : ℝ)) []) :
    Provable ax [] [φ] := by
  let _ := ringUnaryStructure ℝ Real.exp
  obtain ⟨m, χ, hqf, hlcχ, hfvχ, hev⟩ := robinson_modelComplete hax_closed hec φ.size φ le_rfl hlc
  have hfvχ0 : χ.maxFVar = 0 := Nat.eq_zero_of_le_zero (le_trans hfvχ (le_of_eq hfv))
  have hrealχ : (REForm.exN m χ).eval (fun _ => (0 : ℝ)) [] :=
    (hev ℝ hax_sound (fun _ => 0)).mp hreal
  apply SeqProof.complete (fun idx ψ hψ => (hax_closed idx ψ hψ).1) φ hlc
  intro M _ _ fenv hM_ax_fenv
  have hM_ax : ModelsAx ax M := by
    intro idx ψ hψ fenv'
    rw [REForm.eval_congr_fvar ψ (fenv₁ := fenv') (fenv₂ := fenv)]
    · exact hM_ax_fenv idx ψ hψ
    · intro c hc
      exfalso
      have h0 := (hax_closed idx ψ hψ).2
      rw [REForm.hasFVar_eq_false_of_maxFVar_le ψ (by omega)] at hc
      exact Bool.noConfusion hc
  have hM_mw : ModelsMW M := by
    intro idx ψ hψ fenv'
    obtain ⟨idx', hidx'⟩ := hax_ext idx ψ hψ
    exact hM_ax idx' ψ hidx' fenv'
  have hMχ := schanuel_existential_complete hSchanuel χ hqf hlcχ hfvχ0 hrealχ M hM_mw fenv
  exact (hev M hM_ax fenv).mpr hMχ

end FODecide.RealExp
