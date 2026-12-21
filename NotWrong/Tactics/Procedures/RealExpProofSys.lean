module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Nat.Pairing
public import EvenWrong.Tactics.Languages

@[expose] public section

set_option maxHeartbeats 800000

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ## Section 1: Concrete Computable Locally-Nameless Syntax for `ringUnaryLang` -/

/-- Concrete term AST for `ringUnaryLang`, with de Bruijn bound variables (`bvar`, 0 = innermost)
and named free variables (`fvar : ℕ`). -/
inductive RETerm : Type
  | bvar : ℕ → RETerm
  | fvar : ℕ → RETerm
  | zero : RETerm
  | one : RETerm
  | add : RETerm → RETerm → RETerm
  | mul : RETerm → RETerm → RETerm
  | neg : RETerm → RETerm
  | exp : RETerm → RETerm
  deriving DecidableEq, Repr

/-- Concrete formula AST for `ringUnaryLang` using locally nameless representation. -/
inductive REForm : Type
  | bot : REForm
  | eq : RETerm → RETerm → REForm
  | imp : REForm → REForm → REForm
  | all : REForm → REForm
  deriving DecidableEq, Repr

namespace RETerm

def hasFVar (c : ℕ) : RETerm → Bool
  | .bvar _ => false
  | .fvar k => k == c
  | .zero => false
  | .one => false
  | .add s t => s.hasFVar c || t.hasFVar c
  | .mul s t => s.hasFVar c || t.hasFVar c
  | .neg s => s.hasFVar c
  | .exp s => s.hasFVar c

def maxFVar : RETerm → ℕ
  | .bvar _ => 0
  | .fvar k => k + 1
  | .zero => 0
  | .one => 0
  | .add s t => max s.maxFVar t.maxFVar
  | .mul s t => max s.maxFVar t.maxFVar
  | .neg s => s.maxFVar
  | .exp s => s.maxFVar

def lcAt (k : ℕ) : RETerm → Bool
  | .bvar i => i < k
  | .fvar _ => true
  | .zero => true
  | .one => true
  | .add s t => s.lcAt k && t.lcAt k
  | .mul s t => s.lcAt k && t.lcAt k
  | .neg s => s.lcAt k
  | .exp s => s.lcAt k

def openAt (k : ℕ) (u : RETerm) : RETerm → RETerm
  | .bvar i => if i == k then u else .bvar i
  | .fvar c => .fvar c
  | .zero => .zero
  | .one => .one
  | .add s t => .add (openAt k u s) (openAt k u t)
  | .mul s t => .mul (openAt k u s) (openAt k u t)
  | .neg s => .neg (openAt k u s)
  | .exp s => .exp (openAt k u s)

def eval {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) (t : RETerm) : M :=
  match t with
  | .bvar i => benv.getD i (Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero ![])
  | .fvar c => fenv c
  | .zero => Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero ![]
  | .one => Structure.funMap (L := ringUnaryLang) RingUnaryFunc.one ![]
  | .add s₁ s₂ =>
      Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add ![eval fenv benv s₁, eval fenv benv s₂]
  | .mul s₁ s₂ =>
      Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul ![eval fenv benv s₁, eval fenv benv s₂]
  | .neg s₁ =>
      Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg ![eval fenv benv s₁]
  | .exp s₁ =>
      Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f ![eval fenv benv s₁]

lemma hasFVar_eq_false_of_maxFVar_le {c : ℕ} :
    ∀ t : RETerm, t.maxFVar ≤ c → t.hasFVar c = false
  | .bvar _, _ => rfl
  | .fvar k, h => by simp only [hasFVar, beq_eq_false_iff_ne]; dsimp only [maxFVar] at h; omega
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [hasFVar, Bool.or_eq_false_iff]; dsimp only [maxFVar] at h
      exact ⟨hasFVar_eq_false_of_maxFVar_le s (le_trans (le_max_left _ _) h),
             hasFVar_eq_false_of_maxFVar_le t (le_trans (le_max_right _ _) h)⟩
  | .mul s t, h => by
      simp only [hasFVar, Bool.or_eq_false_iff]; dsimp only [maxFVar] at h
      exact ⟨hasFVar_eq_false_of_maxFVar_le s (le_trans (le_max_left _ _) h),
             hasFVar_eq_false_of_maxFVar_le t (le_trans (le_max_right _ _) h)⟩
  | .neg s, h => hasFVar_eq_false_of_maxFVar_le s h
  | .exp s, h => hasFVar_eq_false_of_maxFVar_le s h

lemma eval_congr_fvar {M : Type*} [ringUnaryLang.Structure M] {fenv₁ fenv₂ : ℕ → M} {benv : List M} :
    ∀ (t : RETerm), (∀ c, t.hasFVar c = true → fenv₁ c = fenv₂ c) →
      t.eval fenv₁ benv = t.eval fenv₂ benv
  | .bvar _, _ => rfl
  | .fvar k, h => h k (by simp [hasFVar])
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [eval]
      rw [eval_congr_fvar s fun c hc => h c (by simp [hasFVar, hc]),
          eval_congr_fvar t fun c hc => h c (by simp [hasFVar, hc])]
  | .mul s t, h => by
      simp only [eval]
      rw [eval_congr_fvar s fun c hc => h c (by simp [hasFVar, hc]),
          eval_congr_fvar t fun c hc => h c (by simp [hasFVar, hc])]
  | .neg s, h => by simp only [eval, eval_congr_fvar s h]
  | .exp s, h => by simp only [eval, eval_congr_fvar s h]

lemma eval_lcAt_append {M : Type*} [ringUnaryLang.Structure M] {fenv : ℕ → M} {benv₁ benv₂ : List M} :
    ∀ (t : RETerm), t.lcAt benv₁.length = true →
      t.eval fenv (benv₁ ++ benv₂) = t.eval fenv benv₁
  | .bvar i, h => by
      simp only [lcAt, decide_eq_true_eq] at h
      simp only [eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [eval, eval_lcAt_append s h.1, eval_lcAt_append t h.2]
  | .mul s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [eval, eval_lcAt_append s h.1, eval_lcAt_append t h.2]
  | .neg s, h => by simp only [eval, eval_lcAt_append s h]
  | .exp s, h => by simp only [eval, eval_lcAt_append s h]

lemma eval_openAt {M : Type*} [ringUnaryLang.Structure M] {fenv : ℕ → M} {u : RETerm}
    (hu : u.lcAt 0 = true) :
    ∀ (t : RETerm) (benv : List M),
      (openAt benv.length u t).eval fenv benv = t.eval fenv (benv ++ [u.eval fenv [] ])
  | .bvar i, benv => by
      simp only [openAt]
      by_cases hi : i = benv.length
      · subst hi
        simp only [beq_self_eq_true, ↓reduceIte, eval, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have h0 := eval_lcAt_append (fenv := fenv) (benv₁ := []) (benv₂ := benv) u hu
        simpa using h0
      · simp only [beq_eq_false_iff_ne.mpr hi, Bool.false_eq_true, ↓reduceIte, eval,
          List.getD_eq_getElem?_getD]
        by_cases hlt : i < benv.length
        · rw [List.getElem?_append_left hlt]
        · have hge1 : benv.length ≤ i := by omega
          have hge2 : (benv ++ [u.eval fenv [] ]).length ≤ i := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  | .fvar _, _ => rfl
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add s t, benv => by simp only [openAt, eval, eval_openAt hu s benv, eval_openAt hu t benv]
  | .mul s t, benv => by simp only [openAt, eval, eval_openAt hu s benv, eval_openAt hu t benv]
  | .neg s, benv => by simp only [openAt, eval, eval_openAt hu s benv]
  | .exp s, benv => by simp only [openAt, eval, eval_openAt hu s benv]

lemma lcAt_mono {a b : ℕ} (hab : a ≤ b) :
    ∀ (s : RETerm), s.lcAt a = true → s.lcAt b = true
  | .bvar j, hj => by simp only [lcAt, decide_eq_true_eq] at hj ⊢; omega
  | .fvar _, _ | .zero, _ | .one, _ => rfl
  | .add s1 s2, hs => by
      simp only [lcAt, Bool.and_eq_true] at hs ⊢
      exact ⟨lcAt_mono hab s1 hs.1, lcAt_mono hab s2 hs.2⟩
  | .mul s1 s2, hs => by
      simp only [lcAt, Bool.and_eq_true] at hs ⊢
      exact ⟨lcAt_mono hab s1 hs.1, lcAt_mono hab s2 hs.2⟩
  | .neg s1, hs => lcAt_mono hab s1 hs
  | .exp s1, hs => lcAt_mono hab s1 hs

lemma lcAt_openAt {u : RETerm} (hu : u.lcAt 0 = true) :
    ∀ (t : RETerm) (k : ℕ), t.lcAt (k + 1) = true → (openAt k u t).lcAt k = true
  | .bvar i, k, h => by
      simp only [lcAt, decide_eq_true_eq] at h
      simp only [openAt]
      by_cases hi : i = k
      · subst hi; simp only [beq_self_eq_true, ↓reduceIte]
        exact lcAt_mono (Nat.zero_le i) u hu
      · simp only [beq_eq_false_iff_ne.mpr hi, Bool.false_eq_true, ↓reduceIte, lcAt,
          decide_eq_true_eq]
        omega
  | .fvar _, _, _ => rfl
  | .zero, _, _ => rfl
  | .one, _, _ => rfl
  | .add s t, k, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [openAt, lcAt, Bool.and_eq_true, lcAt_openAt hu s k h.1, lcAt_openAt hu t k h.2, and_self]
  | .mul s t, k, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [openAt, lcAt, Bool.and_eq_true, lcAt_openAt hu s k h.1, lcAt_openAt hu t k h.2, and_self]
  | .neg s, k, h => lcAt_openAt hu s k h
  | .exp s, k, h => lcAt_openAt hu s k h

/-- Size of a term (for structural/termination reasoning). -/
def size : RETerm → ℕ
  | .bvar _ | .fvar _ | .zero | .one => 1
  | .add s t | .mul s t => 1 + s.size + t.size
  | .neg s | .exp s => 1 + s.size

end RETerm

namespace REForm

def hasFVar (c : ℕ) : REForm → Bool
  | .bot => false
  | .eq s t => s.hasFVar c || t.hasFVar c
  | .imp φ ψ => φ.hasFVar c || ψ.hasFVar c
  | .all φ => φ.hasFVar c

def maxFVar : REForm → ℕ
  | .bot => 0
  | .eq s t => max s.maxFVar t.maxFVar
  | .imp φ ψ => max φ.maxFVar ψ.maxFVar
  | .all φ => φ.maxFVar

def lcAt (k : ℕ) : REForm → Bool
  | .bot => true
  | .eq s t => s.lcAt k && t.lcAt k
  | .imp φ ψ => φ.lcAt k && ψ.lcAt k
  | .all φ => φ.lcAt (k + 1)

def openAt (k : ℕ) (u : RETerm) : REForm → REForm
  | .bot => .bot
  | .eq s t => .eq (RETerm.openAt k u s) (RETerm.openAt k u t)
  | .imp φ ψ => .imp (φ.openAt k u) (ψ.openAt k u)
  | .all φ => .all (φ.openAt (k + 1) u)

def size : REForm → ℕ
  | .bot => 1
  | .eq _ _ => 1
  | .imp φ ψ => 1 + φ.size + ψ.size
  | .all φ => 1 + φ.size

lemma size_openAt (k : ℕ) (u : RETerm) : ∀ φ : REForm, (φ.openAt k u).size = φ.size
  | .bot => rfl
  | .eq _ _ => rfl
  | .imp φ ψ => by simp only [openAt, size, size_openAt k u φ, size_openAt k u ψ]
  | .all φ => by simp only [openAt, size, size_openAt (k + 1) u φ]

/-- Semantics of `REForm`: `benv` has innermost bound variable at index 0. -/
def eval {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) : REForm → Prop
  | .bot => False
  | .eq s t => s.eval fenv benv = t.eval fenv benv
  | .imp φ ψ => φ.eval fenv benv → ψ.eval fenv benv
  | .all φ => ∀ x : M, φ.eval fenv (x :: benv)

def not (φ : REForm) : REForm := .imp φ .bot
def top : REForm := .imp .bot .bot
def or (φ ψ : REForm) : REForm := .imp φ.not ψ
def and (φ ψ : REForm) : REForm := (REForm.imp φ ψ.not).not
def iff (φ ψ : REForm) : REForm := and (.imp φ ψ) (.imp ψ φ)
def ex (φ : REForm) : REForm := (REForm.all φ.not).not

lemma hasFVar_eq_false_of_maxFVar_le {c : ℕ} :
    ∀ φ : REForm, φ.maxFVar ≤ c → φ.hasFVar c = false
  | .bot, _ => rfl
  | .eq s t, h => by
      simp only [hasFVar, Bool.or_eq_false_iff]; dsimp only [maxFVar] at h
      exact ⟨RETerm.hasFVar_eq_false_of_maxFVar_le s (le_trans (le_max_left _ _) h),
             RETerm.hasFVar_eq_false_of_maxFVar_le t (le_trans (le_max_right _ _) h)⟩
  | .imp φ ψ, h => by
      simp only [hasFVar, Bool.or_eq_false_iff]; dsimp only [maxFVar] at h
      exact ⟨hasFVar_eq_false_of_maxFVar_le φ (le_trans (le_max_left _ _) h),
             hasFVar_eq_false_of_maxFVar_le ψ (le_trans (le_max_right _ _) h)⟩
  | .all φ, h => hasFVar_eq_false_of_maxFVar_le φ h

lemma eval_congr_fvar {M : Type*} [ringUnaryLang.Structure M] {fenv₁ fenv₂ : ℕ → M} :
    ∀ (φ : REForm) (benv : List M), (∀ c, φ.hasFVar c = true → fenv₁ c = fenv₂ c) →
      (φ.eval fenv₁ benv ↔ φ.eval fenv₂ benv)
  | .bot, _, _ => Iff.rfl
  | .eq s t, benv, h => by
      simp only [eval]
      rw [RETerm.eval_congr_fvar s fun c hc => h c (by simp [hasFVar, hc]),
          RETerm.eval_congr_fvar t fun c hc => h c (by simp [hasFVar, hc])]
  | .imp φ ψ, benv, h => by
      simp only [eval]
      rw [eval_congr_fvar φ benv fun c hc => h c (by simp [hasFVar, hc]),
          eval_congr_fvar ψ benv fun c hc => h c (by simp [hasFVar, hc])]
  | .all φ, benv, h => by
      simp only [eval]
      exact forall_congr' fun x => eval_congr_fvar φ (x :: benv) h

lemma eval_openAt {M : Type*} [ringUnaryLang.Structure M] {fenv : ℕ → M} {u : RETerm}
    (hu : u.lcAt 0 = true) :
    ∀ (φ : REForm) (benv : List M),
      (φ.openAt benv.length u).eval fenv benv ↔ φ.eval fenv (benv ++ [u.eval fenv [] ])
  | .bot, _ => Iff.rfl
  | .eq s t, benv => by
      simp only [openAt, eval, RETerm.eval_openAt hu s benv, RETerm.eval_openAt hu t benv]
  | .imp φ ψ, benv => by
      simp only [openAt, eval, eval_openAt hu φ benv, eval_openAt hu ψ benv]
  | .all φ, benv => by
      simp only [openAt, eval]
      refine forall_congr' fun x => ?_
      have hlen : (x :: benv).length = benv.length + 1 := rfl
      rw [← hlen, eval_openAt hu φ (x :: benv), List.cons_append]

lemma lcAt_openAt {u : RETerm} (hu : u.lcAt 0 = true) :
    ∀ (φ : REForm) (k : ℕ), φ.lcAt (k + 1) = true → (φ.openAt k u).lcAt k = true
  | .bot, _, _ => rfl
  | .eq s t, k, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [openAt, lcAt, Bool.and_eq_true, RETerm.lcAt_openAt hu s k h.1,
        RETerm.lcAt_openAt hu t k h.2, and_self]
  | .imp φ ψ, k, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [openAt, lcAt, Bool.and_eq_true, lcAt_openAt hu φ k h.1,
        lcAt_openAt hu ψ k h.2, and_self]
  | .all φ, k, h => lcAt_openAt hu φ (k + 1) h

end REForm

/-! ## Section 2: Translation from `ringUnaryLang.BoundedFormula Empty n` to `REForm` -/

/-- Translate a `ringUnaryLang.Term (Empty ⊕ Fin n)` to `RETerm`.
In Mathlib's `BoundedFormula Empty n`, `Fin n` has `0` = outermost and `n - 1` = innermost,
so `Fin.val i` maps to de Bruijn index `n - 1 - i.val`! -/
def ofFOTerm {n : ℕ} : ringUnaryLang.Term (Empty ⊕ Fin n) → RETerm
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .bvar (n - 1 - i.val)
  | .func RingUnaryFunc.zero _ => .zero
  | .func RingUnaryFunc.one _ => .one
  | .func RingUnaryFunc.add ts => .add (ofFOTerm (ts 0)) (ofFOTerm (ts 1))
  | .func RingUnaryFunc.mul ts => .mul (ofFOTerm (ts 0)) (ofFOTerm (ts 1))
  | .func RingUnaryFunc.neg ts => .neg (ofFOTerm (ts 0))
  | .func RingUnaryFunc.f ts => .exp (ofFOTerm (ts 0))

/-- Translate a `ringUnaryLang.BoundedFormula Empty n` to `REForm`. -/
def ofFOForm {n : ℕ} : ringUnaryLang.BoundedFormula Empty n → REForm
  | .falsum => .bot
  | .equal s t => .eq (ofFOTerm s) (ofFOTerm t)
  | .rel r _ => Empty.elim r
  | .imp φ ψ => .imp (ofFOForm φ) (ofFOForm ψ)
  | .all φ => .all (ofFOForm φ)

lemma ofFOTerm_lcAt {n : ℕ} : ∀ t : ringUnaryLang.Term (Empty ⊕ Fin n), (ofFOTerm t).lcAt n = true
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => by simp only [ofFOTerm, RETerm.lcAt, decide_eq_true_eq]; omega
  | .func RingUnaryFunc.zero _ => rfl
  | .func RingUnaryFunc.one _ => rfl
  | .func RingUnaryFunc.add ts => by
      simp only [ofFOTerm, RETerm.lcAt, Bool.and_eq_true, ofFOTerm_lcAt (ts 0), ofFOTerm_lcAt (ts 1), and_self]
  | .func RingUnaryFunc.mul ts => by
      simp only [ofFOTerm, RETerm.lcAt, Bool.and_eq_true, ofFOTerm_lcAt (ts 0), ofFOTerm_lcAt (ts 1), and_self]
  | .func RingUnaryFunc.neg ts => ofFOTerm_lcAt (ts 0)
  | .func RingUnaryFunc.f ts => ofFOTerm_lcAt (ts 0)

lemma ofFOForm_lcAt {n : ℕ} : ∀ φ : ringUnaryLang.BoundedFormula Empty n, (ofFOForm φ).lcAt n = true
  | .falsum => rfl
  | .equal s t => by simp only [ofFOForm, REForm.lcAt, Bool.and_eq_true, ofFOTerm_lcAt s, ofFOTerm_lcAt t, and_self]
  | .rel r _ => Empty.elim r
  | .imp φ ψ => by simp only [ofFOForm, REForm.lcAt, Bool.and_eq_true, ofFOForm_lcAt φ, ofFOForm_lcAt ψ, and_self]
  | .all φ => ofFOForm_lcAt φ

lemma ofFOTerm_maxFVar {n : ℕ} : ∀ t : ringUnaryLang.Term (Empty ⊕ Fin n), (ofFOTerm t).maxFVar = 0
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr _) => rfl
  | .func RingUnaryFunc.zero _ => rfl
  | .func RingUnaryFunc.one _ => rfl
  | .func RingUnaryFunc.add ts => by simp only [ofFOTerm, RETerm.maxFVar, ofFOTerm_maxFVar (ts 0), ofFOTerm_maxFVar (ts 1), max_self]
  | .func RingUnaryFunc.mul ts => by simp only [ofFOTerm, RETerm.maxFVar, ofFOTerm_maxFVar (ts 0), ofFOTerm_maxFVar (ts 1), max_self]
  | .func RingUnaryFunc.neg ts => ofFOTerm_maxFVar (ts 0)
  | .func RingUnaryFunc.f ts => ofFOTerm_maxFVar (ts 0)

lemma ofFOForm_maxFVar {n : ℕ} : ∀ φ : ringUnaryLang.BoundedFormula Empty n, (ofFOForm φ).maxFVar = 0
  | .falsum => rfl
  | .equal s t => by simp only [ofFOForm, REForm.maxFVar, ofFOTerm_maxFVar s, ofFOTerm_maxFVar t, max_self]
  | .rel r _ => Empty.elim r
  | .imp φ ψ => by simp only [ofFOForm, REForm.maxFVar, ofFOForm_maxFVar φ, ofFOForm_maxFVar ψ, max_self]
  | .all φ => ofFOForm_maxFVar φ

/-- Convert `xs : Fin n → M` to a reversed list `[xs (n-1), ..., xs 0]`. -/
def finToRevList {M : Type*} : {n : ℕ} → (Fin n → M) → List M
  | 0, _ => []
  | n + 1, xs => xs (Fin.last n) :: finToRevList (fun i : Fin n => xs i.castSucc)

lemma finToRevList_snoc {M : Type*} {n : ℕ} (xs : Fin n → M) (x : M) :
    finToRevList (Fin.snoc xs x) = x :: finToRevList xs := by
  simp only [finToRevList, Fin.snoc_last]
  congr 1
  have hfun : (fun i : Fin n => Fin.snoc (α := fun _ => M) xs x i.castSucc) = xs :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => M) x xs i
  rw [hfun]

lemma finToRevList_getD {M : Type*} (d : M) :
    ∀ {n : ℕ} (xs : Fin n → M) (i : Fin n),
      (finToRevList xs).getD (n - 1 - i.val) d = xs i
  | 0, _, i => Fin.elim0 i
  | n + 1, xs, i => by
      dsimp only [finToRevList]
      by_cases hi : i.val = n
      · have hi' : i = Fin.last n := Fin.ext hi
        subst hi'
        simp [Fin.last]
      · have hlt : i.val < n := by omega
        have hsub : n + 1 - 1 - i.val = (n - 1 - i.val) + 1 := by omega
        rw [hsub]
        change (finToRevList (fun j : Fin n => xs j.castSucc)).getD (n - 1 - i.val) d = xs i
        have ih := finToRevList_getD d (fun j : Fin n => xs j.castSucc) ⟨i.val, hlt⟩
        exact ih

lemma eval_ofFOTerm {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) {n : ℕ}
    (xs : Fin n → M) :
    ∀ t : ringUnaryLang.Term (Empty ⊕ Fin n),
      (ofFOTerm t).eval fenv (finToRevList xs) = Term.realize (Sum.elim Empty.elim xs) t
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => by
      simp only [ofFOTerm, RETerm.eval, Term.realize, Sum.elim_inr]
      exact finToRevList_getD _ xs i
  | .func RingUnaryFunc.zero ts => by
      simp only [ofFOTerm, RETerm.eval, Term.realize]
      congr 1; funext i; exact Fin.elim0 i
  | .func RingUnaryFunc.one ts => by
      simp only [ofFOTerm, RETerm.eval, Term.realize]
      congr 1; funext i; exact Fin.elim0 i
  | .func RingUnaryFunc.add ts => by
      simp only [ofFOTerm, RETerm.eval, Term.realize, eval_ofFOTerm fenv xs (ts 0), eval_ofFOTerm fenv xs (ts 1)]
      congr 1; funext i; fin_cases i <;> rfl
  | .func RingUnaryFunc.mul ts => by
      simp only [ofFOTerm, RETerm.eval, Term.realize, eval_ofFOTerm fenv xs (ts 0), eval_ofFOTerm fenv xs (ts 1)]
      congr 1; funext i; fin_cases i <;> rfl
  | .func RingUnaryFunc.neg ts => by
      simp only [ofFOTerm, RETerm.eval, Term.realize, eval_ofFOTerm fenv xs (ts 0)]
      congr 1; funext i; fin_cases i; rfl
  | .func RingUnaryFunc.f ts => by
      simp only [ofFOTerm, RETerm.eval, Term.realize, eval_ofFOTerm fenv xs (ts 0)]
      congr 1; funext i; fin_cases i; rfl

lemma eval_ofFOForm {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) :
    ∀ {n : ℕ} (φ : ringUnaryLang.BoundedFormula Empty n) (xs : Fin n → M),
      (ofFOForm φ).eval fenv (finToRevList xs) ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal s t, xs => by
      simp only [ofFOForm, REForm.eval, BoundedFormula.Realize, eval_ofFOTerm fenv xs s, eval_ofFOTerm fenv xs t]
  | _, .rel r _, _ => Empty.elim r
  | _, .imp φ ψ, xs => by
      simp only [ofFOForm, REForm.eval, BoundedFormula.Realize, eval_ofFOForm fenv φ xs, eval_ofFOForm fenv ψ xs]
  | _, .all φ, xs => by
      simp only [ofFOForm, REForm.eval, BoundedFormula.Realize]
      refine forall_congr' fun x => ?_
      rw [← finToRevList_snoc xs x]
      exact eval_ofFOForm fenv φ (Fin.snoc xs x)

lemma eval_ofFOSentence {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M)
    (φ : ringUnaryLang.Sentence) :
    (ofFOForm φ).eval fenv [] ↔ M ⊨ φ := by
  have h := eval_ofFOForm fenv φ (Fin.elim0 : Fin 0 → M)
  have hnil : finToRevList (Fin.elim0 : Fin 0 → M) = [] := rfl
  rw [hnil] at h
  have hdef : (default : Fin 0 → M) = Fin.elim0 := funext fun x => Fin.elim0 x
  have hdefE : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
  exact h.trans (by simp only [Sentence.Realize, Formula.Realize, hdef, hdefE])

/-! ## Section 3: Computable Gentzen Sequent Calculus with Cut & Equality -/

/-- Explicit sequent proof trees for `ringUnaryLang` over an axiom enumeration `ax : ℕ → Option REForm`. -/
inductive SeqProof : Type
  | ax (φ : REForm) : SeqProof
  | botL : SeqProof
  | impL (φ ψ : REForm) (p₁ p₂ : SeqProof) : SeqProof
  | impR (φ ψ : REForm) (p : SeqProof) : SeqProof
  | allL (φ : REForm) (t : RETerm) (p : SeqProof) : SeqProof
  | allR (φ : REForm) (c : ℕ) (p : SeqProof) : SeqProof
  | cut (φ : REForm) (p₁ p₂ : SeqProof) : SeqProof
  | eqRefl (t : RETerm) : SeqProof
  | eqSymm (s t : RETerm) (p : SeqProof) : SeqProof
  | eqTrans (r s t : RETerm) (p : SeqProof) : SeqProof
  | eqCongAdd (s₁ t₁ s₂ t₂ : RETerm) (p : SeqProof) : SeqProof
  | eqCongMul (s₁ t₁ s₂ t₂ : RETerm) (p : SeqProof) : SeqProof
  | eqCongNeg (s t : RETerm) (p : SeqProof) : SeqProof
  | eqCongExp (s t : RETerm) (p : SeqProof) : SeqProof
  | axiomL (idx : ℕ) (p : SeqProof) : SeqProof
  | weaken (Γ' Δ' : List REForm) (p : SeqProof) : SeqProof
  deriving DecidableEq, Repr

/-- Computable, structurally recursive proof checker for `SeqProof`. -/
def SeqProof.check (ax : ℕ → Option REForm) (Γ Δ : List REForm) : SeqProof → Bool
  | .ax φ => Γ.contains φ && Δ.contains φ
  | .botL => Γ.contains .bot
  | .impL φ ψ p₁ p₂ =>
      Γ.contains (.imp φ ψ) && p₁.check ax Γ (φ :: Δ) && p₂.check ax (ψ :: Γ) Δ
  | .impR φ ψ p =>
      Δ.contains (.imp φ ψ) && p.check ax (φ :: Γ) (ψ :: Δ)
  | .allL φ t p =>
      Γ.contains (.all φ) && t.lcAt 0 && p.check ax (φ.openAt 0 t :: Γ) Δ
  | .allR φ c p =>
      Δ.contains (.all φ) &&
      !(Γ.any (·.hasFVar c)) && !(Δ.any (·.hasFVar c)) &&
      p.check ax Γ (φ.openAt 0 (.fvar c) :: Δ)
  | .cut φ p₁ p₂ =>
      p₁.check ax Γ (φ :: Δ) && p₂.check ax (φ :: Γ) Δ
  | .eqRefl t => Δ.contains (.eq t t)
  | .eqSymm s t p =>
      Γ.contains (.eq s t) && p.check ax (.eq t s :: Γ) Δ
  | .eqTrans r s t p =>
      Γ.contains (.eq r s) && Γ.contains (.eq s t) && p.check ax (.eq r t :: Γ) Δ
  | .eqCongAdd s₁ t₁ s₂ t₂ p =>
      Γ.contains (.eq s₁ t₁) && Γ.contains (.eq s₂ t₂) &&
      p.check ax (.eq (.add s₁ s₂) (.add t₁ t₂) :: Γ) Δ
  | .eqCongMul s₁ t₁ s₂ t₂ p =>
      Γ.contains (.eq s₁ t₁) && Γ.contains (.eq s₂ t₂) &&
      p.check ax (.eq (.mul s₁ s₂) (.mul t₁ t₂) :: Γ) Δ
  | .eqCongNeg s t p =>
      Γ.contains (.eq s t) && p.check ax (.eq (.neg s) (.neg t) :: Γ) Δ
  | .eqCongExp s t p =>
      Γ.contains (.eq s t) && p.check ax (.eq (.exp s) (.exp t) :: Γ) Δ
  | .axiomL idx p =>
      match ax idx with
      | none => false
      | some ψ => p.check ax (ψ :: Γ) Δ
  | .weaken Γ' Δ' p =>
      Γ'.all (Γ.contains ·) && Δ'.all (Δ.contains ·) && p.check ax Γ' Δ'

/-- Soundness of `SeqProof.check` in any `ringUnaryLang.Structure M`. -/
theorem SeqProof.sound {ax : ℕ → Option REForm} {M : Type*} [ringUnaryLang.Structure M]
    (hax : ∀ idx ψ, ax idx = some ψ → ∀ fenv : ℕ → M, ψ.eval fenv []) :
    ∀ (p : SeqProof) (Γ Δ : List REForm), p.check ax Γ Δ = true →
      ∀ fenv : ℕ → M, (∀ γ ∈ Γ, γ.eval fenv []) → ∃ δ ∈ Δ, δ.eval fenv []
  | .ax φ, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact ⟨φ, hchk.2, hΓ φ hchk.1⟩
  | .botL, Γ, _, hchk, fenv, hΓ => by
      simp only [check, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact False.elim (hΓ .bot hchk)
  | .impL φ ψ p₁ p₂, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      obtain ⟨⟨hmem, h1⟩, h2⟩ := hchk
      obtain ⟨δ, hδ, hδe⟩ := SeqProof.sound hax p₁ Γ (φ :: Δ) h1 fenv hΓ
      rcases List.mem_cons.mp hδ with hδeq | hδ'
      · subst hδeq
        exact SeqProof.sound hax p₂ (ψ :: Γ) Δ h2 fenv fun γ hγ => by
          rcases List.mem_cons.mp hγ with hγeq | hγ'
          · subst hγeq; exact hΓ (.imp δ γ) hmem hδe
          · exact hΓ γ hγ'
      · exact ⟨δ, hδ', hδe⟩
  | .impR φ ψ p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      by_cases hφ : φ.eval fenv []
      · obtain ⟨δ, hδ, hδe⟩ := SeqProof.sound hax p (φ :: Γ) (ψ :: Δ) hchk.2 fenv fun γ hγ => by
          rcases List.mem_cons.mp hγ with hγeq | hγ'
          · subst hγeq; exact hφ
          · exact hΓ γ hγ'
        rcases List.mem_cons.mp hδ with hδeq | hδ'
        · subst hδeq; exact ⟨.imp φ δ, hchk.1, fun _ => hδe⟩
        · exact ⟨δ, hδ', hδe⟩
      · exact ⟨.imp φ ψ, hchk.1, fun h => False.elim (hφ h)⟩
  | .allL φ t p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      obtain ⟨⟨hmem, htlc⟩, hp⟩ := hchk
      refine SeqProof.sound hax p (φ.openAt 0 t :: Γ) Δ hp fenv fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · have hopen := REForm.eval_openAt (M := M) (fenv := fenv) htlc φ []
        exact hopen.mpr (hΓ (.all φ) hmem (t.eval fenv []))
      · exact hΓ γ hγ'
  | .allR φ c p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hmem, hnotΓ⟩, hnotΔ⟩, hp⟩ := hchk
      by_cases hΔ : ∃ δ ∈ Δ, δ.eval fenv []
      · exact hΔ
      · refine ⟨.all φ, hmem, fun x => ?_⟩
        let fenv' : ℕ → M := fun k => if k = c then x else fenv k
        have hΓ' : ∀ γ ∈ Γ, γ.eval fenv' [] := fun γ hγ => by
          have hno : γ.hasFVar c = false := by
            by_contra h
            have ht : γ.hasFVar c = true := Bool.eq_true_of_not_eq_false h
            have hany : Γ.any (·.hasFVar c) = true := List.any_eq_true.mpr ⟨γ, hγ, ht⟩
            rw [hany] at hnotΓ; exact Bool.noConfusion hnotΓ
          refine (REForm.eval_congr_fvar γ [] fun k hk => ?_).mp (hΓ γ hγ)
          have hkc : k ≠ c := fun h => by subst h; rw [hk] at hno; exact Bool.noConfusion hno
          dsimp only [fenv']; rw [if_neg hkc]
        obtain ⟨δ, hδ, hδe⟩ := SeqProof.sound hax p Γ (φ.openAt 0 (.fvar c) :: Δ) hp fenv' hΓ'
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · have hopen := REForm.eval_openAt (M := M) (fenv := fenv') (u := .fvar c) rfl φ []
          have hx : φ.eval fenv' [x] := by
            have h1 := hopen.mp hδe
            simpa only [List.nil_append, RETerm.eval, fenv', ↓reduceIte] using h1
          have hno_all : (REForm.all φ).hasFVar c = false := by
            by_contra h
            have ht : (REForm.all φ).hasFVar c = true := Bool.eq_true_of_not_eq_false h
            have hany : Δ.any (·.hasFVar c) = true := List.any_eq_true.mpr ⟨.all φ, hmem, ht⟩
            rw [hany] at hnotΔ; exact Bool.noConfusion hnotΔ
          refine (REForm.eval_congr_fvar φ [x] fun k hk => ?_).mp hx
          have hkc : k ≠ c := fun h => by subst h; change φ.hasFVar k = false at hno_all; rw [hk] at hno_all; exact Bool.noConfusion hno_all
          dsimp only [fenv']; rw [if_neg hkc]
        · exfalso; apply hΔ; refine ⟨δ, hδ', ?_⟩
          have hno : δ.hasFVar c = false := by
            by_contra h
            have ht : δ.hasFVar c = true := Bool.eq_true_of_not_eq_false h
            have hany : Δ.any (·.hasFVar c) = true := List.any_eq_true.mpr ⟨δ, hδ', ht⟩
            rw [hany] at hnotΔ; exact Bool.noConfusion hnotΔ
          refine (REForm.eval_congr_fvar δ [] fun k hk => ?_).mp hδe
          have hkc : k ≠ c := fun h => by subst h; rw [hk] at hno; exact Bool.noConfusion hno
          dsimp only [fenv']; rw [if_neg hkc]
  | .cut φ p₁ p₂, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true] at hchk
      obtain ⟨δ, hδ, hδe⟩ := SeqProof.sound hax p₁ Γ (φ :: Δ) hchk.1 fenv hΓ
      rcases List.mem_cons.mp hδ with hδeq | hδ'
      · subst hδeq
        exact SeqProof.sound hax p₂ (δ :: Γ) Δ hchk.2 fenv fun γ hγ => by
          rcases List.mem_cons.mp hγ with hγeq | hγ'
          · subst hγeq; exact hδe
          · exact hΓ γ hγ'
      · exact ⟨δ, hδ', hδe⟩
  | .eqRefl t, _, Δ, hchk, _, _ => by
      simp only [check, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact ⟨.eq t t, hchk, rfl⟩
  | .eqSymm s t p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact SeqProof.sound hax p (.eq t s :: Γ) Δ hchk.2 fenv fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact (hΓ (.eq s t) hchk.1).symm
        · exact hΓ γ hγ'
  | .eqTrans r s t p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact SeqProof.sound hax p (.eq r t :: Γ) Δ hchk.2 fenv fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact (hΓ (.eq r s) hchk.1.1).trans (hΓ (.eq s t) hchk.1.2)
        · exact hΓ γ hγ'
  | .eqCongAdd s₁ t₁ s₂ t₂ p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact SeqProof.sound hax p (.eq (.add s₁ s₂) (.add t₁ t₂) :: Γ) Δ hchk.2 fenv fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · have h1 : s₁.eval fenv [] = t₁.eval fenv [] := hΓ (.eq s₁ t₁) hchk.1.1
          have h2 : s₂.eval fenv [] = t₂.eval fenv [] := hΓ (.eq s₂ t₂) hchk.1.2
          simp only [REForm.eval, RETerm.eval, h1, h2]
        · exact hΓ γ hγ'
  | .eqCongMul s₁ t₁ s₂ t₂ p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact SeqProof.sound hax p (.eq (.mul s₁ s₂) (.mul t₁ t₂) :: Γ) Δ hchk.2 fenv fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · have h1 : s₁.eval fenv [] = t₁.eval fenv [] := hΓ (.eq s₁ t₁) hchk.1.1
          have h2 : s₂.eval fenv [] = t₂.eval fenv [] := hΓ (.eq s₂ t₂) hchk.1.2
          simp only [REForm.eval, RETerm.eval, h1, h2]
        · exact hΓ γ hγ'
  | .eqCongNeg s t p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact SeqProof.sound hax p (.eq (.neg s) (.neg t) :: Γ) Δ hchk.2 fenv fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · have h1 : s.eval fenv [] = t.eval fenv [] := hΓ (.eq s t) hchk.1
          simp only [REForm.eval, RETerm.eval, h1]
        · exact hΓ γ hγ'
  | .eqCongExp s t p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      exact SeqProof.sound hax p (.eq (.exp s) (.exp t) :: Γ) Δ hchk.2 fenv fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · have h1 : s.eval fenv [] = t.eval fenv [] := hΓ (.eq s t) hchk.1
          simp only [REForm.eval, RETerm.eval, h1]
        · exact hΓ γ hγ'
  | .axiomL idx p, Γ, Δ, hchk, fenv, hΓ => by
      dsimp only [check] at hchk
      cases h : ax idx with
      | none => rw [h] at hchk; exact Bool.noConfusion hchk
      | some ψ =>
          rw [h] at hchk
          exact SeqProof.sound hax p (ψ :: Γ) Δ hchk fenv fun γ hγ => by
            rcases List.mem_cons.mp hγ with hγeq | hγ'
            · subst hγeq; exact hax idx γ h fenv
            · exact hΓ γ hγ'
  | .weaken Γ' Δ' p, Γ, Δ, hchk, fenv, hΓ => by
      simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      obtain ⟨⟨hsubΓ, hsubΔ⟩, hp⟩ := hchk
      obtain ⟨δ, hδ, hδe⟩ := SeqProof.sound hax p Γ' Δ' hp fenv fun γ hγ => hΓ γ (hsubΓ γ hγ)
      exact ⟨δ, hsubΔ δ hδ, hδe⟩

/-! ## Section 4: Weakening & Gödel Completeness of `SeqProof` -/

/-- `Provable ax Γ Δ` means there is a valid `SeqProof` of `Γ ⊢ Δ` from `ax`. -/
def Provable (ax : ℕ → Option REForm) (Γ Δ : List REForm) : Prop :=
  ∃ p : SeqProof, p.check ax Γ Δ = true

lemma Provable.weaken {ax : ℕ → Option REForm} {Γ₁ Γ₂ Δ₁ Δ₂ : List REForm}
    (hΓ : ∀ x ∈ Γ₁, x ∈ Γ₂) (hΔ : ∀ x ∈ Δ₁, x ∈ Δ₂) (h : Provable ax Γ₁ Δ₁) :
    Provable ax Γ₂ Δ₂ := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.weaken Γ₁ Δ₁ p, ?_⟩
  simp only [SeqProof.check, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨⟨hΓ, hΔ⟩, hp⟩

/-- Computable encoding of `RETerm` into `ℕ` (injective, for surjective decoding). -/
def encodeRETerm : RETerm → ℕ
  | .bvar i => 8 * i
  | .fvar c => 8 * c + 1
  | .zero => 2
  | .one => 3
  | .add s t => 8 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 4
  | .mul s t => 8 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 5
  | .neg s => 8 * encodeRETerm s + 6
  | .exp s => 8 * encodeRETerm s + 7

/-- Computable structurally-recursive decoder for `RETerm` (bounded by fuel). -/
def decodeRETermAux : ℕ → ℕ → Option RETerm
  | 0, _ => none
  | fuel + 1, n =>
      let q := n / 8
      match n % 8 with
      | 0 => some (.bvar q)
      | 1 => some (.fvar q)
      | 2 => some .zero
      | 3 => some .one
      | 4 =>
          let (a, b) := Nat.unpair q
          match decodeRETermAux fuel a, decodeRETermAux fuel b with
          | some s, some t => some (.add s t)
          | _, _ => none
      | 5 =>
          let (a, b) := Nat.unpair q
          match decodeRETermAux fuel a, decodeRETermAux fuel b with
          | some s, some t => some (.mul s t)
          | _, _ => none
      | 6 => (decodeRETermAux fuel q).map .neg
      | _ => (decodeRETermAux fuel q).map .exp

def decodeRETerm (n : ℕ) : Option RETerm := decodeRETermAux (n + 1) n

lemma decodeRETermAux_encode (t : RETerm) :
    ∀ fuel, encodeRETerm t < fuel → decodeRETermAux fuel (encodeRETerm t) = some t := by
  induction t with
  | bvar i =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeRETerm, decodeRETermAux]
      have h1 : 8 * i / 8 = i := by omega
      have h2 : 8 * i % 8 = 0 := by omega
      rw [h1, h2]; rfl
  | fvar c =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeRETerm, decodeRETermAux]
      have h1 : (8 * c + 1) / 8 = c := by omega
      have h2 : (8 * c + 1) % 8 = 1 := by omega
      rw [h1, h2]; rfl
  | zero => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | one => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | add s t ihs iht =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeRETerm] at hf ⊢
      have hq : (8 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 4) / 8 =
          Nat.pair (encodeRETerm s) (encodeRETerm t) := by omega
      have hr : (8 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 4) % 8 = 4 := by omega
      have hs_lt : encodeRETerm s < f := by
        have := Nat.left_le_pair (encodeRETerm s) (encodeRETerm t); omega
      have ht_lt : encodeRETerm t < f := by
        have := Nat.right_le_pair (encodeRETerm s) (encodeRETerm t); omega
      simp only [decodeRETermAux, hq, hr, Nat.unpair_pair, ihs f hs_lt, iht f ht_lt]
  | mul s t ihs iht =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeRETerm] at hf ⊢
      have hq : (8 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 5) / 8 =
          Nat.pair (encodeRETerm s) (encodeRETerm t) := by omega
      have hr : (8 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 5) % 8 = 5 := by omega
      have hs_lt : encodeRETerm s < f := by
        have := Nat.left_le_pair (encodeRETerm s) (encodeRETerm t); omega
      have ht_lt : encodeRETerm t < f := by
        have := Nat.right_le_pair (encodeRETerm s) (encodeRETerm t); omega
      simp only [decodeRETermAux, hq, hr, Nat.unpair_pair, ihs f hs_lt, iht f ht_lt]
  | neg s ihs =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeRETerm] at hf ⊢
      have hq : (8 * encodeRETerm s + 6) / 8 = encodeRETerm s := by omega
      have hr : (8 * encodeRETerm s + 6) % 8 = 6 := by omega
      simp only [decodeRETermAux, hq, hr, ihs f (by omega), Option.map_some]
  | exp s ihs =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeRETerm] at hf ⊢
      have hq : (8 * encodeRETerm s + 7) / 8 = encodeRETerm s := by omega
      have hr : (8 * encodeRETerm s + 7) % 8 = 7 := by omega
      simp only [decodeRETermAux, hq, hr, ihs f (by omega), Option.map_some]

lemma decodeRETerm_encode (t : RETerm) : decodeRETerm (encodeRETerm t) = some t :=
  decodeRETermAux_encode t _ (Nat.lt_succ_self _)

/-- Computable encoding of `REForm` into `ℕ`. -/
def encodeREForm : REForm → ℕ
  | .bot => 0
  | .eq s t => 4 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 1
  | .imp φ ψ => 4 * Nat.pair (encodeREForm φ) (encodeREForm ψ) + 2
  | .all φ => 4 * encodeREForm φ + 3

def decodeREFormAux : ℕ → ℕ → Option REForm
  | 0, _ => none
  | fuel + 1, n =>
      let q := n / 4
      match n % 4 with
      | 0 => some .bot
      | 1 =>
          let (a, b) := Nat.unpair q
          match decodeRETerm a, decodeRETerm b with
          | some s, some t => some (.eq s t)
          | _, _ => none
      | 2 =>
          let (a, b) := Nat.unpair q
          match decodeREFormAux fuel a, decodeREFormAux fuel b with
          | some φ, some ψ => some (.imp φ ψ)
          | _, _ => none
      | _ => (decodeREFormAux fuel q).map .all

def decodeREForm (n : ℕ) : Option REForm := decodeREFormAux (n + 1) n

lemma decodeREFormAux_encode (φ : REForm) :
    ∀ fuel, encodeREForm φ < fuel → decodeREFormAux fuel (encodeREForm φ) = some φ := by
  induction φ with
  | bot => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | eq s t =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeREForm] at hf ⊢
      have hq : (4 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 1) / 4 =
          Nat.pair (encodeRETerm s) (encodeRETerm t) := by omega
      have hr : (4 * Nat.pair (encodeRETerm s) (encodeRETerm t) + 1) % 4 = 1 := by omega
      simp only [decodeREFormAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode]
  | imp φ ψ ih1 ih2 =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeREForm] at hf ⊢
      have hq : (4 * Nat.pair (encodeREForm φ) (encodeREForm ψ) + 2) / 4 =
          Nat.pair (encodeREForm φ) (encodeREForm ψ) := by omega
      have hr : (4 * Nat.pair (encodeREForm φ) (encodeREForm ψ) + 2) % 4 = 2 := by omega
      have h1 : encodeREForm φ < f := by have := Nat.left_le_pair (encodeREForm φ) (encodeREForm ψ); omega
      have h2 : encodeREForm ψ < f := by have := Nat.right_le_pair (encodeREForm φ) (encodeREForm ψ); omega
      simp only [decodeREFormAux, hq, hr, Nat.unpair_pair, ih1 f h1, ih2 f h2]
  | all φ ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeREForm] at hf ⊢
      have hq : (4 * encodeREForm φ + 3) / 4 = encodeREForm φ := by omega
      have hr : (4 * encodeREForm φ + 3) % 4 = 3 := by omega
      simp only [decodeREFormAux, hq, hr, ih f (by omega), Option.map_some]

lemma decodeREForm_encode (φ : REForm) : decodeREForm (encodeREForm φ) = some φ :=
  decodeREFormAux_encode φ _ (Nat.lt_succ_self _)

/-- Computable encoding/decoding of `List REForm`. -/
def encodeFormList : List REForm → ℕ
  | [] => 0
  | φ :: tl => Nat.pair (encodeREForm φ) (encodeFormList tl) + 1

def decodeFormListAux : ℕ → ℕ → Option (List REForm)
  | 0, _ => none
  | fuel + 1, 0 => some []
  | fuel + 1, n + 1 =>
      let (a, b) := Nat.unpair n
      match decodeREForm a, decodeFormListAux fuel b with
      | some φ, some tl => some (φ :: tl)
      | _, _ => none

def decodeFormList (n : ℕ) : Option (List REForm) := decodeFormListAux (n + 1) n

lemma decodeFormListAux_encode (l : List REForm) :
    ∀ fuel, encodeFormList l < fuel → decodeFormListAux fuel (encodeFormList l) = some l := by
  induction l with
  | nil => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | cons φ tl ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeFormList] at hf ⊢
      have htl : encodeFormList tl < f := by
        have := Nat.right_le_pair (encodeREForm φ) (encodeFormList tl); omega
      simp only [decodeFormListAux, Nat.unpair_pair, decodeREForm_encode, ih f htl]

lemma decodeFormList_encode (l : List REForm) : decodeFormList (encodeFormList l) = some l :=
  decodeFormListAux_encode l _ (Nat.lt_succ_self _)

/-- Computable encoding of `SeqProof` into `ℕ`. -/
def encodeSeqProof : SeqProof → ℕ
  | .ax φ => 16 * encodeREForm φ
  | .botL => 1
  | .impL φ ψ p₁ p₂ =>
      16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) + 2
  | .impR φ ψ p =>
      16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (encodeSeqProof p) + 3
  | .allL φ t p =>
      16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeRETerm t)) (encodeSeqProof p) + 4
  | .allR φ c p =>
      16 * Nat.pair (Nat.pair (encodeREForm φ) c) (encodeSeqProof p) + 5
  | .cut φ p₁ p₂ =>
      16 * Nat.pair (encodeREForm φ) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) + 6
  | .eqRefl t => 16 * encodeRETerm t + 7
  | .eqSymm s t p =>
      16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 8
  | .eqTrans r s t p =>
      16 * Nat.pair (Nat.pair (encodeRETerm r) (Nat.pair (encodeRETerm s) (encodeRETerm t))) (encodeSeqProof p) + 9
  | .eqCongAdd s₁ t₁ s₂ t₂ p =>
      16 * Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
        (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) + 10
  | .eqCongMul s₁ t₁ s₂ t₂ p =>
      16 * Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
        (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) + 11
  | .eqCongNeg s t p =>
      16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 12
  | .eqCongExp s t p =>
      16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 13
  | .axiomL idx p => 16 * Nat.pair idx (encodeSeqProof p) + 14
  | .weaken Γ' Δ' p =>
      16 * Nat.pair (Nat.pair (encodeFormList Γ') (encodeFormList Δ')) (encodeSeqProof p) + 15

def decodeSeqProofAux : ℕ → ℕ → Option SeqProof
  | 0, _ => none
  | fuel + 1, n =>
      let q := n / 16
      match n % 16 with
      | 0 => (decodeREForm q).map .ax
      | 1 => some .botL
      | 2 =>
          let (ab, cd) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          let (c, d) := Nat.unpair cd
          match decodeREForm a, decodeREForm b, decodeSeqProofAux fuel c, decodeSeqProofAux fuel d with
          | some φ, some ψ, some p₁, some p₂ => some (.impL φ ψ p₁ p₂)
          | _, _, _, _ => none
      | 3 =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeREForm a, decodeREForm b, decodeSeqProofAux fuel c with
          | some φ, some ψ, some p => some (.impR φ ψ p)
          | _, _, _ => none
      | 4 =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeREForm a, decodeRETerm b, decodeSeqProofAux fuel c with
          | some φ, some t, some p => some (.allL φ t p)
          | _, _, _ => none
      | 5 =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeREForm a, decodeSeqProofAux fuel c with
          | some φ, some p => some (.allR φ b p)
          | _, _ => none
      | 6 =>
          let (a, bc) := Nat.unpair q
          let (b, c) := Nat.unpair bc
          match decodeREForm a, decodeSeqProofAux fuel b, decodeSeqProofAux fuel c with
          | some φ, some p₁, some p₂ => some (.cut φ p₁ p₂)
          | _, _, _ => none
      | 7 => (decodeRETerm q).map .eqRefl
      | 8 =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeRETerm a, decodeRETerm b, decodeSeqProofAux fuel c with
          | some s, some t, some p => some (.eqSymm s t p)
          | _, _, _ => none
      | 9 =>
          let (abc, d) := Nat.unpair q
          let (a, bc) := Nat.unpair abc
          let (b, c) := Nat.unpair bc
          match decodeRETerm a, decodeRETerm b, decodeRETerm c, decodeSeqProofAux fuel d with
          | some r, some s, some t, some p => some (.eqTrans r s t p)
          | _, _, _, _ => none
      | 10 =>
          let (abcd, e) := Nat.unpair q
          let (ab, cd) := Nat.unpair abcd
          let (a, b) := Nat.unpair ab
          let (c, d) := Nat.unpair cd
          match decodeRETerm a, decodeRETerm b, decodeRETerm c, decodeRETerm d, decodeSeqProofAux fuel e with
          | some s₁, some t₁, some s₂, some t₂, some p => some (.eqCongAdd s₁ t₁ s₂ t₂ p)
          | _, _, _, _, _ => none
      | 11 =>
          let (abcd, e) := Nat.unpair q
          let (ab, cd) := Nat.unpair abcd
          let (a, b) := Nat.unpair ab
          let (c, d) := Nat.unpair cd
          match decodeRETerm a, decodeRETerm b, decodeRETerm c, decodeRETerm d, decodeSeqProofAux fuel e with
          | some s₁, some t₁, some s₂, some t₂, some p => some (.eqCongMul s₁ t₁ s₂ t₂ p)
          | _, _, _, _, _ => none
      | 12 =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeRETerm a, decodeRETerm b, decodeSeqProofAux fuel c with
          | some s, some t, some p => some (.eqCongNeg s t p)
          | _, _, _ => none
      | 13 =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeRETerm a, decodeRETerm b, decodeSeqProofAux fuel c with
          | some s, some t, some p => some (.eqCongExp s t p)
          | _, _, _ => none
      | 14 =>
          let (a, b) := Nat.unpair q
          (decodeSeqProofAux fuel b).map (.axiomL a)
      | _ =>
          let (ab, c) := Nat.unpair q
          let (a, b) := Nat.unpair ab
          match decodeFormList a, decodeFormList b, decodeSeqProofAux fuel c with
          | some Γ', some Δ', some p => some (.weaken Γ' Δ' p)
          | _, _, _ => none

def decodeSeqProof (n : ℕ) : Option SeqProof := decodeSeqProofAux (n + 1) n

lemma decodeSeqProofAux_encode (p : SeqProof) :
    ∀ fuel, encodeSeqProof p < fuel → decodeSeqProofAux fuel (encodeSeqProof p) = some p := by
  induction p with
  | ax φ =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof, decodeSeqProofAux]
      rw [Nat.mul_div_right _ (by omega), Nat.mul_mod_right, decodeREForm_encode]; rfl
  | botL => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | impL φ ψ p₁ p₂ ih1 ih2 =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ))
          (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) + 2) / 16 =
          Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ))
          (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) + 2) % 16 = 2 := by omega
      have h1 : encodeSeqProof p₁ < f := by
        have := Nat.left_le_pair (encodeSeqProof p₁) (encodeSeqProof p₂)
        have := Nat.right_le_pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂))
        omega
      have h2 : encodeSeqProof p₂ < f := by
        have := Nat.right_le_pair (encodeSeqProof p₁) (encodeSeqProof p₂)
        have := Nat.right_le_pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂))
        omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeREForm_encode, ih1 f h1, ih2 f h2]
  | impR φ ψ p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (encodeSeqProof p) + 3) / 16 =
          Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (encodeSeqProof p) + 3) % 16 = 3 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeREForm φ) (encodeREForm ψ)) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeREForm_encode, ih f h1]
  | allL φ t p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeRETerm t)) (encodeSeqProof p) + 4) / 16 =
          Nat.pair (Nat.pair (encodeREForm φ) (encodeRETerm t)) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeREForm φ) (encodeRETerm t)) (encodeSeqProof p) + 4) % 16 = 4 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeREForm φ) (encodeRETerm t)) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeREForm_encode, decodeRETerm_encode, ih f h1]
  | allR φ c p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeREForm φ) c) (encodeSeqProof p) + 5) / 16 =
          Nat.pair (Nat.pair (encodeREForm φ) c) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeREForm φ) c) (encodeSeqProof p) + 5) % 16 = 5 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeREForm φ) c) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeREForm_encode, ih f h1]
  | cut φ p₁ p₂ ih1 ih2 =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (encodeREForm φ) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) + 6) / 16 =
          Nat.pair (encodeREForm φ) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) := by omega
      have hr : (16 * Nat.pair (encodeREForm φ) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂)) + 6) % 16 = 6 := by omega
      have h1 : encodeSeqProof p₁ < f := by
        have := Nat.left_le_pair (encodeSeqProof p₁) (encodeSeqProof p₂)
        have := Nat.right_le_pair (encodeREForm φ) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂))
        omega
      have h2 : encodeSeqProof p₂ < f := by
        have := Nat.right_le_pair (encodeSeqProof p₁) (encodeSeqProof p₂)
        have := Nat.right_le_pair (encodeREForm φ) (Nat.pair (encodeSeqProof p₁) (encodeSeqProof p₂))
        omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeREForm_encode, ih1 f h1, ih2 f h2]
  | eqRefl t =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * encodeRETerm t + 7) / 16 = encodeRETerm t := by omega
      have hr : (16 * encodeRETerm t + 7) % 16 = 7 := by omega
      simp only [decodeSeqProofAux, hq, hr, decodeRETerm_encode, Option.map_some]
  | eqSymm s t p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 8) / 16 =
          Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 8) % 16 = 8 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode, ih f h1]
  | eqTrans r s t p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeRETerm r) (Nat.pair (encodeRETerm s) (encodeRETerm t)))
          (encodeSeqProof p) + 9) / 16 =
          Nat.pair (Nat.pair (encodeRETerm r) (Nat.pair (encodeRETerm s) (encodeRETerm t))) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeRETerm r) (Nat.pair (encodeRETerm s) (encodeRETerm t)))
          (encodeSeqProof p) + 9) % 16 = 9 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeRETerm r) (Nat.pair (encodeRETerm s) (encodeRETerm t))) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode, ih f h1]
  | eqCongAdd s₁ t₁ s₂ t₂ p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) + 10) / 16 =
          Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) + 10) % 16 = 10 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode, ih f h1]
  | eqCongMul s₁ t₁ s₂ t₂ p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) + 11) / 16 =
          Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p) + 11) % 16 = 11 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (Nat.pair (encodeRETerm s₁) (encodeRETerm t₁))
          (Nat.pair (encodeRETerm s₂) (encodeRETerm t₂))) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode, ih f h1]
  | eqCongNeg s t p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 12) / 16 =
          Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 12) % 16 = 12 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode, ih f h1]
  | eqCongExp s t p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 13) / 16 =
          Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p) + 13) % 16 = 13 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeRETerm s) (encodeRETerm t)) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeRETerm_encode, ih f h1]
  | axiomL idx p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair idx (encodeSeqProof p) + 14) / 16 = Nat.pair idx (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair idx (encodeSeqProof p) + 14) % 16 = 14 := by omega
      have h1 : encodeSeqProof p < f := by have := Nat.right_le_pair idx (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, ih f h1, Option.map_some]
  | weaken Γ' Δ' p ih =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeSeqProof] at hf ⊢
      have hq : (16 * Nat.pair (Nat.pair (encodeFormList Γ') (encodeFormList Δ')) (encodeSeqProof p) + 15) / 16 =
          Nat.pair (Nat.pair (encodeFormList Γ') (encodeFormList Δ')) (encodeSeqProof p) := by omega
      have hr : (16 * Nat.pair (Nat.pair (encodeFormList Γ') (encodeFormList Δ')) (encodeSeqProof p) + 15) % 16 = 15 := by omega
      have h1 : encodeSeqProof p < f := by
        have := Nat.right_le_pair (Nat.pair (encodeFormList Γ') (encodeFormList Δ')) (encodeSeqProof p); omega
      simp only [decodeSeqProofAux, hq, hr, Nat.unpair_pair, decodeFormList_encode, ih f h1]

lemma decodeSeqProof_encode (p : SeqProof) : decodeSeqProof (encodeSeqProof p) = some p :=
  decodeSeqProofAux_encode p _ (Nat.lt_succ_self _)

/-! ## Section 5: Gödel's Completeness Theorem for `SeqProof` -/

/-- Maximum free variable index across a list of formulas. -/
def listMaxFVar (l : List REForm) : ℕ :=
  l.foldl (fun acc φ => max acc φ.maxFVar) 0

lemma listMaxFVar_ge (l : List REForm) (φ : REForm) (hφ : φ ∈ l) : φ.maxFVar ≤ listMaxFVar l := by
  have haux : ∀ (l : List REForm) (init : ℕ),
      init ≤ l.foldl (fun acc ψ => max acc ψ.maxFVar) init ∧
      ∀ ψ ∈ l, ψ.maxFVar ≤ l.foldl (fun acc ψ => max acc ψ.maxFVar) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a tl ih =>
        intro init; obtain ⟨h1, h2⟩ := ih (max init a.maxFVar)
        refine ⟨le_trans (le_max_left _ _) h1, fun ψ hψ => ?_⟩
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 ψ hψ'
  exact (haux l 0).2 φ hφ

lemma list_any_hasFVar_false {l : List REForm} {c : ℕ} (hc : listMaxFVar l ≤ c) :
    l.any (·.hasFVar c) = false := by
  by_contra h
  obtain ⟨φ, hφ, hfv⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false h)
  have hle : φ.maxFVar ≤ c := le_trans (listMaxFVar_ge l φ hφ) hc
  rw [REForm.hasFVar_eq_false_of_maxFVar_le φ hle] at hfv
  exact Bool.noConfusion hfv

/-- **Gödel's Completeness Theorem** for `SeqProof`:
If `φ` is a sentence (`lcAt 0 = true`) that holds in every nonempty `ringUnaryLang.Structure M`
satisfying all axioms `ax`, then `Provable ax [] [φ]`. -/
theorem SeqProof.complete {ax : ℕ → Option REForm}
    (hax_lc : ∀ idx ψ, ax idx = some ψ → ψ.lcAt 0 = true)
    (φ₀ : REForm) (hφ₀_lc : φ₀.lcAt 0 = true)
    (hvalid : ∀ (M : Type) [Nonempty M] [ringUnaryLang.Structure M] (fenv : ℕ → M),
      (∀ idx ψ, ax idx = some ψ → ψ.eval fenv []) → φ₀.eval fenv []) :
    Provable ax [] [φ₀] := by
  classical
  by_contra hunprov
  -- Build a maximal unprovable Henkin chain `(Γ n, Δ n)` starting at `([], [φ₀])`:
  let step (st : List REForm × List REForm) (n : ℕ) : List REForm × List REForm :=
    match decodeREForm n with
    | none => st
    | some ψ =>
        if hlc : ψ.lcAt 0 = true then
          if Provable ax (ψ :: st.1) st.2 then
            -- Put `ψ` in `Δ`; if `ψ = .all χ`, also add witness `χ.openAt 0 (.fvar c)` for fresh `c`!
            match ψ with
            | .all χ =>
                let c := max (listMaxFVar st.1) (listMaxFVar (REForm.all χ :: st.2))
                (st.1, χ.openAt 0 (.fvar c) :: .all χ :: st.2)
            | _ => (st.1, ψ :: st.2)
          else
            (ψ :: st.1, st.2)
        else st
  let chain : ℕ → List REForm × List REForm := fun n =>
    Nat.rec ([], [φ₀]) (fun k st => step st k) n
  have hchain_unprov : ∀ n, ¬ Provable ax (chain n).1 (chain n).2 := by
    intro n; induction n with
    | zero => exact hunprov
    | succ k ih =>
        change ¬ Provable ax (step (chain k) k).1 (step (chain k) k).2
        dsimp only [step]
        cases hdec : decodeREForm k with
        | none => exact ih
        | some ψ =>
            dsimp only
            split_ifs with hlc hprov
            · cases ψ with
              | all χ =>
                  intro h
                  apply ih
                  set c := max (listMaxFVar (chain k).1) (listMaxFVar (REForm.all χ :: (chain k).2))
                  have h_all : Provable ax (chain k).1 (.all χ :: (chain k).2) := by
                    obtain ⟨p, hp⟩ := h
                    refine ⟨.allR χ c p, ?_⟩
                    simp only [SeqProof.check, Bool.and_eq_true, Bool.not_eq_true',
                      List.contains_eq_mem, decide_eq_true_eq]
                    refine ⟨⟨⟨List.mem_cons_self .., list_any_hasFVar_false (le_max_left _ _)⟩,
                      list_any_hasFVar_false (le_max_right _ _)⟩, hp⟩
                  obtain ⟨p1, hp1⟩ := h_all
                  obtain ⟨p2, hp2⟩ := hprov
                  exact ⟨.cut (.all χ) p1 p2, by simp [SeqProof.check, hp1, hp2]⟩
              | bot =>
                  intro h; apply ih
                  obtain ⟨p1, hp1⟩ := h; obtain ⟨p2, hp2⟩ := hprov
                  exact ⟨.cut .bot p1 p2, by simp [SeqProof.check, hp1, hp2]⟩
              | eq s t =>
                  intro h; apply ih
                  obtain ⟨p1, hp1⟩ := h; obtain ⟨p2, hp2⟩ := hprov
                  exact ⟨.cut (.eq s t) p1 p2, by simp [SeqProof.check, hp1, hp2]⟩
              | imp φ₁ φ₂ =>
                  intro h; apply ih
                  obtain ⟨p1, hp1⟩ := h; obtain ⟨p2, hp2⟩ := hprov
                  exact ⟨.cut (.imp φ₁ φ₂) p1 p2, by simp [SeqProof.check, hp1, hp2]⟩
            · exact hprov
            · exact ih
  have hchain_mono : ∀ {m n : ℕ}, m ≤ n →
      (∀ x ∈ (chain m).1, x ∈ (chain n).1) ∧ (∀ x ∈ (chain m).2, x ∈ (chain n).2) := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨fun _ h => h, fun _ h => h⟩
    | @step k _ ih =>
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hx' := ih.1 x hx
          change x ∈ (step (chain k) k).1
          dsimp only [step]
          cases decodeREForm k with
          | none => exact hx'
          | some ψ =>
              dsimp only
              split_ifs
              · cases ψ <;> exact hx'
              · exact List.mem_cons_of_mem _ hx'
              · exact hx'
        · have hx' := ih.2 x hx
          change x ∈ (step (chain k) k).2
          dsimp only [step]
          cases decodeREForm k with
          | none => exact hx'
          | some ψ =>
              dsimp only
              split_ifs
              · cases ψ with
                | all χ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')
                | bot | eq _ _ | imp _ _ => exact List.mem_cons_of_mem _ hx'
              · exact hx'
              · exact hx'
  -- Limit sets `Γ_∞` and `Δ_∞`:
  let Γ_inf (ψ : REForm) : Prop := ∃ n, ψ ∈ (chain n).1
  let Δ_inf (ψ : REForm) : Prop := ∃ n, ψ ∈ (chain n).2
  have hdisj : ∀ ψ, ¬ (Γ_inf ψ ∧ Δ_inf ψ) := by
    rintro ψ ⟨⟨n₁, h1⟩, ⟨n₂, h2⟩⟩
    have h1' := (hchain_mono (le_max_left n₁ n₂)).1 ψ h1
    have h2' := (hchain_mono (le_max_right n₁ n₂)).2 ψ h2
    exact hchain_unprov (max n₁ n₂) ⟨.ax ψ, by simp [SeqProof.check, List.contains_eq_mem, h1', h2']⟩
  have htotal : ∀ ψ, ψ.lcAt 0 = true → Γ_inf ψ ∨ Δ_inf ψ := by
    intro ψ hlc
    let k := encodeREForm ψ
    have hdec : decodeREForm k = some ψ := decodeREForm_encode ψ
    have hstep : chain (k + 1) = step (chain k) k := rfl
    by_cases hprov : Provable ax (ψ :: (chain k).1) (chain k).2
    · right; refine ⟨k + 1, ?_⟩
      rw [hstep]; dsimp only [step]; rw [hdec]; dsimp only; rw [dif_pos hlc, if_pos hprov]
      cases ψ with
      | all χ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      | bot | eq _ _ | imp _ _ => exact List.mem_cons_self ..
    · left; refine ⟨k + 1, ?_⟩
      rw [hstep]; dsimp only [step]; rw [hdec]; dsimp only; rw [dif_pos hlc, if_neg hprov]
      exact List.mem_cons_self ..
  -- Closure properties of `Γ_inf`:
  have hnot_bot : ¬ Γ_inf .bot := by
    rintro ⟨n, hn⟩
    exact hchain_unprov n ⟨.botL, by simp [SeqProof.check, List.contains_eq_mem, hn]⟩
  have h_imp_iff : ∀ φ ψ, φ.lcAt 0 = true → ψ.lcAt 0 = true →
      (Γ_inf (.imp φ ψ) ↔ (Γ_inf φ → Γ_inf ψ)) := by
    intro φ ψ hφ hψ
    constructor
    · rintro ⟨n₁, h1⟩ ⟨n₂, h2⟩
      rcases htotal ψ hψ with hψG | ⟨n₃, h3⟩
      · exact hψG
      · exfalso
        have h1' := (hchain_mono (le_max_left n₁ (max n₂ n₃))).1 _ h1
        have h2' := (hchain_mono (le_trans (le_max_left n₂ n₃) (le_max_right n₁ _))).1 _ h2
        have h3' := (hchain_mono (le_trans (le_max_right n₂ n₃) (le_max_right n₁ _))).2 _ h3
        exact hchain_unprov (max n₁ (max n₂ n₃)) ⟨.impL φ ψ (.ax φ) (.ax ψ), by simp [SeqProof.check, List.contains_eq_mem, h1', h2', h3']⟩
    · intro himp
      rcases htotal (.imp φ ψ) (by simp [REForm.lcAt, hφ, hψ]) with hG | ⟨n₁, h1⟩
      · exact hG
      · exfalso
        rcases htotal φ hφ with hφG | ⟨n₂, h2⟩
        · obtain ⟨n₃, h3⟩ := himp hφG
          have h1' := (hchain_mono (le_max_left n₁ n₃)).2 _ h1
          have h3' := (hchain_mono (le_max_right n₁ n₃)).1 _ h3
          exact hchain_unprov (max n₁ n₃) ⟨.impR φ ψ (.ax ψ), by simp [SeqProof.check, List.contains_eq_mem, h1', h3']⟩
        · have h1' := (hchain_mono (le_max_left n₁ n₂)).2 _ h1
          have h2' := (hchain_mono (le_max_right n₁ n₂)).2 _ h2
          exact hchain_unprov (max n₁ n₂) ⟨.impR φ ψ (.ax φ), by simp [SeqProof.check, List.contains_eq_mem, h1', h2']⟩
  have h_all_iff : ∀ χ, χ.lcAt 1 = true →
      (Γ_inf (.all χ) ↔ ∀ t : RETerm, t.lcAt 0 = true → Γ_inf (χ.openAt 0 t)) := by
    intro χ hχ
    constructor
    · rintro ⟨n₁, h1⟩ t ht
      rcases htotal (χ.openAt 0 t) (REForm.lcAt_openAt ht χ 0 hχ) with hG | ⟨n₂, h2⟩
      · exact hG
      · exfalso
        have h1' := (hchain_mono (le_max_left n₁ n₂)).1 _ h1
        have h2' := (hchain_mono (le_max_right n₁ n₂)).2 _ h2
        exact hchain_unprov (max n₁ n₂) ⟨.allL χ t (.ax (χ.openAt 0 t)), by simp [SeqProof.check, List.contains_eq_mem, h1', h2', ht]⟩
    · intro hall
      rcases htotal (.all χ) hχ with hG | hD
      · exact hG
      · exfalso
        let k := encodeREForm (.all χ)
        have hdec : decodeREForm k = some (.all χ) := decodeREForm_encode (.all χ)
        have hprov : Provable ax (.all χ :: (chain k).1) (chain k).2 := by
          by_contra hnp
          have hχ0 : (REForm.all χ).lcAt 0 = true := hχ
          have h1 : Γ_inf (.all χ) := ⟨k + 1, by
            change REForm.all χ ∈ (step (chain k) k).1
            dsimp only [step]; rw [hdec]; dsimp only; rw [dif_pos hχ0, if_neg hnp]; exact List.mem_cons_self ..⟩
          exact hdisj _ ⟨h1, hD⟩
        set c := max (listMaxFVar (chain k).1) (listMaxFVar (REForm.all χ :: (chain k).2))
        have hχ0 : (REForm.all χ).lcAt 0 = true := hχ
        have hwit_D : Δ_inf (χ.openAt 0 (.fvar c)) := ⟨k + 1, by
          change χ.openAt 0 (.fvar c) ∈ (step (chain k) k).2
          dsimp only [step]; rw [hdec]; dsimp only; rw [dif_pos hχ0, if_pos hprov]; exact List.mem_cons_self ..⟩
        exact hdisj _ ⟨hall (.fvar c) rfl, hwit_D⟩
  -- Term model `M = Quotient (~)` on locally closed terms `{ t : RETerm // t.lcAt 0 = true }`:
  let LCTerm := { t : RETerm // t.lcAt 0 = true }
  let rel (s t : LCTerm) : Prop := Γ_inf (.eq s.1 t.1)
  have hrel_refl : ∀ t : LCTerm, rel t t := by
    intro t
    rcases htotal (.eq t.1 t.1) (by simp [REForm.lcAt, t.2]) with hG | ⟨n, hn⟩
    · exact hG
    · exact False.elim (hchain_unprov n ⟨.eqRefl t.1, by simp [SeqProof.check, List.contains_eq_mem, hn]⟩)
  have hrel_symm : ∀ {s t : LCTerm}, rel s t → rel t s := by
    rintro s t ⟨n₁, h1⟩
    rcases htotal (.eq t.1 s.1) (by simp [REForm.lcAt, s.2, t.2]) with hG | ⟨n₂, h2⟩
    · exact hG
    · exfalso
      exact hchain_unprov (max n₁ n₂) ⟨.eqSymm s.1 t.1 (.ax (.eq t.1 s.1)), by
        simp [SeqProof.check, List.contains_eq_mem, (hchain_mono (le_max_left n₁ n₂)).1 _ h1,
              (hchain_mono (le_max_right n₁ n₂)).2 _ h2]⟩
  have hrel_trans : ∀ {r s t : LCTerm}, rel r s → rel s t → rel r t := by
    rintro r s t ⟨n₁, h1⟩ ⟨n₂, h2⟩
    rcases htotal (.eq r.1 t.1) (by simp [REForm.lcAt, r.2, t.2]) with hG | ⟨n₃, h3⟩
    · exact hG
    · exfalso
      exact hchain_unprov (max n₁ (max n₂ n₃)) ⟨.eqTrans r.1 s.1 t.1 (.ax (.eq r.1 t.1)), by
        simp [SeqProof.check, List.contains_eq_mem, (hchain_mono (le_max_left n₁ _)).1 _ h1,
              (hchain_mono (le_trans (le_max_left n₂ n₃) (le_max_right n₁ _))).1 _ h2,
              (hchain_mono (le_trans (le_max_right n₂ n₃) (le_max_right n₁ _))).2 _ h3]⟩
  let stoid : Setoid LCTerm := ⟨rel, ⟨hrel_refl, hrel_symm, hrel_trans⟩⟩
  let M : Type := Quotient stoid
  haveI : Nonempty M := ⟨Quotient.mk stoid ⟨.zero, rfl⟩⟩
  have hcong_add : ∀ {s₁ t₁ s₂ t₂ : LCTerm}, rel s₁ t₁ → rel s₂ t₂ →
      rel ⟨.add s₁.1 s₂.1, by simp [RETerm.lcAt, s₁.2, s₂.2]⟩
          ⟨.add t₁.1 t₂.1, by simp [RETerm.lcAt, t₁.2, t₂.2]⟩ := by
    rintro s₁ t₁ s₂ t₂ ⟨n₁, h1⟩ ⟨n₂, h2⟩
    rcases htotal (.eq (.add s₁.1 s₂.1) (.add t₁.1 t₂.1)) (by simp [REForm.lcAt, RETerm.lcAt, s₁.2, s₂.2, t₁.2, t₂.2]) with hG | ⟨n₃, h3⟩
    · exact hG
    · exfalso
      exact hchain_unprov (max n₁ (max n₂ n₃)) ⟨.eqCongAdd s₁.1 t₁.1 s₂.1 t₂.1 (.ax (.eq (.add s₁.1 s₂.1) (.add t₁.1 t₂.1))), by
        simp [SeqProof.check, List.contains_eq_mem, (hchain_mono (le_max_left n₁ _)).1 _ h1,
              (hchain_mono (le_trans (le_max_left n₂ n₃) (le_max_right n₁ _))).1 _ h2,
              (hchain_mono (le_trans (le_max_right n₂ n₃) (le_max_right n₁ _))).2 _ h3]⟩
  have hcong_mul : ∀ {s₁ t₁ s₂ t₂ : LCTerm}, rel s₁ t₁ → rel s₂ t₂ →
      rel ⟨.mul s₁.1 s₂.1, by simp [RETerm.lcAt, s₁.2, s₂.2]⟩
          ⟨.mul t₁.1 t₂.1, by simp [RETerm.lcAt, t₁.2, t₂.2]⟩ := by
    rintro s₁ t₁ s₂ t₂ ⟨n₁, h1⟩ ⟨n₂, h2⟩
    rcases htotal (.eq (.mul s₁.1 s₂.1) (.mul t₁.1 t₂.1)) (by simp [REForm.lcAt, RETerm.lcAt, s₁.2, s₂.2, t₁.2, t₂.2]) with hG | ⟨n₃, h3⟩
    · exact hG
    · exfalso
      exact hchain_unprov (max n₁ (max n₂ n₃)) ⟨.eqCongMul s₁.1 t₁.1 s₂.1 t₂.1 (.ax (.eq (.mul s₁.1 s₂.1) (.mul t₁.1 t₂.1))), by
        simp [SeqProof.check, List.contains_eq_mem, (hchain_mono (le_max_left n₁ _)).1 _ h1,
              (hchain_mono (le_trans (le_max_left n₂ n₃) (le_max_right n₁ _))).1 _ h2,
              (hchain_mono (le_trans (le_max_right n₂ n₃) (le_max_right n₁ _))).2 _ h3]⟩
  have hcong_neg : ∀ {s t : LCTerm}, rel s t →
      rel ⟨.neg s.1, s.2⟩ ⟨.neg t.1, t.2⟩ := by
    rintro s t ⟨n₁, h1⟩
    rcases htotal (.eq (.neg s.1) (.neg t.1)) (by simp [REForm.lcAt, RETerm.lcAt, s.2, t.2]) with hG | ⟨n₂, h2⟩
    · exact hG
    · exfalso
      exact hchain_unprov (max n₁ n₂) ⟨.eqCongNeg s.1 t.1 (.ax (.eq (.neg s.1) (.neg t.1))), by
        simp [SeqProof.check, List.contains_eq_mem, (hchain_mono (le_max_left n₁ n₂)).1 _ h1,
              (hchain_mono (le_max_right n₁ n₂)).2 _ h2]⟩
  have hcong_exp : ∀ {s t : LCTerm}, rel s t →
      rel ⟨.exp s.1, s.2⟩ ⟨.exp t.1, t.2⟩ := by
    rintro s t ⟨n₁, h1⟩
    rcases htotal (.eq (.exp s.1) (.exp t.1)) (by simp [REForm.lcAt, RETerm.lcAt, s.2, t.2]) with hG | ⟨n₂, h2⟩
    · exact hG
    · exfalso
      exact hchain_unprov (max n₁ n₂) ⟨.eqCongExp s.1 t.1 (.ax (.eq (.exp s.1) (.exp t.1))), by
        simp [SeqProof.check, List.contains_eq_mem, (hchain_mono (le_max_left n₁ n₂)).1 _ h1,
              (hchain_mono (le_max_right n₁ n₂)).2 _ h2]⟩
  letI instM : ringUnaryLang.Structure M :=
    { funMap := fun
        | RingUnaryFunc.zero, _ => Quotient.mk stoid ⟨.zero, rfl⟩
        | RingUnaryFunc.one, _ => Quotient.mk stoid ⟨.one, rfl⟩
        | RingUnaryFunc.add, v =>
            Quotient.liftOn₂ (v 0) (v 1)
              (fun s t => Quotient.mk stoid ⟨.add s.1 t.1, by simp [RETerm.lcAt, s.2, t.2]⟩)
              (fun _ _ _ _ h1 h2 => Quotient.sound (hcong_add h1 h2))
        | RingUnaryFunc.mul, v =>
            Quotient.liftOn₂ (v 0) (v 1)
              (fun s t => Quotient.mk stoid ⟨.mul s.1 t.1, by simp [RETerm.lcAt, s.2, t.2]⟩)
              (fun _ _ _ _ h1 h2 => Quotient.sound (hcong_mul h1 h2))
        | RingUnaryFunc.neg, v =>
            Quotient.liftOn (v 0)
              (fun s => Quotient.mk stoid ⟨.neg s.1, s.2⟩)
              (fun _ _ h => Quotient.sound (hcong_neg h))
        | RingUnaryFunc.f, v =>
            Quotient.liftOn (v 0)
              (fun s => Quotient.mk stoid ⟨.exp s.1, s.2⟩)
              (fun _ _ h => Quotient.sound (hcong_exp h))
      RelMap := fun r => Empty.elim r }
  let fenvM : ℕ → M := fun c => Quotient.mk stoid ⟨.fvar c, rfl⟩
  have heval_term : ∀ (t : RETerm) (ht : t.lcAt 0 = true),
      t.eval fenvM [] = Quotient.mk stoid ⟨t, ht⟩ := by
    intro t; induction t with
    | bvar i => intro h; simp [RETerm.lcAt] at h
    | fvar c => intro _; rfl
    | zero => intro _; rfl
    | one => intro _; rfl
    | add s t ihs iht =>
        intro h; simp only [RETerm.lcAt, Bool.and_eq_true] at h
        change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add ![s.eval fenvM [], t.eval fenvM [] ] = _
        rw [ihs h.1, iht h.2]; rfl
    | mul s t ihs iht =>
        intro h; simp only [RETerm.lcAt, Bool.and_eq_true] at h
        change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul ![s.eval fenvM [], t.eval fenvM [] ] = _
        rw [ihs h.1, iht h.2]; rfl
    | neg s ihs =>
        intro h
        change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg ![s.eval fenvM [] ] = _
        rw [ihs h]; rfl
    | exp s ihs =>
        intro h
        change Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f ![s.eval fenvM [] ] = _
        rw [ihs h]; rfl
  -- Truth Lemma by strong induction on `ψ.size`:
  have htruth : ∀ (n : ℕ) (ψ : REForm), ψ.size ≤ n → ψ.lcAt 0 = true →
      (ψ.eval fenvM [] ↔ Γ_inf ψ) := by
    intro n; induction n with
    | zero => intro ψ hsz; cases ψ <;> simp [REForm.size] at hsz
    | succ m ih =>
        intro ψ hsz hlc
        cases ψ with
        | bot => exact ⟨False.elim, hnot_bot⟩
        | eq s t =>
            simp only [REForm.lcAt, Bool.and_eq_true] at hlc
            simp only [REForm.eval, heval_term s hlc.1, heval_term t hlc.2]
            exact Quotient.eq (r := stoid)
        | imp φ₁ φ₂ =>
            simp only [REForm.size] at hsz
            simp only [REForm.lcAt, Bool.and_eq_true] at hlc
            simp only [REForm.eval, ih φ₁ (by omega) hlc.1, ih φ₂ (by omega) hlc.2]
            exact (h_imp_iff φ₁ φ₂ hlc.1 hlc.2).symm
        | all χ =>
            simp only [REForm.size] at hsz
            simp only [REForm.lcAt] at hlc
            rw [h_all_iff χ hlc]
            simp only [REForm.eval]
            constructor
            · intro hx t ht
              have hopen := REForm.eval_openAt (M := M) (fenv := fenvM) ht χ []
              have hev : (χ.openAt 0 t).eval fenvM [] := hopen.mpr (by simpa using hx (t.eval fenvM []))
              exact (ih (χ.openAt 0 t) (by rw [REForm.size_openAt]; omega) (REForm.lcAt_openAt ht χ 0 hlc)).mp hev
            · intro hall x
              obtain ⟨⟨t, ht⟩, rfl⟩ := Quotient.exists_rep x
              have hopen := REForm.eval_openAt (M := M) (fenv := fenvM) ht χ []
              have hev := (ih (χ.openAt 0 t) (by rw [REForm.size_openAt]; omega) (REForm.lcAt_openAt ht χ 0 hlc)).mpr (hall t ht)
              have h1 := hopen.mp hev
              simpa only [List.nil_append, heval_term t ht] using h1
  -- Every axiom in `ax` is in `Γ_inf`, hence holds in `M` at `fenvM`!
  have hax_M : ∀ idx ψ, ax idx = some ψ → ψ.eval fenvM [] := by
    intro idx ψ hψ
    have hlc := hax_lc idx ψ hψ
    rw [htruth ψ.size ψ le_rfl hlc]
    rcases htotal ψ hlc with hG | ⟨n, hn⟩
    · exact hG
    · exact False.elim (hchain_unprov n ⟨.axiomL idx (.ax ψ), by
        simp [SeqProof.check, hψ, hn]⟩)
  have hφ₀_M : φ₀.eval fenvM [] := hvalid M fenvM hax_M
  have hφ₀_G : Γ_inf φ₀ := (htruth φ₀.size φ₀ le_rfl hφ₀_lc).mp hφ₀_M
  have hφ₀_D : Δ_inf φ₀ := ⟨0, List.mem_cons_self ..⟩
  exact hdisj φ₀ ⟨hφ₀_G, hφ₀_D⟩

end FODecide.RealExp
