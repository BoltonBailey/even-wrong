module

public import NotWrong.Tactics.Procedures.RealExpAxioms
public import NotWrong.Tactics.Procedures.RealExpCurve
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Existential Completeness of `mwAxioms` under Real Schanuel's Conjecture

This module proves Part A of Macintyre–Wilkie (1996): assuming Real Schanuel's Conjecture,
every existential `ringUnaryLang` sentence (in our concrete `REForm` representation) that is
true in `(ℝ, Real.exp)` is true in every model `M` of `mwAxioms`.

The proof proceeds in four clean stages:
1. **Model extraction**: any structure `M` satisfying `mwAxioms` carries a `Field`, `LinearOrder`,
   `IsStrictOrderedRing`, and exponential function `expM : M → M` agreeing with `RETerm.eval` and
   `ExpPoly.evalM`, and satisfies every passing `KantorovichCert`.
2. **`ℚ`-basis reduction**: any real solution `a : Fin n → ℝ` of an `ExpPoly` system `(eqs, ineqs)`
   is expressed as `a i = ∑ j, c i j * b j` (`c i j : ℤ`) for a `ℚ`-linearly independent
   `b : Fin r → ℝ`. Clearing negative powers of `exp (b j) > 0` transforms `(eqs, ineqs)` into an
   `ExpPoly` system in `r` variables whose satisfaction in any `M ⊨ mwAxioms` yields a solution
   of the original system in `M`.
3. **Lexicographic induction**: induct on `(r, d)` where `r` is the number of `ℚ`-linearly
   independent variables and `d` is the maximum size of a `ℚ`-algebraically independent subset of
   `(b, exp b)`. By `RealSchanuel`, `d ≥ r`, so `k = 2r - d ≤ r`.
   - If `rank J_exp(H)(b) < r`, `exists_curve_trdeg_drop` yields a solution with strictly smaller
     transcendence degree `< d` (so either `r' < r` or `r' = r ∧ d' < d`).
   - If `rank J_exp(H)(b) = r`, then `k = r` and `det J_exp(H)(b) ≠ 0`, so
     `checkKantorovichBox_complete` produces a passing `KantorovichCert` whose `certSentence` is
     in `mwAxioms` and implies `(eqs, ineqs)` in every `M ⊨ mwAxioms`.
4. **Flattening quantifier-free `REForm`s**: any existential sentence `∃ x₁ … xₙ, ψ(x)` true in
   `ℝ` reduces to a single `(m, eqs, ineqs)` `ExpPoly` system by extracting the true atomic
   literals at the real witness and flattening nested `exp` subterms via fresh variables.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial FODecide.Theories

/-- Real Schanuel's conjecture (same statement as `DecidableTheories.RealSchanuel`). -/
def RealSchanuelProp : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ), LinearIndependent ℚ x →
    ∃ s : Finset (Fin n ⊕ Fin n), s.card = n ∧
      AlgebraicIndependent ℚ fun i : s => Sum.elim x (Real.exp ∘ x) i.1

/-! ## Section 1: Extracting Ordered Exponential Field Structure from `M ⊨ mwAxioms` -/

/-- A `ringUnaryLang`-structure `M` models `mwAxioms` if every axiom in `mwAxioms` evaluates
    to `True` under every free-variable environment. -/
def ModelsMW (M : Type*) [ringUnaryLang.Structure M] : Prop :=
  ∀ idx ψ, mwAxioms idx = some ψ → ∀ fenv : ℕ → M, ψ.eval fenv []

section ModelExtraction

variable {M : Type*} [ringUnaryLang.Structure M]

/-- Operations on `M` extracted from `ringUnaryLang.Structure M`. -/
def mZero : M := Structure.funMap (L := ringUnaryLang) RingUnaryFunc.zero ![]
def mOne : M := Structure.funMap (L := ringUnaryLang) RingUnaryFunc.one ![]
def mAdd (a b : M) : M := Structure.funMap (L := ringUnaryLang) RingUnaryFunc.add ![a, b]
def mMul (a b : M) : M := Structure.funMap (L := ringUnaryLang) RingUnaryFunc.mul ![a, b]
def mNeg (a : M) : M := Structure.funMap (L := ringUnaryLang) RingUnaryFunc.neg ![a]
def mExp (a : M) : M := Structure.funMap (L := ringUnaryLang) RingUnaryFunc.f ![a]

lemma core_holds_get (hM : ModelsMW M) (k : ℕ) (hk : k < coreAxioms.length) (fenv : ℕ → M) :
    (coreAxioms[k]).eval fenv [] := by
  obtain ⟨idx, hidx⟩ := coreAxiom_in_mwAxioms (List.getElem_mem hk)
  exact hM idx coreAxioms[k] hidx fenv

lemma m_add_assoc (hM : ModelsMW M) (a b c : M) : mAdd (mAdd a b) c = mAdd a (mAdd b c) :=
  (core_holds_get hM 0 (by decide) (fun _ => mZero)) c b a

lemma m_add_comm (hM : ModelsMW M) (a b : M) : mAdd a b = mAdd b a :=
  (core_holds_get hM 1 (by decide) (fun _ => mZero)) b a

lemma m_zero_add (hM : ModelsMW M) (a : M) : mAdd mZero a = a :=
  (core_holds_get hM 2 (by decide) (fun _ => mZero)) a

lemma m_add_neg (hM : ModelsMW M) (a : M) : mAdd a (mNeg a) = mZero :=
  (core_holds_get hM 3 (by decide) (fun _ => mZero)) a

lemma m_mul_assoc (hM : ModelsMW M) (a b c : M) : mMul (mMul a b) c = mMul a (mMul b c) :=
  (core_holds_get hM 4 (by decide) (fun _ => mZero)) c b a

lemma m_mul_comm (hM : ModelsMW M) (a b : M) : mMul a b = mMul b a :=
  (core_holds_get hM 5 (by decide) (fun _ => mZero)) b a

lemma m_one_mul (hM : ModelsMW M) (a : M) : mMul mOne a = a :=
  (core_holds_get hM 6 (by decide) (fun _ => mZero)) a

lemma m_left_distrib (hM : ModelsMW M) (a b c : M) :
    mMul a (mAdd b c) = mAdd (mMul a b) (mMul a c) :=
  (core_holds_get hM 7 (by decide) (fun _ => mZero)) c b a

lemma m_zero_ne_one (hM : ModelsMW M) : mZero (M := M) ≠ mOne :=
  core_holds_get hM 8 (by decide) (fun _ => mZero)

lemma m_exists_inv (hM : ModelsMW M) {a : M} (ha : a ≠ mZero) :
    ∃ b : M, mMul a b = mOne := by
  have h := core_holds_get hM 9 (by decide) (fun _ => mZero) a ha
  rwa [REForm.eval_ex] at h

lemma m_sq_or_neg_sq (hM : ModelsMW M) (a : M) :
    (∃ w : M, a = mMul w w) ∨ (∃ w : M, mNeg a = mMul w w) := by
  have h := core_holds_get hM 10 (by decide) (fun _ => mZero) a
  rwa [REForm.eval_or, REForm.eval_ex, REForm.eval_ex] at h

lemma m_sum_sq_eq_zero (hM : ModelsMW M) {a b : M}
    (hab : mAdd (mMul a a) (mMul b b) = mZero) : a = mZero :=
  core_holds_get hM 11 (by decide) (fun _ => mZero) b a hab

lemma m_sum_sq_is_sq (hM : ModelsMW M) (a b : M) :
    ∃ w : M, mAdd (mMul a a) (mMul b b) = mMul w w := by
  have h := core_holds_get hM 12 (by decide) (fun _ => mZero) b a
  rwa [REForm.eval_ex] at h

lemma m_exp_zero (hM : ModelsMW M) : mExp (mZero (M := M)) = mOne :=
  core_holds_get hM 13 (by decide) (fun _ => mZero)

lemma m_exp_add (hM : ModelsMW M) (a b : M) :
    mExp (mAdd a b) = mMul (mExp a) (mExp b) :=
  core_holds_get hM 14 (by decide) (fun _ => mZero) b a

lemma m_exp_pos_raw (hM : ModelsMW M) (a : M) :
    mExp a ≠ mZero ∧ ∃ w : M, mExp a = mMul w w := by
  have h := core_holds_get hM 15 (by decide) (fun _ => mZero) a
  rw [REForm.posForm, REForm.eval_and, REForm.eval_not, REForm.eval_ex] at h
  exact h

/-- Classical `CommRing` instance on any model `M ⊨ mwAxioms`. -/
noncomputable def mwCommRing (hM : ModelsMW M) : CommRing M :=
  letI : Zero M := ⟨mZero⟩
  letI : One M := ⟨mOne⟩
  letI : Add M := ⟨mAdd⟩
  letI : Mul M := ⟨mMul⟩
  letI : Neg M := ⟨mNeg⟩
  letI : Sub M := ⟨fun a b => mAdd a (mNeg b)⟩
  have hzero_mul : ∀ a : M, mMul mZero a = mZero := fun a => by
    have h1 : mAdd (mMul mZero a) (mMul mZero a) = mMul mZero a := by
      have := m_left_distrib hM a mZero mZero
      rw [m_zero_add hM] at this
      rw [m_mul_comm hM mZero a, ← this]
    have h2 := congr_arg (fun x => mAdd x (mNeg (mMul mZero a))) h1
    rw [m_add_assoc hM, m_add_neg hM, m_add_comm hM _ mZero, m_zero_add hM] at h2
    exact h2
  { zero := mZero
    one := mOne
    add := mAdd
    mul := mMul
    neg := mNeg
    sub := fun a b => mAdd a (mNeg b)
    sub_eq_add_neg := fun _ _ => rfl
    add_assoc := m_add_assoc hM
    zero_add := m_zero_add hM
    add_zero := fun a => by change mAdd a mZero = a; rw [m_add_comm hM, m_zero_add hM]
    add_comm := m_add_comm hM
    neg_add_cancel := fun a => by change mAdd (mNeg a) a = mZero; rw [m_add_comm hM, m_add_neg hM]
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := m_mul_assoc hM
    one_mul := m_one_mul hM
    mul_one := fun a => by change mMul a mOne = a; rw [m_mul_comm hM, m_one_mul hM]
    left_distrib := m_left_distrib hM
    right_distrib := fun a b c => by
      change mMul (mAdd a b) c = mAdd (mMul a c) (mMul b c)
      rw [m_mul_comm hM, m_left_distrib hM, m_mul_comm hM c a, m_mul_comm hM c b]
    zero_mul := hzero_mul
    mul_zero := fun a => by change mMul a mZero = mZero; rw [m_mul_comm hM]; exact hzero_mul a
    mul_comm := m_mul_comm hM }

/-- Classical `Field` instance on any model `M ⊨ mwAxioms`. -/
noncomputable def mwField (hM : ModelsMW M) : Field M :=
  letI : CommRing M := mwCommRing hM
  letI := Classical.decEq M
  let invFun : M → M := fun a =>
    if h : a = 0 then 0 else Classical.choose (m_exists_inv hM h)
  { toCommRing := mwCommRing hM
    inv := invFun
    mul_inv_cancel := fun a ha => by
      change mMul a (invFun a) = mOne
      simp only [invFun, dif_neg ha]
      exact Classical.choose_spec (m_exists_inv hM ha)
    inv_zero := by
      change invFun mZero = mZero
      exact dif_pos rfl
    exists_pair_ne := ⟨0, 1, m_zero_ne_one hM⟩
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- Classical `LinearOrder` instance on any model `M ⊨ mwAxioms`, where `a ≤ b ↔ ∃ w, b = a + w * w`. -/
noncomputable def mwLinearOrder (hM : ModelsMW M) : LinearOrder M :=
  letI : Field M := mwField hM
  let leRel : M → M → Prop := fun a b => ∃ w : M, b = a + w * w
  have hle_refl : ∀ a : M, leRel a a := fun a => ⟨0, by ring⟩
  have hle_trans : ∀ a b c : M, leRel a b → leRel b c → leRel a c := by
    rintro a b c ⟨w1, rfl⟩ ⟨w2, rfl⟩
    obtain ⟨w3, hw3⟩ := m_sum_sq_is_sq hM w1 w2
    refine ⟨w3, ?_⟩
    change a + w1 * w1 + w2 * w2 = a + w3 * w3
    have hw3' : w1 * w1 + w2 * w2 = w3 * w3 := hw3
    rw [add_assoc, hw3']
  have hle_antisymm : ∀ a b : M, leRel a b → leRel b a → a = b := by
    rintro a b ⟨w1, rfl⟩ ⟨w2, h2⟩
    have hsum : w1 * w1 + w2 * w2 = 0 := by
      have : a + (w1 * w1 + w2 * w2) = a + 0 := by
        calc a + (w1 * w1 + w2 * w2) = (a + w1 * w1) + w2 * w2 := by ring
        _ = a := h2.symm
        _ = a + 0 := by ring
      exact add_left_cancel this
    have hw1 : w1 = 0 := m_sum_sq_eq_zero hM hsum
    simp [hw1]
  have hle_total : ∀ a b : M, leRel a b ∨ leRel b a := by
    intro a b
    rcases m_sq_or_neg_sq hM (b - a) with ⟨w, hw⟩ | ⟨w, hw⟩
    · left; refine ⟨w, ?_⟩
      have hw' : b - a = w * w := hw
      calc b = a + (b - a) := by ring
      _ = a + w * w := by rw [hw']
    · right; refine ⟨w, ?_⟩
      have hw' : -(b - a) = w * w := hw
      calc a = b + -(b - a) := by ring
      _ = b + w * w := by rw [hw']
  letI : PartialOrder M :=
    { le := leRel
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm }
  { toPartialOrder := inferInstance
    le_total := hle_total
    toDecidableLE := Classical.decRel _ }

lemma mw_le_iff (hM : ModelsMW M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a ≤ b ↔ ∃ w : M, b = a + w * w := Iff.rfl

lemma mw_lt_iff (hM : ModelsMW M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a < b ↔ a ≠ b ∧ ∃ w : M, b = a + w * w := by
  letI := mwField hM; letI := mwLinearOrder hM
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

lemma mw_pos_iff (hM : ModelsMW M) (a : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    0 < a ↔ a ≠ 0 ∧ ∃ w : M, a = w * w := by
  letI := mwField hM; letI := mwLinearOrder hM
  rw [mw_lt_iff hM]
  constructor
  · rintro ⟨hne, w, hw⟩
    exact ⟨hne.symm, w, by simpa using hw⟩
  · rintro ⟨hne, w, hw⟩
    exact ⟨hne.symm, w, by simpa using hw⟩

/-- `IsStrictOrderedRing` instance on any model `M ⊨ mwAxioms`. -/
lemma mwIsStrictOrderedRing (hM : ModelsMW M) :
    letI := mwField hM; letI := mwLinearOrder hM
    IsStrictOrderedRing M := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI : IsOrderedAddMonoid M :=
    { add_le_add_left := fun a b hab c => by
        rw [mw_le_iff hM] at hab ⊢
        rcases hab with ⟨w, rfl⟩
        exact ⟨w, by ring⟩ }
  haveI : ZeroLEOneClass M := ⟨⟨1, by ring⟩⟩
  refine IsStrictOrderedRing.of_mul_pos ?_
  intro a b ha hb
  rw [mw_pos_iff hM] at ha hb ⊢
  rcases ha with ⟨ha0, wa, rfl⟩
  rcases hb with ⟨hb0, wb, rfl⟩
  exact ⟨mul_ne_zero ha0 hb0, wa * wb, by ring⟩

lemma mw_exp_pos (hM : ModelsMW M) (a : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    0 < mExp a := by
  letI := mwField hM; letI := mwLinearOrder hM
  rw [mw_pos_iff hM]
  exact m_exp_pos_raw hM a

lemma mw_exp_neg (hM : ModelsMW M) (a : M) :
    letI := mwField hM
    mExp (-a) = (mExp a)⁻¹ := by
  letI := mwField hM
  have h1 : mExp a * mExp (-a) = 1 := by
    change mMul (mExp a) (mExp (mNeg a)) = mOne
    rw [← m_exp_add hM, m_add_neg hM, m_exp_zero hM]
  have hne : mExp a ≠ 0 := (m_exp_pos_raw hM a).1
  exact (eq_inv_of_mul_eq_one_right h1)

lemma mw_exp_nsmul (hM : ModelsMW M) (k : ℕ) (a : M) :
    letI := mwField hM
    mExp ((k : M) * a) = (mExp a) ^ k := by
  letI := mwField hM
  induction k with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      exact m_exp_zero hM
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      change mExp (mAdd ((k : M) * a) a) = (mExp a) ^ k * mExp a
      rw [m_exp_add hM]
      exact congr_arg (fun z => mMul z (mExp a)) ih

lemma mw_exp_zsmul (hM : ModelsMW M) (k : ℤ) (a : M) :
    letI := mwField hM
    mExp ((k : M) * a) = (mExp a) ^ k := by
  letI := mwField hM
  cases k with
  | ofNat n =>
      simpa [Int.ofNat_eq_natCast, zpow_natCast] using mw_exp_nsmul hM n a
  | negSucc n =>
      rw [Int.cast_negSucc, neg_mul, mw_exp_neg hM, zpow_negSucc, mw_exp_nsmul hM (n + 1) a]

lemma mw_exp_finset_sum {ι : Type*} (hM : ModelsMW M) (s : Finset ι) (f : ι → M) :
    letI := mwField hM
    mExp (∑ i ∈ s, f i) = ∏ i ∈ s, mExp (f i) := by
  letI := mwField hM
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact m_exp_zero hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      change mExp (mAdd (f a) (∑ i ∈ s, f i)) = mMul (mExp (f a)) (∏ i ∈ s, mExp (f i))
      rw [m_exp_add hM, ih]

/-- Evaluate an `ExpPoly` in any model `M ⊨ mwAxioms` at `x : Fin n → M`. -/
noncomputable def ExpPoly.evalM (hM : ModelsMW M) {n : ℕ} (x : Fin n → M) : ExpPoly → M
  | .const c => letI := mwField hM; (c : M)
  | .varX i => if h : i < n then x ⟨i, h⟩ else mZero
  | .varY i => if h : i < n then mExp (x ⟨i, h⟩) else mOne
  | .add p q => mAdd (p.evalM hM x) (q.evalM hM x)
  | .mul p q => mMul (p.evalM hM x) (q.evalM hM x)

private lemma eval_ofNat_M (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) :
    ∀ k : ℕ, letI := mwField hM; (RETerm.ofNat k).eval fenv benv = (k : M)
  | 0 => by letI := mwField hM; rfl
  | 1 => by letI := mwField hM; simp [RETerm.ofNat, RETerm.eval]; rfl
  | k + 2 => by
      letI := mwField hM
      change (RETerm.ofNat (k + 1)).eval fenv benv + 1 = ((k + 2 : ℕ) : M)
      rw [eval_ofNat_M hM fenv benv (k + 1)]
      push_cast; ring

private lemma eval_ofInt_M (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) :
    ∀ c : ℤ, letI := mwField hM; (RETerm.ofInt c).eval fenv benv = (c : M)
  | Int.ofNat n => by
      letI := mwField hM
      simpa [RETerm.ofInt] using eval_ofNat_M hM fenv benv n
  | Int.negSucc n => by
      letI := mwField hM
      change -((RETerm.ofNat (n + 1)).eval fenv benv) = (Int.negSucc n : M)
      rw [eval_ofNat_M hM fenv benv (n + 1)]
      simp [Int.cast_negSucc]

lemma eval_toRETerm_M (hM : ModelsMW M) {n : ℕ} (fenv : ℕ → M) (x : Fin n → M) :
    ∀ p : ExpPoly, (p.toRETerm n).eval fenv (List.ofFn x) = p.evalM hM x
  | .const c => eval_ofInt_M hM fenv (List.ofFn x) c
  | .varX i => by
      simp only [ExpPoly.toRETerm, ExpPoly.evalM]
      by_cases hi : i < n
      · rw [if_pos hi, dif_pos hi]
        simp only [RETerm.eval, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hi] : i < (List.ofFn x).length),
          List.getElem_ofFn, Option.getD_some]
      · rw [if_neg hi, dif_neg hi]; rfl
  | .varY i => by
      simp only [ExpPoly.toRETerm, ExpPoly.evalM]
      by_cases hi : i < n
      · rw [if_pos hi, dif_pos hi]
        change mExp ((List.ofFn x).getD i mZero) = mExp (x ⟨i, hi⟩)
        congr 1
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hi] : i < (List.ofFn x).length),
          List.getElem_ofFn, Option.getD_some]
      · rw [if_neg hi, dif_neg hi]; rfl
  | .add p q => by
      change mAdd ((p.toRETerm n).eval fenv (List.ofFn x))
        ((q.toRETerm n).eval fenv (List.ofFn x)) = mAdd (p.evalM hM x) (q.evalM hM x)
      rw [eval_toRETerm_M hM fenv x p, eval_toRETerm_M hM fenv x q]
  | .mul p q => by
      change mMul ((p.toRETerm n).eval fenv (List.ofFn x))
        ((q.toRETerm n).eval fenv (List.ofFn x)) = mMul (p.evalM hM x) (q.evalM hM x)
      rw [eval_toRETerm_M hM fenv x p, eval_toRETerm_M hM fenv x q]

lemma eval_posForm_M (hM : ModelsMW M) (fenv : ℕ → M) (benv : List M) (t : RETerm) :
    letI := mwField hM; letI := mwLinearOrder hM
    (REForm.posForm t).eval fenv benv ↔ 0 < t.eval fenv benv := by
  letI := mwField hM; letI := mwLinearOrder hM
  rw [REForm.posForm, REForm.eval_and, REForm.eval_not, REForm.eval_ex, mw_pos_iff hM]
  constructor
  · rintro ⟨hne, w, hw⟩
    refine ⟨hne, w, ?_⟩
    have hsh : (t.shift 0 1).eval fenv (w :: benv) = t.eval fenv benv :=
      RETerm.eval_shift fenv [] [w] benv t
    exact hsh.symm.trans hw
  · rintro ⟨hne, w, hw⟩
    refine ⟨hne, w, ?_⟩
    have hsh : (t.shift 0 1).eval fenv (w :: benv) = t.eval fenv benv :=
      RETerm.eval_shift fenv [] [w] benv t
    exact hsh.trans hw

lemma aeval_expPolyToMvPoly_M (hM : ModelsMW M) {n : ℕ} (x : Fin n → M) :
    ∀ p : ExpPoly,
      letI := mwField hM
      aeval (Sum.elim x (mExp ∘ x)) (expPolyToMvPoly n p) = p.evalM hM x
  | .const c => by letI := mwField hM; simp [expPolyToMvPoly, ExpPoly.evalM]
  | .varX i => by
      letI := mwField hM
      simp only [expPolyToMvPoly, ExpPoly.evalM]
      by_cases hi : i < n
      · simp [hi]
      · simp [hi]; rfl
  | .varY i => by
      letI := mwField hM
      simp only [expPolyToMvPoly, ExpPoly.evalM]
      by_cases hi : i < n
      · simp [hi]
      · simp [hi]; rfl
  | .add p q => by
      letI := mwField hM
      simp only [expPolyToMvPoly, map_add]
      change aeval (Sum.elim x (mExp ∘ x)) (expPolyToMvPoly n p) +
        aeval (Sum.elim x (mExp ∘ x)) (expPolyToMvPoly n q) =
        p.evalM hM x + q.evalM hM x
      rw [aeval_expPolyToMvPoly_M hM x p, aeval_expPolyToMvPoly_M hM x q]
  | .mul p q => by
      letI := mwField hM
      simp only [expPolyToMvPoly, map_mul]
      change aeval (Sum.elim x (mExp ∘ x)) (expPolyToMvPoly n p) *
        aeval (Sum.elim x (mExp ∘ x)) (expPolyToMvPoly n q) =
        p.evalM hM x * q.evalM hM x
      rw [aeval_expPolyToMvPoly_M hM x p, aeval_expPolyToMvPoly_M hM x q]

lemma evalM_expPolyPow (hM : ModelsMW M) {n : ℕ} (x : Fin n → M) (e : ExpPoly) (k : ℕ) :
    letI := mwField hM
    (expPolyPow e k).evalM hM x = (e.evalM hM x) ^ k := by
  letI := mwField hM
  induction k with
  | zero => simp [expPolyPow, ExpPoly.evalM]
  | succ k ih =>
      change (e.evalM hM x) * (expPolyPow e k).evalM hM x = (e.evalM hM x) ^ (k + 1)
      rw [ih, pow_succ']

lemma evalM_mvPolyToExpPoly (hM : ModelsMW M) {n : ℕ} (x : Fin n → M)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    letI := mwField hM
    (mvPolyToExpPoly P).evalM hM x = aeval (Sum.elim x (mExp ∘ x)) P := by
  letI := mwField hM
  have hfold_add : ∀ (l : List (Fin n ⊕ Fin n →₀ ℕ)) (f : (Fin n ⊕ Fin n →₀ ℕ) → ExpPoly),
      (l.foldr (fun d acc => ExpPoly.add (f d) acc) (ExpPoly.const 0)).evalM hM x =
        (l.map fun d => (f d).evalM hM x).sum := by
    intro l f
    induction l with
    | nil => simp [ExpPoly.evalM]
    | cons d ds ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        change (f d).evalM hM x + _ = _
        rw [ih]
  have hfold_mul : ∀ (l : List (Fin n ⊕ Fin n)) (d : Fin n ⊕ Fin n →₀ ℕ) (c : ℤ),
      (l.foldr (fun (v : Fin n ⊕ Fin n) (m : ExpPoly) =>
        ExpPoly.mul (expPolyPow (match v with
          | Sum.inl i => ExpPoly.varX i.val
          | Sum.inr i => ExpPoly.varY i.val) (d v)) m) (ExpPoly.const c)).evalM hM x =
      (c : M) * (l.map fun v => (Sum.elim x (mExp ∘ x) v) ^ (d v)).prod := by
    intro l d c
    induction l with
    | nil => simp [ExpPoly.evalM]
    | cons v vs ih =>
        simp only [List.foldr_cons, List.map_cons, List.prod_cons]
        change (expPolyPow _ (d v)).evalM hM x * _ = _
        rw [ih, evalM_expPolyPow hM]
        have hv : (match v with
            | Sum.inl i => ExpPoly.varX i.val
            | Sum.inr i => ExpPoly.varY i.val).evalM hM x = Sum.elim x (mExp ∘ x) v := by
          cases v with
          | inl i => simp [ExpPoly.evalM, i.isLt]
          | inr i => simp [ExpPoly.evalM, i.isLt]
        rw [hv]; ring
  unfold mvPolyToExpPoly
  rw [hfold_add]
  have hsum_tl : ∀ {α : Type} (s : Finset α) (f : α → M),
      (s.toList.map f).sum = ∑ a ∈ s, f a := fun s f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hprod_tl : ∀ {α : Type} (s : Finset α) (f : α → M),
      (s.toList.map f).prod = ∏ a ∈ s, f a := fun s f => by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hsum_tl]
  conv_rhs => rw [P.as_sum, map_sum]
  apply Finset.sum_congr rfl; intro d _
  refine (hfold_mul d.support.toList d (P.coeff d)).trans ?_
  rw [hprod_tl, monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  congr 1
  apply Finset.prod_congr rfl; intro v _
  rw [map_pow, aeval_X]

/-- Any passing `KantorovichCert` yields a solution in EVERY model `M ⊨ mwAxioms`. -/
lemma evalM_certSentence (hM : ModelsMW M) (cert : KantorovichCert)
    (hcheck : checkKantorovichBox cert = true) :
    letI := mwField hM; letI := mwLinearOrder hM
    ∃ x : Fin cert.n → M,
      (∀ p ∈ cert.eqs, p.evalM hM x = 0) ∧
      (∀ g ∈ cert.ineqs, 0 < g.evalM hM x) := by
  letI := mwField hM; letI := mwLinearOrder hM
  obtain ⟨idx, hidx⟩ := kantorovichAxiom_in_mwAxioms hcheck
  have hsat := hM idx (certSentence cert) hidx (fun _ => mZero)
  unfold certSentence at hsat
  rw [REForm.eval_exN] at hsat
  obtain ⟨x, hx⟩ := hsat
  rw [List.append_nil, REForm.eval_and, REForm.eval_andList, REForm.eval_andList] at hx
  refine ⟨x, ?_, ?_⟩
  · intro p hp
    have h := hx.1 (REForm.eq (p.toRETerm cert.n) .zero) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    change (p.toRETerm cert.n).eval (fun _ => mZero) (List.ofFn x) = 0 at h
    rwa [eval_toRETerm_M hM] at h
  · intro g hg
    have h := hx.2 (REForm.posForm (g.toRETerm cert.n)) (List.mem_map.mpr ⟨g, hg, rfl⟩)
    rw [eval_posForm_M hM, eval_toRETerm_M hM] at h
    exact h

end ModelExtraction

/-! ## Section 2: `ℚ`-Basis Reduction and Clearing Negative Exponential Powers -/

/-- Helper: build `∑ j : Fin r, c j * X_j` as an `ExpPoly`. -/
def linCombExpPoly {r : ℕ} (c : Fin r → ℤ) : ExpPoly :=
  (List.finRange r).foldl (fun acc j => .add acc (.mul (.const (c j)) (.varX j.val))) (.const 0)

lemma evalR_linCombExpPoly {r : ℕ} (c : Fin r → ℤ) (b : Fin r → ℝ) :
    (linCombExpPoly c).evalR (ExpPoly.extVec b) = ∑ j : Fin r, (c j : ℝ) * b j := by
  unfold linCombExpPoly
  have hfold : ∀ (init : ExpPoly) (l : List (Fin r)),
      (l.foldl (fun acc j => ExpPoly.add acc (.mul (.const (c j)) (.varX j.val))) init).evalR
        (ExpPoly.extVec b) =
      init.evalR (ExpPoly.extVec b) + (l.map fun j => (c j : ℝ) * b j).sum := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons j js ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        simp only [ExpPoly.evalR, ExpPoly.extVec, j.isLt, ↓reduceDIte]
        ring
  rw [hfold]
  simp only [ExpPoly.evalR, Int.cast_zero, zero_add]
  rw [← Fin.sum_univ_def]

lemma evalM_linCombExpPoly {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    {r : ℕ} (c : Fin r → ℤ) (y : Fin r → M) :
    letI := mwField hM
    (linCombExpPoly c).evalM hM y = ∑ j : Fin r, (c j : M) * y j := by
  letI := mwField hM
  unfold linCombExpPoly
  have hfold : ∀ (init : ExpPoly) (l : List (Fin r)),
      (l.foldl (fun acc j => ExpPoly.add acc (.mul (.const (c j)) (.varX j.val))) init).evalM hM y =
      init.evalM hM y + (l.map fun j => (c j : M) * y j).sum := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons j js ih =>
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        change init.evalM hM y + (c j : M) * (if h : j.val < r then y ⟨j.val, h⟩ else mZero) + _ = _
        simp only [j.isLt, ↓reduceDIte, Fin.eta]
        ring
  rw [hfold]
  change (0 : M) + _ = _
  rw [zero_add, ← Fin.sum_univ_def]

/-- Helper: build `∏ j : Fin r, Y_j ^ (k j)` as an `ExpPoly`. -/
noncomputable def monomYExpPoly {r : ℕ} (k : Fin r → ℕ) : ExpPoly :=
  (List.finRange r).foldl (fun acc j => .mul acc (expPolyPow (.varY j.val) (k j))) (.const 1)

lemma evalR_monomYExpPoly {r : ℕ} (k : Fin r → ℕ) (b : Fin r → ℝ) :
    (monomYExpPoly k).evalR (ExpPoly.extVec b) = ∏ j : Fin r, (Real.exp (b j)) ^ (k j) := by
  unfold monomYExpPoly
  have hpow : ∀ (e : ExpPoly) (m : ℕ),
      (expPolyPow e m).evalR (ExpPoly.extVec b) = (e.evalR (ExpPoly.extVec b)) ^ m := by
    intro e m
    induction m with
    | zero => simp [expPolyPow, ExpPoly.evalR]
    | succ m ih => simp [expPolyPow, ExpPoly.evalR, ih, pow_succ']
  have hfold : ∀ (init : ExpPoly) (l : List (Fin r)),
      (l.foldl (fun acc j => ExpPoly.mul acc (expPolyPow (.varY j.val) (k j))) init).evalR
        (ExpPoly.extVec b) =
      init.evalR (ExpPoly.extVec b) * (l.map fun j => (Real.exp (b j)) ^ (k j)).prod := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons j js ih =>
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih, ExpPoly.evalR, hpow]
        simp only [ExpPoly.evalR, ExpPoly.extVec, j.isLt, ↓reduceDIte]
        ring
  rw [hfold]
  simp only [ExpPoly.evalR, Int.cast_one, one_mul]
  rw [← Fin.prod_univ_def]

lemma evalM_monomYExpPoly {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    {r : ℕ} (k : Fin r → ℕ) (y : Fin r → M) :
    letI := mwField hM
    (monomYExpPoly k).evalM hM y = ∏ j : Fin r, (mExp (y j)) ^ (k j) := by
  letI := mwField hM
  unfold monomYExpPoly
  have hfold : ∀ (init : ExpPoly) (l : List (Fin r)),
      (l.foldl (fun acc j => ExpPoly.mul acc (expPolyPow (.varY j.val) (k j))) init).evalM hM y =
      init.evalM hM y * (l.map fun j => (mExp (y j)) ^ (k j)).prod := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons j js ih =>
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ih]
        change init.evalM hM y * (expPolyPow (.varY j.val) (k j)).evalM hM y * _ = _
        rw [evalM_expPolyPow hM]
        simp only [ExpPoly.evalM, j.isLt, ↓reduceDIte, Fin.eta]
        ring
  rw [hfold]
  simp only [ExpPoly.evalM, Int.cast_one, one_mul, ← Fin.prod_univ_def]

/-- Substitute `x_i = ∑ j, c i j * y_j` into an `ExpPoly`, clearing negative powers of `exp (y_j)`
    by multiplying through by `∏ j, (exp (y_j)) ^ (denomExp j)`. -/
noncomputable def substLin {n r : ℕ} (c : Fin n → Fin r → ℤ) : ExpPoly → ExpPoly × (Fin r → ℕ)
  | .const a => (.const a, fun _ => 0)
  | .varX i =>
      if h : i < n then (linCombExpPoly (c ⟨i, h⟩), fun _ => 0)
      else (.const 0, fun _ => 0)
  | .varY i =>
      if h : i < n then
        (monomYExpPoly (fun j => (c ⟨i, h⟩ j).toNat),
         fun j => (- c ⟨i, h⟩ j).toNat)
      else (.const 1, fun _ => 0)
  | .add p q =>
      let (p', kp) := substLin c p
      let (q', kq) := substLin c q
      let k := fun j => max (kp j) (kq j)
      (.add (.mul p' (monomYExpPoly (fun j => k j - kp j)))
            (.mul q' (monomYExpPoly (fun j => k j - kq j))), k)
  | .mul p q =>
      let (p', kp) := substLin c p
      let (q', kq) := substLin c q
      (.mul p' q', fun j => kp j + kq j)

lemma evalR_substLin {n r : ℕ} (c : Fin n → Fin r → ℤ) (b : Fin r → ℝ) :
    ∀ p : ExpPoly,
      (substLin c p).1.evalR (ExpPoly.extVec b) =
        (∏ j : Fin r, (Real.exp (b j)) ^ ((substLin c p).2 j)) *
          p.evalR (ExpPoly.extVec (fun i => ∑ j : Fin r, (c i j : ℝ) * b j))
  | .const a => by simp [substLin, ExpPoly.evalR]
  | .varX i => by
      simp only [substLin]
      by_cases hi : i < n
      · rw [dif_pos hi]
        simp only [pow_zero, Finset.prod_const_one, one_mul, evalR_linCombExpPoly,
          ExpPoly.evalR, ExpPoly.extVec, hi, ↓reduceDIte]
      · rw [dif_neg hi]
        simp [ExpPoly.evalR, ExpPoly.extVec, hi]
  | .varY i => by
      simp only [substLin]
      by_cases hi : i < n
      · rw [dif_pos hi]
        simp only [evalR_monomYExpPoly, ExpPoly.evalR, ExpPoly.extVec, hi, ↓reduceDIte]
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        have hexp_z : Real.exp ((c ⟨i, hi⟩ j : ℝ) * b j) = (Real.exp (b j)) ^ (c ⟨i, hi⟩ j) := by
          cases c ⟨i, hi⟩ j with
          | ofNat m => simp [Real.exp_nat_mul]
          | negSucc m =>
              rw [Int.cast_negSucc, neg_mul, Real.exp_neg, zpow_negSucc, Real.exp_nat_mul]
        rw [hexp_z]
        have hpos : Real.exp (b j) ≠ 0 := Real.exp_ne_zero _
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hpos]
        congr 1
        omega
      · rw [dif_neg hi]
        simp [ExpPoly.evalR, ExpPoly.extVec, hi]
  | .add p q => by
      simp only [substLin, ExpPoly.evalR, evalR_monomYExpPoly]
      rw [evalR_substLin c b p, evalR_substLin c b q]
      have h1 : (∏ j : Fin r, Real.exp (b j) ^ (substLin c p).2 j) *
          (∏ j : Fin r, Real.exp (b j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
            (substLin c p).2 j)) =
          ∏ j : Fin r, Real.exp (b j) ^ max ((substLin c p).2 j) ((substLin c q).2 j) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
      have h2 : (∏ j : Fin r, Real.exp (b j) ^ (substLin c q).2 j) *
          (∏ j : Fin r, Real.exp (b j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
            (substLin c q).2 j)) =
          ∏ j : Fin r, Real.exp (b j) ^ max ((substLin c p).2 j) ((substLin c q).2 j) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
      let aP := p.evalR (ExpPoly.extVec (fun i => ∑ j : Fin r, (c i j : ℝ) * b j))
      let aQ := q.evalR (ExpPoly.extVec (fun i => ∑ j : Fin r, (c i j : ℝ) * b j))
      calc (∏ j : Fin r, Real.exp (b j) ^ (substLin c p).2 j) * aP *
              (∏ j : Fin r, Real.exp (b j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c p).2 j)) +
            (∏ j : Fin r, Real.exp (b j) ^ (substLin c q).2 j) * aQ *
              (∏ j : Fin r, Real.exp (b j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c q).2 j))
          = ((∏ j : Fin r, Real.exp (b j) ^ (substLin c p).2 j) *
              (∏ j : Fin r, Real.exp (b j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c p).2 j))) * aP +
            ((∏ j : Fin r, Real.exp (b j) ^ (substLin c q).2 j) *
              (∏ j : Fin r, Real.exp (b j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c q).2 j))) * aQ := by ring
      _ = (∏ j : Fin r, Real.exp (b j) ^ max ((substLin c p).2 j) ((substLin c q).2 j)) *
            (aP + aQ) := by rw [h1, h2]; ring
  | .mul p q => by
      simp only [substLin, ExpPoly.evalR]
      rw [evalR_substLin c b p, evalR_substLin c b q]
      have h : (∏ j : Fin r, Real.exp (b j) ^ ((substLin c p).2 j + (substLin c q).2 j)) =
          (∏ j : Fin r, Real.exp (b j) ^ (substLin c p).2 j) *
          (∏ j : Fin r, Real.exp (b j) ^ (substLin c q).2 j) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _; rw [pow_add]
      rw [h]; ring

lemma evalM_substLin {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    {n r : ℕ} (c : Fin n → Fin r → ℤ) (y : Fin r → M) :
    ∀ p : ExpPoly,
      letI := mwField hM
      (substLin c p).1.evalM hM y =
        (∏ j : Fin r, (mExp (y j)) ^ ((substLin c p).2 j)) *
          p.evalM hM (fun i => ∑ j : Fin r, (c i j : M) * y j)
  | .const a => by
      letI := mwField hM
      simp [substLin, ExpPoly.evalM]
  | .varX i => by
      letI := mwField hM
      simp only [substLin]
      by_cases hi : i < n
      · rw [dif_pos hi]
        simp only [pow_zero, Finset.prod_const_one, one_mul, evalM_linCombExpPoly hM,
          ExpPoly.evalM, hi, ↓reduceDIte]
      · rw [dif_neg hi]
        simp only [ExpPoly.evalM, hi, ↓reduceDIte, pow_zero, Finset.prod_const_one, one_mul,
          Int.cast_zero]; rfl
  | .varY i => by
      letI := mwField hM
      simp only [substLin]
      by_cases hi : i < n
      · rw [dif_pos hi]
        simp only [evalM_monomYExpPoly hM, ExpPoly.evalM, hi, ↓reduceDIte]
        rw [mw_exp_finset_sum hM, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [mw_exp_zsmul hM]
        have hne : mExp (y j) ≠ 0 := (m_exp_pos_raw hM (y j)).1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hne]
        congr 1
        omega
      · rw [dif_neg hi]
        simp only [ExpPoly.evalM, hi, ↓reduceDIte, pow_zero, Finset.prod_const_one, one_mul,
          Int.cast_one]; rfl
  | .add p q => by
      letI := mwField hM
      simp only [substLin]
      change (substLin c p).1.evalM hM y *
          (monomYExpPoly (fun j => max ((substLin c p).2 j) ((substLin c q).2 j) -
            (substLin c p).2 j)).evalM hM y +
        (substLin c q).1.evalM hM y *
          (monomYExpPoly (fun j => max ((substLin c p).2 j) ((substLin c q).2 j) -
            (substLin c q).2 j)).evalM hM y =
        (∏ j : Fin r, mExp (y j) ^ max ((substLin c p).2 j) ((substLin c q).2 j)) *
          (p.evalM hM _ + q.evalM hM _)
      rw [evalM_monomYExpPoly hM, evalM_monomYExpPoly hM,
        evalM_substLin hM c y p, evalM_substLin hM c y q]
      have h1 : (∏ j : Fin r, mExp (y j) ^ (substLin c p).2 j) *
          (∏ j : Fin r, mExp (y j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
            (substLin c p).2 j)) =
          ∏ j : Fin r, mExp (y j) ^ max ((substLin c p).2 j) ((substLin c q).2 j) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
      have h2 : (∏ j : Fin r, mExp (y j) ^ (substLin c q).2 j) *
          (∏ j : Fin r, mExp (y j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
            (substLin c q).2 j)) =
          ∏ j : Fin r, mExp (y j) ^ max ((substLin c p).2 j) ((substLin c q).2 j) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _
        rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
      let aP := p.evalM hM (fun i => ∑ j : Fin r, (c i j : M) * y j)
      let aQ := q.evalM hM (fun i => ∑ j : Fin r, (c i j : M) * y j)
      calc (∏ j : Fin r, mExp (y j) ^ (substLin c p).2 j) * aP *
              (∏ j : Fin r, mExp (y j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c p).2 j)) +
            (∏ j : Fin r, mExp (y j) ^ (substLin c q).2 j) * aQ *
              (∏ j : Fin r, mExp (y j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c q).2 j))
          = ((∏ j : Fin r, mExp (y j) ^ (substLin c p).2 j) *
              (∏ j : Fin r, mExp (y j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c p).2 j))) * aP +
            ((∏ j : Fin r, mExp (y j) ^ (substLin c q).2 j) *
              (∏ j : Fin r, mExp (y j) ^ (max ((substLin c p).2 j) ((substLin c q).2 j) -
                (substLin c q).2 j))) * aQ := by ring
      _ = (∏ j : Fin r, mExp (y j) ^ max ((substLin c p).2 j) ((substLin c q).2 j)) *
            (aP + aQ) := by rw [h1, h2]; ring
  | .mul p q => by
      letI := mwField hM
      simp only [substLin]
      change (substLin c p).1.evalM hM y * (substLin c q).1.evalM hM y =
        (∏ j : Fin r, mExp (y j) ^ ((substLin c p).2 j + (substLin c q).2 j)) *
          (p.evalM hM _ * q.evalM hM _)
      rw [evalM_substLin hM c y p, evalM_substLin hM c y q]
      have h : (∏ j : Fin r, mExp (y j) ^ ((substLin c p).2 j + (substLin c q).2 j)) =
          (∏ j : Fin r, mExp (y j) ^ (substLin c p).2 j) *
          (∏ j : Fin r, mExp (y j) ^ (substLin c q).2 j) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro j _; rw [pow_add]
      rw [h]; ring

/-- Given any `a : Fin n → ℝ`, there exists `r ≤ n`, a `ℚ`-linearly independent `b : Fin r → ℝ`,
    and integer coefficients `c : Fin n → Fin r → ℤ` such that `a i = ∑ j, c i j * b j`.
    Moreover, if `¬ LinearIndependent ℚ a`, then `r < n`. -/
lemma exists_rat_basis_int_comb {n : ℕ} (a : Fin n → ℝ) :
    ∃ (r : ℕ) (b : Fin r → ℝ) (c : Fin n → Fin r → ℤ),
      r ≤ n ∧ (¬ LinearIndependent ℚ a → r < n) ∧
      LinearIndependent ℚ b ∧
      ∀ i : Fin n, a i = ∑ j : Fin r, (c i j : ℝ) * b j := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range a)
  haveI : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range a)
  let r : ℕ := Module.finrank ℚ V
  let B := Module.finBasis ℚ V
  have hr_le : r ≤ n := by
    have h1 := finrank_span_le_card (R := ℚ) (Set.range a)
    have h2 : (Set.range a).toFinset.card ≤ n := by
      calc (Set.range a).toFinset.card = (Finset.image a Finset.univ).card := by
            congr 1; ext x; simp
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
    simpa [r, V, Set.toFinset_card] using h1.trans h2
  have hr_lt : ¬ LinearIndependent ℚ a → r < n := by
    intro hdep
    by_contra hge
    have hr_eq : r = n := by omega
    -- If finrank V = n and V is spanned by a : Fin n → ℝ, then a is linearly independent!
    apply hdep
    let aV : Fin n → V := fun i => ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hspanV : ⊤ ≤ Submodule.span ℚ (Set.range aV) := by
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span ℚ (Set.range a) := hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx'
      obtain ⟨f, hf⟩ := hx'
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨f, Subtype.ext ?_⟩
      simpa [aV, Finsupp.sum] using hf
    have hliV : LinearIndependent ℚ aV :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspanV (by simp [r, hr_eq])
    exact hliV.map' V.subtype (Submodule.ker_subtype V)
  -- Express each a i in basis B with rational coordinates q i j : ℚ
  let q : Fin n → Fin r → ℚ := fun i j => B.repr ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have ha_q : ∀ i : Fin n, a i = ∑ j : Fin r, (q i j : ℝ) * (B j : ℝ) := by
    intro i
    have h := B.sum_repr ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval := congr_arg Subtype.val h
    simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def] at hval
    exact hval.symm
  -- Clear denominators using D = ∏ i, ∏ j, (q i j).den > 0
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin r, (q i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (q i j).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
  let b : Fin r → ℝ := fun j => (B j : ℝ) / (D : ℝ)
  have hb_li : LinearIndependent ℚ b := by
    have hB_li : LinearIndependent ℚ (fun j : Fin r => (B j : ℝ)) :=
      B.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have hD_neQ : ((D : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos))
    have hb_eq : b = fun j => ((D : ℚ)⁻¹) • (B j : ℝ) := by
      funext j; simp [b, Rat.smul_def, div_eq_inv_mul]
    rw [hb_eq]
    exact hB_li.units_smul (fun _ => Units.mk0 _ hD_neQ)
  -- For each i, j, q i j * D is an integer!
  have hdvd : ∀ i j, (q i j).den ∣ D := fun i j =>
    dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q i j').den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i' => ∏ j' : Fin r, (q i' j').den) (Finset.mem_univ i))
  let c : Fin n → Fin r → ℤ := fun i j => (q i j).num * ((D / (q i j).den : ℕ) : ℤ)
  have hc_eq : ∀ i j, ((c i j : ℤ) : ℝ) / (D : ℝ) = (q i j : ℝ) := by
    intro i j
    have hden_ne : ((q i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i j).den_nz
    have hmul : ((D / (q i j).den : ℕ) : ℝ) * ((q i j).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i j)
    rw [Rat.cast_def]
    simp only [c, Int.cast_mul, Int.cast_natCast]
    field_simp [hD_ne, hden_ne]
    rw [mul_assoc, hmul]
  refine ⟨r, b, c, hr_le, hr_lt, hb_li, fun i => ?_⟩
  rw [ha_q i]
  apply Finset.sum_congr rfl; intro j _
  simp only [b]
  rw [← mul_div_assoc, mul_comm ((c i j : ℤ) : ℝ), mul_div_assoc, mul_comm ((B j : ℝ)),
    hc_eq i j]

/-! ## Section 3: Lexicographic Induction under Real Schanuel's Conjecture -/

/-- Base case `r = 0`: every `ExpPoly` with 0 variables evaluates to a fixed integer `evalZero p`. -/
def ExpPoly.evalZero : ExpPoly → ℤ
  | .const a => a
  | .varX _ => 0
  | .varY _ => 1
  | .add p q => p.evalZero + q.evalZero
  | .mul p q => p.evalZero * q.evalZero

lemma ExpPoly.evalR_fin0 (b : Fin 0 → ℝ) :
    ∀ p : ExpPoly, p.evalR (ExpPoly.extVec b) = (p.evalZero : ℝ)
  | .const a => rfl
  | .varX i => by simp [evalR, extVec, evalZero]
  | .varY i => by simp [evalR, extVec, evalZero]
  | .add p q => by simp [evalR, evalZero, evalR_fin0 b p, evalR_fin0 b q]
  | .mul p q => by simp [evalR, evalZero, evalR_fin0 b p, evalR_fin0 b q]

lemma ExpPoly.evalM_fin0 {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (y : Fin 0 → M) :
    ∀ p : ExpPoly, letI := mwField hM; p.evalM hM y = (p.evalZero : M)
  | .const a => by letI := mwField hM; rfl
  | .varX i => by letI := mwField hM; simp [evalM, evalZero]; rfl
  | .varY i => by letI := mwField hM; simp [evalM, evalZero]; rfl
  | .add p q => by
      letI := mwField hM
      change p.evalM hM y + q.evalM hM y = ((p.evalZero + q.evalZero : ℤ) : M)
      rw [evalM_fin0 hM y p, evalM_fin0 hM y q, Int.cast_add]
  | .mul p q => by
      letI := mwField hM
      change p.evalM hM y * q.evalM hM y = ((p.evalZero * q.evalZero : ℤ) : M)
      rw [evalM_fin0 hM y p, evalM_fin0 hM y q, Int.cast_mul]

/-- Core Macintyre–Wilkie Part A theorem: assuming `RealSchanuelProp`, any `ExpPoly` system
    `(n, eqs, ineqs)` satisfiable in `ℝ` is satisfiable in EVERY model `M ⊨ mwAxioms`. -/
theorem schanuel_existential_system (hSchanuel : RealSchanuelProp)
    {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M) :
    ∀ (n : ℕ) (eqs ineqs : List ExpPoly),
      (∃ a : Fin n → ℝ,
        (∀ p ∈ eqs, p.evalR (ExpPoly.extVec a) = 0) ∧
        (∀ g ∈ ineqs, 0 < g.evalR (ExpPoly.extVec a))) →
      letI := mwField hM; letI := mwLinearOrder hM
      ∃ x : Fin n → M,
        (∀ p ∈ eqs, p.evalM hM x = 0) ∧
        (∀ g ∈ ineqs, 0 < g.evalM hM x) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI : IsStrictOrderedRing M := mwIsStrictOrderedRing hM
  -- Outer strong induction on r = dim_ℚ(span_ℚ(a))
  suffices hmain : ∀ (r : ℕ),
      ∀ (eqs ineqs : List ExpPoly) (b : Fin r → ℝ),
        LinearIndependent ℚ b →
        (∀ p ∈ eqs, p.evalR (ExpPoly.extVec b) = 0) →
        (∀ g ∈ ineqs, 0 < g.evalR (ExpPoly.extVec b)) →
        ∃ y : Fin r → M,
          (∀ p ∈ eqs, p.evalM hM y = 0) ∧
          (∀ g ∈ ineqs, 0 < g.evalM hM y) by
    intro n eqs ineqs ⟨a, heqs, hineqs⟩
    obtain ⟨r, b, c, _, _, hb_li, ha_eq⟩ := exists_rat_basis_int_comb a
    let eqs' := eqs.map (fun p => (substLin c p).1)
    let ineqs' := ineqs.map (fun g => (substLin c g).1)
    have hpos_R : ∀ (k : Fin r → ℕ), 0 < ∏ j : Fin r, (Real.exp (b j)) ^ (k j) := fun k =>
      Finset.prod_pos fun j _ => pow_pos (Real.exp_pos _) _
    have heqs' : ∀ p ∈ eqs', p.evalR (ExpPoly.extVec b) = 0 := by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      rw [evalR_substLin c b p0]
      have ha_fn : (fun i => ∑ j : Fin r, (c i j : ℝ) * b j) = a := funext fun i => (ha_eq i).symm
      rw [ha_fn, heqs p0 hp0, mul_zero]
    have hineqs' : ∀ g ∈ ineqs', 0 < g.evalR (ExpPoly.extVec b) := by
      intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      rw [evalR_substLin c b g0]
      have ha_fn : (fun i => ∑ j : Fin r, (c i j : ℝ) * b j) = a := funext fun i => (ha_eq i).symm
      rw [ha_fn]
      exact mul_pos (hpos_R _) (hineqs g0 hg0)
    obtain ⟨y, hy_eqs, hy_ineqs⟩ := hmain r eqs' ineqs' b hb_li heqs' hineqs'
    let x : Fin n → M := fun i => ∑ j : Fin r, (c i j : M) * y j
    have hpos_M : ∀ (k : Fin r → ℕ), 0 < ∏ j : Fin r, (mExp (y j)) ^ (k j) := fun k =>
      Finset.prod_pos fun j _ => pow_pos (mw_exp_pos hM _) _
    refine ⟨x, ?_, ?_⟩
    · intro p hp
      have h0 := hy_eqs _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [evalM_substLin hM c y p] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hpos_M _))
    · intro g hg
      have h0 := hy_ineqs _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
      rw [evalM_substLin hM c y g] at h0
      exact pos_of_mul_pos_right h0 (le_of_lt (hpos_M _))
  -- Now prove hmain by strong induction on r, and inner strong induction on trdeg d
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_r =>
      cases r with
      | zero =>
          intro eqs ineqs b _ heqs hineqs
          refine ⟨Fin.elim0, ?_, ?_⟩
          · intro p hp
            have hR := heqs p hp
            rw [ExpPoly.evalR_fin0] at hR
            have hz : p.evalZero = 0 := Int.cast_eq_zero.mp hR
            rw [ExpPoly.evalM_fin0 hM, hz, Int.cast_zero]
          · intro g hg
            have hR := hineqs g hg
            rw [ExpPoly.evalR_fin0] at hR
            have hz : 0 < g.evalZero := Int.cast_pos.mp hR
            rw [ExpPoly.evalM_fin0 hM]
            exact Int.cast_pos.mpr hz
      | succ r0 =>
          let r := r0 + 1
          have hr : 0 < r := Nat.succ_pos r0
          -- Inner strong induction on d = max card of ℚ-alg-indep subset of (b, exp b)
          suffices hinner : ∀ (d : ℕ) (eqs ineqs : List ExpPoly) (b : Fin r → ℝ),
              LinearIndependent ℚ b →
              (∀ p ∈ eqs, p.evalR (ExpPoly.extVec b) = 0) →
              (∀ g ∈ ineqs, 0 < g.evalR (ExpPoly.extVec b)) →
              (∀ T' : Finset (Fin r ⊕ Fin r),
                AlgebraicIndependent ℚ (fun i : T' => Sum.elim b (Real.exp ∘ b) i.1) →
                T'.card ≤ d) →
              ∃ y : Fin r → M,
                (∀ p ∈ eqs, p.evalM hM y = 0) ∧
                (∀ g ∈ ineqs, 0 < g.evalM hM y) by
            intro eqs ineqs b hb_li heqs hineqs
            exact hinner (2 * r) eqs ineqs b hb_li heqs hineqs (fun T' _ => by
              calc T'.card ≤ Fintype.card (Fin r ⊕ Fin r) := Finset.card_le_univ T'
              _ = 2 * r := by simp; omega)
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih_d =>
              intro eqs ineqs b hb_li heqs hineqs hd_bound
              classical
              let z : Fin r ⊕ Fin r → ℝ := Sum.elim b (Real.exp ∘ b)
              -- Choose a maximum-cardinality ℚ-algebraically independent subset T of Fin r ⊕ Fin r
              let Cands : Finset (Finset (Fin r ⊕ Fin r)) :=
                (Finset.univ : Finset (Finset (Fin r ⊕ Fin r))).filter fun T =>
                  AlgebraicIndependent ℚ (fun i : T => z i.1)
              have hC_ne : Cands.Nonempty := ⟨∅, by
                simp only [Cands, Finset.mem_filter, Finset.mem_univ, true_and]
                exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℝ).injective⟩
              obtain ⟨T, hT_mem, hT_max_card⟩ := Finset.exists_max_image Cands Finset.card hC_ne
              have hT_indep : AlgebraicIndependent ℚ (fun i : T => z i.1) :=
                (Finset.mem_filter.mp hT_mem).2
              have hT_max : ∀ w ∉ T,
                  ¬ AlgebraicIndependent ℚ (fun i : (insert w T : Finset (Fin r ⊕ Fin r)) => z i.1) := by
                intro w hwT hind
                have hmem : insert w T ∈ Cands :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
                have hle := hT_max_card (insert w T) hmem
                rw [Finset.card_insert_of_notMem hwT] at hle
                omega
              -- By RealSchanuel, r ≤ T.card ≤ d
              obtain ⟨s_sch, hs_card, hs_indep⟩ := hSchanuel r b hb_li
              have hr_le_T : r ≤ T.card := by
                have hmem : s_sch ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_indep⟩
                calc r = s_sch.card := hs_card.symm
                _ ≤ T.card := hT_max_card s_sch hmem
              have hT_le_d : T.card ≤ d := hd_bound T hT_indep
              -- Apply Algebraic Jacobian Criterion at z and T
              obtain ⟨u0, H0, hH0_zero, hH0_tri, hH0_diag, hH0_gen⟩ := algJacCriterion z T hT_indep hT_max
              have hcard_eq : Fintype.card (Fin r ⊕ Fin r) - T.card = 2 * r - T.card := by
                simp; omega
              let k : ℕ := 2 * r - T.card
              let eK : Fin k ≃ Fin (Fintype.card (Fin r ⊕ Fin r) - T.card) :=
                (finCongr hcard_eq).symm
              let u : Fin k ≃ { w // w ∉ T } := eK.trans u0
              let H : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ := fun m => H0 (eK m)
              have hH_zero : ∀ m : Fin k, evalExpMv (H m) b = 0 := fun m => hH0_zero (eK m)
              have hH_tri : ∀ m l : Fin k, m < l → pderiv (u l).1 (H m) = 0 := fun m l hml =>
                hH0_tri (eK m) (eK l) hml
              have hH_diag : ∀ m : Fin k, aeval z (pderiv (u m).1 (H m)) ≠ 0 := fun m =>
                hH0_diag (eK m)
              have hH_gen : ∀ P : MvPolynomial (Fin r ⊕ Fin r) ℤ, evalExpMv P b = 0 →
                  ∃ (g : MvPolynomial (Fin r ⊕ Fin r) ℤ) (A : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ),
                    evalExpMv g b ≠ 0 ∧ g * P = ∑ m, A m * H m := by
                intro P hP
                obtain ⟨g, A0, hg, hA0⟩ := hH0_gen P hP
                refine ⟨g, fun m => A0 (eK m), hg, ?_⟩
                rw [hA0]
                exact (Equiv.sum_comp eK (fun i => A0 i * H0 i)).symm
              have hk_le_r : k ≤ r := by omega
              -- Case split: does J_exp(H)(b) have an invertible r × r submatrix?
              let J : Matrix (Fin k) (Fin r) ℝ :=
                Matrix.of fun m j => evalExpMv (dExpMv j (H m)) b
              by_cases hrank : ∀ (R₁ : Fin r → Fin k) (C₁ : Fin r → Fin r),
                  (J.submatrix R₁ C₁).det = 0
              · -- Case 1: rank J < r. Apply exists_curve_trdeg_drop!
                obtain ⟨b', hb'_eqs, hb'_ineqs, hb'_trdeg⟩ :=
                  exists_curve_trdeg_drop hr b T u H hH_zero hH_tri hH_diag hH_gen
                    eqs ineqs heqs hineqs hrank
                by_cases hb'_li : LinearIndependent ℚ b'
                · -- Still ℚ-linearly independent, with strictly smaller trdeg < T.card ≤ d!
                  have hd' : T.card - 1 < d := by omega
                  refine ih_d (T.card - 1) hd' eqs ineqs b' hb'_li hb'_eqs hb'_ineqs ?_
                  intro T' hT'
                  have hlt := hb'_trdeg T' hT'
                  omega
                · -- Now ℚ-linearly dependent! Reduce dimension to r' < r and use outer IH!
                  obtain ⟨r', b'', c', _, hr'_lt, hb''_li, hb'_eq⟩ := exists_rat_basis_int_comb b'
                  have hr'_lt' : r' < r := hr'_lt hb'_li
                  let eqs' := eqs.map (fun p => (substLin c' p).1)
                  let ineqs' := ineqs.map (fun g => (substLin c' g).1)
                  have hpos_R : ∀ (kp : Fin r' → ℕ), 0 < ∏ j : Fin r', (Real.exp (b'' j)) ^ (kp j) :=
                    fun kp => Finset.prod_pos fun j _ => pow_pos (Real.exp_pos _) _
                  have heqs' : ∀ p ∈ eqs', p.evalR (ExpPoly.extVec b'') = 0 := by
                    intro p hp
                    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
                    rw [evalR_substLin c' b'' p0]
                    have hfn : (fun i => ∑ j : Fin r', (c' i j : ℝ) * b'' j) = b' :=
                      funext fun i => (hb'_eq i).symm
                    rw [hfn, hb'_eqs p0 hp0, mul_zero]
                  have hineqs' : ∀ g ∈ ineqs', 0 < g.evalR (ExpPoly.extVec b'') := by
                    intro g hg
                    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
                    rw [evalR_substLin c' b'' g0]
                    have hfn : (fun i => ∑ j : Fin r', (c' i j : ℝ) * b'' j) = b' :=
                      funext fun i => (hb'_eq i).symm
                    rw [hfn]
                    exact mul_pos (hpos_R _) (hb'_ineqs g0 hg0)
                  obtain ⟨y'', hy''_eqs, hy''_ineqs⟩ := ih_r r' hr'_lt' eqs' ineqs' b'' hb''_li heqs' hineqs'
                  let y : Fin r → M := fun i => ∑ j : Fin r', (c' i j : M) * y'' j
                  have hpos_M : ∀ (kp : Fin r' → ℕ), 0 < ∏ j : Fin r', (mExp (y'' j)) ^ (kp j) :=
                    fun kp => Finset.prod_pos fun j _ => pow_pos (mw_exp_pos hM _) _
                  refine ⟨y, ?_, ?_⟩
                  · intro p hp
                    have h0 := hy''_eqs _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
                    rw [evalM_substLin hM c' y'' p] at h0
                    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hpos_M _))
                  · intro g hg
                    have h0 := hy''_ineqs _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
                    rw [evalM_substLin hM c' y'' g] at h0
                    exact pos_of_mul_pos_right h0 (le_of_lt (hpos_M _))
              · -- Case 2: rank J = r! Then k = r and det (J.submatrix R₁ id) ≠ 0, so Kantorovich applies!
                push_neg at hrank
                obtain ⟨R₁, C₁, hdet_ne⟩ := hrank
                -- R₁ : Fin r → Fin k is injective (otherwise two equal rows ⇒ det = 0)
                have hR₁_inj : Function.Injective R₁ := by
                  intro i1 i2 heq
                  by_contra hne
                  apply hdet_ne
                  exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp [heq])
                -- C₁ : Fin r → Fin r is injective (otherwise two equal cols ⇒ det = 0)
                have hC₁_inj : Function.Injective C₁ := by
                  intro j1 j2 heq
                  by_contra hne
                  apply hdet_ne
                  exact Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
                have hR₁_surj : Function.Surjective R₁ := by
                  have hcard : Fintype.card (Fin r) = Fintype.card (Fin k) := by
                    have hle : r ≤ k := by
                      simpa using Fintype.card_le_of_injective R₁ hR₁_inj
                    simp; omega
                  exact (Fintype.bijective_iff_injective_and_card R₁).mpr ⟨hR₁_inj, hcard⟩ |>.2
                -- Also C₁ is a bijection, so det (J.submatrix R₁ id) ≠ 0!
                have hdet_id_ne : (J.submatrix R₁ id).det ≠ 0 := by
                  let eC : Equiv.Perm (Fin r) := Equiv.ofBijective C₁
                    (Finite.injective_iff_bijective.mp hC₁_inj)
                  have hsub : J.submatrix R₁ C₁ = (J.submatrix R₁ id).submatrix id eC := rfl
                  rw [hsub, Matrix.det_permute'] at hdet_ne
                  intro h0; rw [h0, mul_zero] at hdet_ne; exact hdet_ne rfl
                -- For each p ∈ eqs, get g_p * expPolyToMvPoly r p = ∑ m, A_p m * H m with g_p(b) ≠ 0
                have heqs_gen : ∀ p ∈ eqs, ∃ (g : MvPolynomial (Fin r ⊕ Fin r) ℤ)
                    (A : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ),
                    evalExpMv g b ≠ 0 ∧ g * expPolyToMvPoly r p = ∑ m, A m * H m := by
                  intro p hp
                  apply hH_gen
                  rw [evalExpMv, aeval_expPolyToMvPoly]
                  exact heqs p hp
                -- Build finite list of extra inequalities g_p^2 > 0
                have hextra : ∃ (gs : List (MvPolynomial (Fin r ⊕ Fin r) ℤ)),
                    (∀ g ∈ gs, evalExpMv g b ≠ 0) ∧
                    (∀ p ∈ eqs, ∃ g ∈ gs, ∃ A : Fin k → MvPolynomial (Fin r ⊕ Fin r) ℤ,
                      g * expPolyToMvPoly r p = ∑ m, A m * H m) := by
                  induction eqs with
                  | nil => exact ⟨[], by simp, by simp⟩
                  | cons p ps ih =>
                      obtain ⟨g0, A0, hg0, hA0⟩ := heqs_gen p (List.mem_cons_self ..)
                      obtain ⟨gs, hgs_ne, hgs_gen⟩ := ih (fun q hq => heqs q (List.mem_cons_of_mem _ hq))
                        (fun q hq => heqs_gen q (List.mem_cons_of_mem _ hq))
                      refine ⟨g0 :: gs, ?_, ?_⟩
                      · intro g hg
                        rcases List.mem_cons.mp hg with rfl | hg'
                        · exact hg0
                        · exact hgs_ne g hg'
                      · intro q hq
                        rcases List.mem_cons.mp hq with rfl | hq'
                        · exact ⟨g0, List.mem_cons_self .., A0, hA0⟩
                        · obtain ⟨g, hg, A, hA⟩ := hgs_gen q hq'
                          exact ⟨g, List.mem_cons_of_mem _ hg, A, hA⟩
                obtain ⟨gs, hgs_ne, hgs_gen⟩ := hextra
                let eqs_H : List ExpPoly := List.ofFn fun i : Fin r => mvPolyToExpPoly (H (R₁ i))
                let ineqs_ext : List ExpPoly :=
                  ineqs ++ gs.map fun g => ExpPoly.mul (mvPolyToExpPoly g) (mvPolyToExpPoly g)
                have hlen_H : eqs_H.length = r := List.length_ofFn
                have hzeros_H : ∀ i : Fin r,
                    (eqs_H.getD i.val (.const 0)).evalR (ExpPoly.extVec b) = 0 := by
                  intro i
                  have hi : i.val < eqs_H.length := hlen_H.symm ▸ i.isLt
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  simp only [eqs_H, List.getElem_ofFn, Fin.eta]
                  rw [evalR_mvPolyToExpPoly]
                  exact hH_zero (R₁ i)
                have hjac_H : (expJacobian r eqs_H b).det ≠ 0 := by
                  have hmat : expJacobian r eqs_H b = J.submatrix R₁ id := by
                    ext i j
                    have hi : i.val < eqs_H.length := hlen_H.symm ▸ i.isLt
                    simp only [expJacobian, Matrix.of_apply, Matrix.submatrix_apply, id_eq, J]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                    simp only [eqs_H, List.getElem_ofFn, Fin.eta]
                    rw [evalR_dExp_mvPolyToExpPoly b (H (R₁ i)) j]
                    simp [evalExpMv, dExpMv]
                  rw [hmat]
                  exact hdet_id_ne
                have hineqs_ext : ∀ g ∈ ineqs_ext, 0 < g.evalR (ExpPoly.extVec b) := by
                  intro g hg
                  rcases List.mem_append.mp hg with hg1 | hg2
                  · exact hineqs g hg1
                  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg2
                    simp only [ExpPoly.evalR, evalR_mvPolyToExpPoly]
                    exact mul_self_pos.mpr (hgs_ne g0 hg0)
                -- Apply Newton–Kantorovich completeness!
                obtain ⟨cert, hcn, hceqs, hcineqs, hcheck⟩ :=
                  checkKantorovichBox_complete r eqs_H ineqs_ext hlen_H b hzeros_H hjac_H hineqs_ext
                -- Extract solution in M from certSentence!
                obtain ⟨y0, hy0_eqs, hy0_ineqs⟩ := evalM_certSentence hM cert hcheck
                let y : Fin r → M := fun j => y0 (Fin.cast hcn.symm j)
                have hy_eq_eval : ∀ p : ExpPoly,
                    p.evalM hM y = p.evalM hM y0 := by
                  intro p
                  induction p with
                  | const a => rfl
                  | varX i =>
                      simp only [ExpPoly.evalM]
                      by_cases hi : i < r
                      · have hi' : i < cert.n := hcn ▸ hi
                        rw [dif_pos hi, dif_pos hi']
                        rfl
                      · have hi' : ¬ i < cert.n := by omega
                        rw [dif_neg hi, dif_neg hi']
                  | varY i =>
                      simp only [ExpPoly.evalM]
                      by_cases hi : i < r
                      · have hi' : i < cert.n := hcn ▸ hi
                        rw [dif_pos hi, dif_pos hi']
                        rfl
                      · have hi' : ¬ i < cert.n := by omega
                        rw [dif_neg hi, dif_neg hi']
                  | add p q ihp ihq =>
                      change p.evalM hM y + q.evalM hM y = p.evalM hM y0 + q.evalM hM y0
                      rw [ihp, ihq]
                  | mul p q ihp ihq =>
                      change p.evalM hM y * q.evalM hM y = p.evalM hM y0 * q.evalM hM y0
                      rw [ihp, ihq]
                have hHM : ∀ m : Fin k, aeval (Sum.elim y (mExp ∘ y)) (H m) = 0 := by
                  intro m
                  obtain ⟨i, rfl⟩ := hR₁_surj m
                  rw [← evalM_mvPolyToExpPoly hM y (H (R₁ i)), hy_eq_eval]
                  apply hy0_eqs
                  rw [hceqs]
                  exact List.mem_ofFn.mpr ⟨i, rfl⟩
                refine ⟨y, ?_, ?_⟩
                · intro p hp
                  obtain ⟨g, hg_mem, A, hA⟩ := hgs_gen p hp
                  have hgsq_pos : 0 < (ExpPoly.mul (mvPolyToExpPoly g) (mvPolyToExpPoly g)).evalM hM y := by
                    rw [hy_eq_eval]
                    apply hy0_ineqs
                    rw [hcineqs]
                    exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg_mem, rfl⟩)
                  have hg_ne : aeval (Sum.elim y (mExp ∘ y)) g ≠ 0 := by
                    intro h0
                    have hval : (ExpPoly.mul (mvPolyToExpPoly g) (mvPolyToExpPoly g)).evalM hM y = 0 := by
                      change (mvPolyToExpPoly g).evalM hM y * (mvPolyToExpPoly g).evalM hM y = 0
                      rw [evalM_mvPolyToExpPoly hM, h0, mul_zero]
                    rw [hval] at hgsq_pos
                    exact lt_irrefl 0 hgsq_pos
                  have hprod0 : aeval (Sum.elim y (mExp ∘ y)) g * p.evalM hM y = 0 := by
                    rw [← aeval_expPolyToMvPoly_M hM y p, ← map_mul, hA, map_sum]
                    apply Finset.sum_eq_zero; intro m _
                    rw [map_mul, hHM m, mul_zero]
                  exact (mul_eq_zero.mp hprod0).resolve_left hg_ne
                · intro g hg
                  rw [hy_eq_eval]
                  apply hy0_ineqs
                  rw [hcineqs]
                  exact List.mem_append_left _ hg

/-! ## Section 4: Flattening Quantifier-Free `REForm`s to `ExpPoly` Systems -/

/-- Check if an `REForm` is quantifier-free. -/
def REForm.isQF : REForm → Bool
  | .bot => true
  | .eq _ _ => true
  | .imp φ ψ => φ.isQF && ψ.isQF
  | .all _ => false

/-- Extract a finite list of true equalities `E` and true disequalities `N` at a real witness `x`
    that tautologically imply `φ` (or `¬ φ`) in EVERY `ringUnaryLang`-structure `M`. -/
lemma qf_extract_literals.{u} {n : ℕ} (x : Fin n → ℝ) :
    ∀ φ : REForm, φ.isQF = true → φ.lcAt n = true → φ.maxFVar = 0 →
      (letI := ringUnaryStructure ℝ Real.exp
       (φ.eval (fun _ => (0 : ℝ)) (List.ofFn x) →
        ∃ E N : List (RETerm × RETerm),
          (∀ p ∈ E, p.1.eval (fun _ => (0 : ℝ)) (List.ofFn x) = p.2.eval (fun _ => (0 : ℝ)) (List.ofFn x)) ∧
          (∀ p ∈ N, p.1.eval (fun _ => (0 : ℝ)) (List.ofFn x) ≠ p.2.eval (fun _ => (0 : ℝ)) (List.ofFn x)) ∧
          (∀ p ∈ E, p.1.lcAt n = true ∧ p.2.lcAt n = true ∧ p.1.maxFVar = 0 ∧ p.2.maxFVar = 0) ∧
          (∀ p ∈ N, p.1.lcAt n = true ∧ p.2.lcAt n = true ∧ p.1.maxFVar = 0 ∧ p.2.maxFVar = 0) ∧
          ∀ (M : Type u) [ringUnaryLang.Structure M] (fenv : ℕ → M) (y : Fin n → M),
            (∀ p ∈ E, p.1.eval fenv (List.ofFn y) = p.2.eval fenv (List.ofFn y)) →
            (∀ p ∈ N, p.1.eval fenv (List.ofFn y) ≠ p.2.eval fenv (List.ofFn y)) →
            φ.eval fenv (List.ofFn y)) ∧
       (¬ φ.eval (fun _ => (0 : ℝ)) (List.ofFn x) →
        ∃ E N : List (RETerm × RETerm),
          (∀ p ∈ E, p.1.eval (fun _ => (0 : ℝ)) (List.ofFn x) = p.2.eval (fun _ => (0 : ℝ)) (List.ofFn x)) ∧
          (∀ p ∈ N, p.1.eval (fun _ => (0 : ℝ)) (List.ofFn x) ≠ p.2.eval (fun _ => (0 : ℝ)) (List.ofFn x)) ∧
          (∀ p ∈ E, p.1.lcAt n = true ∧ p.2.lcAt n = true ∧ p.1.maxFVar = 0 ∧ p.2.maxFVar = 0) ∧
          (∀ p ∈ N, p.1.lcAt n = true ∧ p.2.lcAt n = true ∧ p.1.maxFVar = 0 ∧ p.2.maxFVar = 0) ∧
          ∀ (M : Type u) [ringUnaryLang.Structure M] (fenv : ℕ → M) (y : Fin n → M),
            (∀ p ∈ E, p.1.eval fenv (List.ofFn y) = p.2.eval fenv (List.ofFn y)) →
            (∀ p ∈ N, p.1.eval fenv (List.ofFn y) ≠ p.2.eval fenv (List.ofFn y)) →
            ¬ φ.eval fenv (List.ofFn y))) := by
  letI := ringUnaryStructure ℝ Real.exp
  intro φ hqf hlc hfv
  induction φ with
  | bot =>
      constructor
      · intro h; exact False.elim h
      · intro _
        exact ⟨[], [], by simp, by simp, by simp, by simp, fun _ _ _ _ _ _ h => h⟩
  | eq s t =>
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      simp only [REForm.maxFVar, Nat.max_eq_zero_iff] at hfv
      constructor
      · intro h
        dsimp only [REForm.eval] at h
        refine ⟨[(s, t)], [], by simpa using h, by simp, by simp [hlc, hfv], by simp, ?_⟩
        intro M _ fenv y hE _
        exact hE (s, t) (List.mem_cons_self ..)
      · intro h
        dsimp only [REForm.eval] at h
        refine ⟨[], [(s, t)], by simp, by simpa using h, by simp, by simp [hlc, hfv], ?_⟩
        intro M _ fenv y _ hN
        exact hN (s, t) (List.mem_cons_self ..)
  | imp α β ihα ihβ =>
      simp only [REForm.isQF, Bool.and_eq_true] at hqf
      simp only [REForm.lcAt, Bool.and_eq_true] at hlc
      simp only [REForm.maxFVar, Nat.max_eq_zero_iff] at hfv
      obtain ⟨ihα_pos, ihα_neg⟩ := ihα hqf.1 hlc.1 hfv.1
      obtain ⟨ihβ_pos, ihβ_neg⟩ := ihβ hqf.2 hlc.2 hfv.2
      constructor
      · intro h
        by_cases hα : α.eval (fun _ => 0) (List.ofFn x)
        · obtain ⟨E, N, hER, hNR, hElc, hNlc, hM⟩ := ihβ_pos (h hα)
          exact ⟨E, N, hER, hNR, hElc, hNlc, fun M _ fenv y hE hN _ => hM M fenv y hE hN⟩
        · obtain ⟨E, N, hER, hNR, hElc, hNlc, hM⟩ := ihα_neg hα
          exact ⟨E, N, hER, hNR, hElc, hNlc, fun M _ fenv y hE hN hαM =>
            False.elim (hM M fenv y hE hN hαM)⟩
      · intro h
        have hα : α.eval (fun _ => 0) (List.ofFn x) := by
          by_contra hna; exact h (fun h1 => False.elim (hna h1))
        have hβ : ¬ β.eval (fun _ => 0) (List.ofFn x) := fun hb => h (fun _ => hb)
        obtain ⟨E1, N1, hE1R, hN1R, hE1lc, hN1lc, hM1⟩ := ihα_pos hα
        obtain ⟨E2, N2, hE2R, hN2R, hE2lc, hN2lc, hM2⟩ := ihβ_neg hβ
        refine ⟨E1 ++ E2, N1 ++ N2, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hE1R p h1
          · exact hE2R p h2
        · intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hN1R p h1
          · exact hN2R p h2
        · intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hE1lc p h1
          · exact hE2lc p h2
        · intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hN1lc p h1
          · exact hN2lc p h2
        · intro M _ fenv y hE hN himp
          exact hM2 M fenv y (fun p hp => hE p (List.mem_append_right _ hp))
            (fun p hp => hN p (List.mem_append_right _ hp))
            (himp (hM1 M fenv y (fun p hp => hE p (List.mem_append_left _ hp))
              (fun p hp => hN p (List.mem_append_left _ hp))))
  | all _ => simp [REForm.isQF] at hqf

/-- Predicate: all variable indices appearing in `p : ExpPoly` are `< m`. -/
def ExpPoly.varsLt (m : ℕ) : ExpPoly → Prop
  | .const _ => True
  | .varX i => i < m
  | .varY i => i < m
  | .add p q => p.varsLt m ∧ q.varsLt m
  | .mul p q => p.varsLt m ∧ q.varsLt m

lemma ExpPoly.varsLt_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    ∀ {p : ExpPoly}, p.varsLt m1 → p.varsLt m2
  | .const _, _ => trivial
  | .varX _, hp => Nat.lt_of_lt_of_le hp h
  | .varY _, hp => Nat.lt_of_lt_of_le hp h
  | .add _ _, ⟨hp, hq⟩ => ⟨varsLt_mono h hp, varsLt_mono h hq⟩
  | .mul _ _, ⟨hp, hq⟩ => ⟨varsLt_mono h hp, varsLt_mono h hq⟩

lemma ExpPoly.evalR_ext_agree {m1 m2 : ℕ} (h12 : m1 ≤ m2)
    (x1 : Fin m1 → ℝ) (x2 : Fin m2 → ℝ) (hagree : ∀ i : Fin m1, x2 (Fin.castLE h12 i) = x1 i) :
    ∀ {p : ExpPoly}, p.varsLt m1 → p.evalR (ExpPoly.extVec x2) = p.evalR (ExpPoly.extVec x1)
  | .const _, _ => rfl
  | .varX i, hi => by
      have hi1 : i < m1 := hi
      have hi2 : i < m2 := Nat.lt_of_lt_of_le hi1 h12
      simp only [evalR, extVec, hi1, hi2, ↓reduceDIte]
      exact hagree ⟨i, hi1⟩
  | .varY i, hi => by
      have hi1 : i < m1 := hi
      have hi2 : i < m2 := Nat.lt_of_lt_of_le hi1 h12
      simp only [evalR, extVec, hi1, hi2, ↓reduceDIte]
      exact congr_arg Real.exp (hagree ⟨i, hi1⟩)
  | .add p q, ⟨hp, hq⟩ => by
      simp only [evalR, evalR_ext_agree h12 x1 x2 hagree hp, evalR_ext_agree h12 x1 x2 hagree hq]
  | .mul p q, ⟨hp, hq⟩ => by
      simp only [evalR, evalR_ext_agree h12 x1 x2 hagree hp, evalR_ext_agree h12 x1 x2 hagree hq]

lemma ExpPoly.evalM_ext_agree {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    {m1 m2 : ℕ} (h12 : m1 ≤ m2) (y2 : Fin m2 → M) :
    ∀ {p : ExpPoly}, p.varsLt m1 →
      p.evalM hM y2 = p.evalM hM (fun i : Fin m1 => y2 (Fin.castLE h12 i))
  | .const _, _ => rfl
  | .varX i, hi => by
      have hi1 : i < m1 := hi
      have hi2 : i < m2 := Nat.lt_of_lt_of_le hi1 h12
      simp only [evalM, hi1, hi2, ↓reduceDIte]; rfl
  | .varY i, hi => by
      have hi1 : i < m1 := hi
      have hi2 : i < m2 := Nat.lt_of_lt_of_le hi1 h12
      simp only [evalM, hi1, hi2, ↓reduceDIte]; rfl
  | .add p q, ⟨hp, hq⟩ => by
      simp only [evalM, evalM_ext_agree hM h12 y2 hp, evalM_ext_agree hM h12 y2 hq]
  | .mul p q, ⟨hp, hq⟩ => by
      simp only [evalM, evalM_ext_agree hM h12 y2 hp, evalM_ext_agree hM h12 y2 hq]

/-- Thread-state flattening of a closed `RETerm` (at bound depth `≤ n`) starting from `m0 ≥ n`
    variables. Introduces fresh variables for `.exp` subterms, with no variable shifting needed. -/
lemma flatten_reterm_threaded.{u} {n : ℕ} (t : RETerm) (hlc : t.lcAt n = true) (hfv : t.maxFVar = 0) :
    ∀ (m0 : ℕ) (hn0 : n ≤ m0),
      ∃ (m1 : ℕ) (h01 : m0 ≤ m1) (eqs : List ExpPoly) (p : ExpPoly),
        p.varsLt m1 ∧ (∀ q ∈ eqs, q.varsLt m1) ∧
        (∀ x0 : Fin m0 → ℝ, ∃ x1 : Fin m1 → ℝ,
          (∀ i : Fin m0, x1 (Fin.castLE h01 i) = x0 i) ∧
          (∀ q ∈ eqs, q.evalR (ExpPoly.extVec x1) = 0) ∧
          (letI := ringUnaryStructure ℝ Real.exp
           p.evalR (ExpPoly.extVec x1) =
             t.eval (fun _ => (0 : ℝ)) (List.ofFn fun i : Fin n => x0 (Fin.castLE hn0 i)))) ∧
        (∀ (M : Type u) [ringUnaryLang.Structure M] (hM : ModelsMW M) (fenv : ℕ → M) (y1 : Fin m1 → M),
          (∀ q ∈ eqs, q.evalM hM y1 = mZero) →
          p.evalM hM y1 =
            t.eval fenv (List.ofFn fun i : Fin n => y1 (Fin.castLE (hn0.trans h01) i))) := by
  induction t with
  | fvar k =>
      simp [RETerm.maxFVar] at hfv
  | bvar i =>
      intro m0 hn0
      simp only [RETerm.lcAt, decide_eq_true_eq] at hlc
      refine ⟨m0, le_rfl, [], .varX i, Nat.lt_of_lt_of_le hlc hn0, by simp, ?_, ?_⟩
      · intro x0
        refine ⟨x0, fun _ => rfl, by simp, ?_⟩
        letI := ringUnaryStructure ℝ Real.exp
        simp only [ExpPoly.evalR, ExpPoly.extVec, Nat.lt_of_lt_of_le hlc hn0, ↓reduceDIte,
          RETerm.eval, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hlc] : i < (List.ofFn fun j : Fin n => x0 (Fin.castLE hn0 j)).length),
          List.getElem_ofFn, Option.getD_some]
        rfl
      · intro M _ hM fenv y1 _
        simp only [ExpPoly.evalM, Nat.lt_of_lt_of_le hlc hn0, ↓reduceDIte,
          RETerm.eval, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hlc] : i < (List.ofFn fun j : Fin n => y1 (Fin.castLE (hn0.trans le_rfl) j)).length),
          List.getElem_ofFn, Option.getD_some]
        rfl
  | zero =>
      intro m0 hn0
      refine ⟨m0, le_rfl, [], .const 0, trivial, by simp, ?_, ?_⟩
      · intro x0; exact ⟨x0, fun _ => rfl, by simp, by simp [ExpPoly.evalR]; rfl⟩
      · intro M _ hM fenv y1 _; letI := mwField hM; simp [ExpPoly.evalM]; rfl
  | one =>
      intro m0 hn0
      refine ⟨m0, le_rfl, [], .const 1, trivial, by simp, ?_, ?_⟩
      · intro x0; exact ⟨x0, fun _ => rfl, by simp, by simp [ExpPoly.evalR]; rfl⟩
      · intro M _ hM fenv y1 _; letI := mwField hM; simp [ExpPoly.evalM]; rfl
  | neg s ihs =>
      intro m0 hn0
      obtain ⟨m1, h01, eqs, p, hp_lt, heqs_lt, hR, hM_spec⟩ := ihs hlc hfv m0 hn0
      refine ⟨m1, h01, eqs, .mul (.const (-1)) p, ⟨trivial, hp_lt⟩, heqs_lt, ?_, ?_⟩
      · intro x0
        obtain ⟨x1, hag, heq1, hp1⟩ := hR x0
        refine ⟨x1, hag, heq1, ?_⟩
        letI := ringUnaryStructure ℝ Real.exp
        simp only [ExpPoly.evalR, Int.cast_neg, Int.cast_one]
        change (-1 : ℝ) * p.evalR (ExpPoly.extVec x1) = -(s.eval (fun _ => 0) _)
        rw [hp1]; ring
      · intro M _ hM fenv y1 hy1
        letI := mwField hM
        simp only [ExpPoly.evalM, RETerm.eval]
        change ((-1 : ℤ) : M) * p.evalM hM y1 = -(s.eval fenv _)
        rw [hM_spec M hM fenv y1 hy1]; simp
  | add s t ihs iht =>
      intro m0 hn0
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      simp only [RETerm.maxFVar, Nat.max_eq_zero_iff] at hfv
      obtain ⟨m1, h01, eqs1, p1, hp1_lt, heqs1_lt, hR1, hM1⟩ := ihs hlc.1 hfv.1 m0 hn0
      obtain ⟨m2, h12, eqs2, p2, hp2_lt, heqs2_lt, hR2, hM2⟩ := iht hlc.2 hfv.2 m1 (hn0.trans h01)
      refine ⟨m2, h01.trans h12, eqs1 ++ eqs2, .add p1 p2,
        ⟨ExpPoly.varsLt_mono h12 hp1_lt, hp2_lt⟩, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact ExpPoly.varsLt_mono h12 (heqs1_lt q h1)
        · exact heqs2_lt q h2
      · intro x0
        obtain ⟨x1, hag1, heq1, hp1⟩ := hR1 x0
        obtain ⟨x2, hag2, heq2, hp2⟩ := hR2 x1
        refine ⟨x2, fun i => by rw [← hag1 i, ← hag2 (Fin.castLE h01 i)]; rfl, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · rw [ExpPoly.evalR_ext_agree h12 x1 x2 hag2 (heqs1_lt q h1)]; exact heq1 q h1
          · exact heq2 q h2
        · letI := ringUnaryStructure ℝ Real.exp
          change p1.evalR (ExpPoly.extVec x2) + p2.evalR (ExpPoly.extVec x2) =
            s.eval (fun _ => 0) _ + t.eval (fun _ => 0) _
          rw [ExpPoly.evalR_ext_agree h12 x1 x2 hag2 hp1_lt, hp1, hp2]
          congr 3
          funext i; exact hag1 (Fin.castLE hn0 i)
      · intro M _ hM fenv y2 hy2
        letI := mwField hM
        change p1.evalM hM y2 + p2.evalM hM y2 = s.eval fenv _ + t.eval fenv _
        have hy1 : ∀ q ∈ eqs1, q.evalM hM (fun i : Fin m1 => y2 (Fin.castLE h12 i)) = mZero := by
          intro q hq
          rw [← ExpPoly.evalM_ext_agree hM h12 y2 (heqs1_lt q hq)]
          exact hy2 q (List.mem_append_left _ hq)
        rw [ExpPoly.evalM_ext_agree hM h12 y2 hp1_lt,
          hM1 M hM fenv (fun i : Fin m1 => y2 (Fin.castLE h12 i)) hy1,
          hM2 M hM fenv y2 (fun q hq => hy2 q (List.mem_append_right _ hq))]
        rfl
  | mul s t ihs iht =>
      intro m0 hn0
      simp only [RETerm.lcAt, Bool.and_eq_true] at hlc
      simp only [RETerm.maxFVar, Nat.max_eq_zero_iff] at hfv
      obtain ⟨m1, h01, eqs1, p1, hp1_lt, heqs1_lt, hR1, hM1⟩ := ihs hlc.1 hfv.1 m0 hn0
      obtain ⟨m2, h12, eqs2, p2, hp2_lt, heqs2_lt, hR2, hM2⟩ := iht hlc.2 hfv.2 m1 (hn0.trans h01)
      refine ⟨m2, h01.trans h12, eqs1 ++ eqs2, .mul p1 p2,
        ⟨ExpPoly.varsLt_mono h12 hp1_lt, hp2_lt⟩, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact ExpPoly.varsLt_mono h12 (heqs1_lt q h1)
        · exact heqs2_lt q h2
      · intro x0
        obtain ⟨x1, hag1, heq1, hp1⟩ := hR1 x0
        obtain ⟨x2, hag2, heq2, hp2⟩ := hR2 x1
        refine ⟨x2, fun i => by rw [← hag1 i, ← hag2 (Fin.castLE h01 i)]; rfl, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · rw [ExpPoly.evalR_ext_agree h12 x1 x2 hag2 (heqs1_lt q h1)]; exact heq1 q h1
          · exact heq2 q h2
        · letI := ringUnaryStructure ℝ Real.exp
          change p1.evalR (ExpPoly.extVec x2) * p2.evalR (ExpPoly.extVec x2) =
            s.eval (fun _ => (0 : ℝ)) _ * t.eval (fun _ => (0 : ℝ)) _
          rw [ExpPoly.evalR_ext_agree h12 x1 x2 hag2 hp1_lt, hp1, hp2]
          congr 3
          funext i; exact hag1 (Fin.castLE hn0 i)
      · intro M _ hM fenv y2 hy2
        letI := mwField hM
        change p1.evalM hM y2 * p2.evalM hM y2 = s.eval fenv _ * t.eval fenv _
        have hy1 : ∀ q ∈ eqs1, q.evalM hM (fun i : Fin m1 => y2 (Fin.castLE h12 i)) = mZero := by
          intro q hq
          rw [← ExpPoly.evalM_ext_agree hM h12 y2 (heqs1_lt q hq)]
          exact hy2 q (List.mem_append_left _ hq)
        rw [ExpPoly.evalM_ext_agree hM h12 y2 hp1_lt,
          hM1 M hM fenv (fun i : Fin m1 => y2 (Fin.castLE h12 i)) hy1,
          hM2 M hM fenv y2 (fun q hq => hy2 q (List.mem_append_right _ hq))]
        rfl
  | exp s ihs =>
      intro m0 hn0
      obtain ⟨m1, h01, eqs1, p1, hp1_lt, heqs1_lt, hR1, hM1⟩ := ihs hlc hfv m0 hn0
      let newEq : ExpPoly := .add (.varX m1) (.mul (.const (-1)) p1)
      have hle_succ : m1 ≤ m1 + 1 := Nat.le_succ m1
      refine ⟨m1 + 1, h01.trans hle_succ, newEq :: eqs1, .varY m1,
        Nat.lt_succ_self m1, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | h1
        · exact ⟨Nat.lt_succ_self m1, trivial, ExpPoly.varsLt_mono hle_succ hp1_lt⟩
        · exact ExpPoly.varsLt_mono hle_succ (heqs1_lt q h1)
      · intro x0
        obtain ⟨x1, hag1, heq1, hp1⟩ := hR1 x0
        let x2 : Fin (m1 + 1) → ℝ := Fin.snoc x1 (p1.evalR (ExpPoly.extVec x1))
        have hag2 : ∀ i : Fin m1, x2 (Fin.castLE hle_succ i) = x1 i := fun i =>
          Fin.snoc_castSucc (α := fun _ => ℝ) (p1.evalR (ExpPoly.extVec x1)) x1 i
        refine ⟨x2, fun i => by rw [← hag1 i, ← hag2 (Fin.castLE h01 i)]; rfl, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | h1
          · simp only [newEq, ExpPoly.evalR, ExpPoly.extVec, Nat.lt_succ_self m1, ↓reduceDIte]
            rw [ExpPoly.evalR_ext_agree hle_succ x1 x2 hag2 hp1_lt]
            have hlast : x2 ⟨m1, Nat.lt_succ_self m1⟩ = p1.evalR (ExpPoly.extVec x1) :=
              Fin.snoc_last (α := fun _ => ℝ) (p1.evalR (ExpPoly.extVec x1)) x1
            rw [hlast]; ring
          · rw [ExpPoly.evalR_ext_agree hle_succ x1 x2 hag2 (heqs1_lt q h1)]; exact heq1 q h1
        · letI := ringUnaryStructure ℝ Real.exp
          simp only [ExpPoly.evalR, ExpPoly.extVec, Nat.lt_succ_self m1, ↓reduceDIte]
          have hlast : x2 ⟨m1, Nat.lt_succ_self m1⟩ = p1.evalR (ExpPoly.extVec x1) :=
            Fin.snoc_last (α := fun _ => ℝ) (p1.evalR (ExpPoly.extVec x1)) x1
          rw [hlast, hp1]; rfl
      · intro M _ hM fenv y2 hy2
        letI := mwField hM
        have hy1 : ∀ q ∈ eqs1, q.evalM hM (fun i : Fin m1 => y2 (Fin.castLE hle_succ i)) = mZero := by
          intro q hq
          rw [← ExpPoly.evalM_ext_agree hM hle_succ y2 (heqs1_lt q hq)]
          exact hy2 q (List.mem_cons_of_mem _ hq)
        have hnew := hy2 newEq (List.mem_cons_self ..)
        simp only [newEq, ExpPoly.evalM, Nat.lt_succ_self m1, ↓reduceDIte] at hnew
        change y2 ⟨m1, Nat.lt_succ_self m1⟩ + ((-1 : ℤ) : M) * p1.evalM hM y2 = 0 at hnew
        have hy_last : y2 ⟨m1, Nat.lt_succ_self m1⟩ = p1.evalM hM y2 := by
          have : y2 ⟨m1, Nat.lt_succ_self m1⟩ - p1.evalM hM y2 = 0 := by
            simpa [sub_eq_add_neg] using hnew
          exact sub_eq_zero.mp this
        simp only [ExpPoly.evalM, Nat.lt_succ_self m1, ↓reduceDIte]
        rw [hy_last, ExpPoly.evalM_ext_agree hM hle_succ y2 hp1_lt,
          hM1 M hM fenv (fun i : Fin m1 => y2 (Fin.castLE hle_succ i)) hy1]
        rfl

/-- Flatten a list of `(s, t)` term pairs into `ExpPoly` difference polynomials `(p_s - p_t)`. -/
lemma flatten_term_pairs.{u} {n : ℕ} (pairs : List (RETerm × RETerm))
    (hvalid : ∀ p ∈ pairs, p.1.lcAt n = true ∧ p.2.lcAt n = true ∧
      p.1.maxFVar = 0 ∧ p.2.maxFVar = 0) :
    ∀ (m0 : ℕ) (hn0 : n ≤ m0),
      ∃ (m1 : ℕ) (h01 : m0 ≤ m1) (defEqs : List ExpPoly) (diffs : List ExpPoly),
        (∀ q ∈ defEqs, q.varsLt m1) ∧ (∀ d ∈ diffs, d.varsLt m1) ∧
        (∀ x0 : Fin m0 → ℝ, ∃ x1 : Fin m1 → ℝ,
          (∀ i : Fin m0, x1 (Fin.castLE h01 i) = x0 i) ∧
          (∀ q ∈ defEqs, q.evalR (ExpPoly.extVec x1) = 0) ∧
          (letI := ringUnaryStructure ℝ Real.exp
           ∀ (p : RETerm × RETerm) (d : ExpPoly),
             (p, d) ∈ pairs.zip diffs →
             d.evalR (ExpPoly.extVec x1) =
               p.1.eval (fun _ => (0 : ℝ)) (List.ofFn fun i : Fin n => x0 (Fin.castLE hn0 i)) -
               p.2.eval (fun _ => (0 : ℝ)) (List.ofFn fun i : Fin n => x0 (Fin.castLE hn0 i)))) ∧
        diffs.length = pairs.length ∧
        (∀ (M : Type u) [ringUnaryLang.Structure M] (hM : ModelsMW M) (fenv : ℕ → M) (y1 : Fin m1 → M),
          (∀ q ∈ defEqs, q.evalM hM y1 = mZero) →
          letI := mwField hM
          ∀ (p : RETerm × RETerm) (d : ExpPoly),
            (p, d) ∈ pairs.zip diffs →
            d.evalM hM y1 =
              p.1.eval fenv (List.ofFn fun i : Fin n => y1 (Fin.castLE (hn0.trans h01) i)) -
              p.2.eval fenv (List.ofFn fun i : Fin n => y1 (Fin.castLE (hn0.trans h01) i))) := by
  induction pairs with
  | nil =>
      intro m0 hn0
      exact ⟨m0, le_rfl, [], [], by simp, by simp,
        fun x0 => ⟨x0, fun _ => rfl, by simp, by simp⟩, rfl, by simp⟩
  | cons pr rest ih =>
      intro m0 hn0
      have hv0 := hvalid pr (List.mem_cons_self ..)
      have hvrest : ∀ p ∈ rest, p.1.lcAt n = true ∧ p.2.lcAt n = true ∧
          p.1.maxFVar = 0 ∧ p.2.maxFVar = 0 :=
        fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
      obtain ⟨m1, h01, eqs1, p1, hp1_lt, heqs1_lt, hR1, hM1⟩ :=
        flatten_reterm_threaded pr.1 hv0.1 hv0.2.2.1 m0 hn0
      obtain ⟨m2, h12, eqs2, p2, hp2_lt, heqs2_lt, hR2, hM2⟩ :=
        flatten_reterm_threaded pr.2 hv0.2.1 hv0.2.2.2 m1 (hn0.trans h01)
      obtain ⟨m3, h23, eqs3, diffs3, heqs3_lt, hdiffs3_lt, hR3, hlen3, hM3⟩ :=
        ih hvrest m2 ((hn0.trans h01).trans h12)
      let d0 : ExpPoly := .add p1 (.mul (.const (-1)) p2)
      have h02 : m0 ≤ m2 := h01.trans h12
      have h13 : m1 ≤ m3 := h12.trans h23
      have h03 : m0 ≤ m3 := h02.trans h23
      refine ⟨m3, h03, eqs1 ++ eqs2 ++ eqs3, d0 :: diffs3, ?_, ?_, ?_, by simp [hlen3], ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with h12' | h3
        · rcases List.mem_append.mp h12' with h1 | h2
          · exact ExpPoly.varsLt_mono h13 (heqs1_lt q h1)
          · exact ExpPoly.varsLt_mono h23 (heqs2_lt q h2)
        · exact heqs3_lt q h3
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd3
        · exact ⟨ExpPoly.varsLt_mono h13 hp1_lt, trivial, ExpPoly.varsLt_mono h23 hp2_lt⟩
        · exact hdiffs3_lt d hd3
      · intro x0
        obtain ⟨x1, hag1, heq1, hp1⟩ := hR1 x0
        obtain ⟨x2, hag2, heq2, hp2⟩ := hR2 x1
        obtain ⟨x3, hag3, heq3, hdiffs_R3⟩ := hR3 x2
        have hag13 : ∀ i : Fin m1, x3 (Fin.castLE h13 i) = x1 i := fun i => by
          rw [← hag2 i, ← hag3 (Fin.castLE h12 i)]; rfl
        have hag03 : ∀ i : Fin m0, x3 (Fin.castLE h03 i) = x0 i := fun i => by
          rw [← hag1 i, ← hag13 (Fin.castLE h01 i)]; rfl
        refine ⟨x3, hag03, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with h12' | h3
          · rcases List.mem_append.mp h12' with h1 | h2
            · rw [ExpPoly.evalR_ext_agree h13 x1 x3 hag13 (heqs1_lt q h1)]; exact heq1 q h1
            · rw [ExpPoly.evalR_ext_agree h23 x2 x3 hag3 (heqs2_lt q h2)]; exact heq2 q h2
          · exact heq3 q h3
        · letI := ringUnaryStructure ℝ Real.exp
          intro p d hpd
          simp only [List.zip_cons_cons, List.mem_cons] at hpd
          rcases hpd with heq | hmem
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            simp only [d0, ExpPoly.evalR, Int.cast_neg, Int.cast_one]
            rw [ExpPoly.evalR_ext_agree h13 x1 x3 hag13 hp1_lt,
              ExpPoly.evalR_ext_agree h23 x2 x3 hag3 hp2_lt, hp1, hp2]
            have hfn : (fun i : Fin n => x1 (Fin.castLE (hn0.trans h01) i)) =
                (fun i : Fin n => x0 (Fin.castLE hn0 i)) := funext fun i => hag1 (Fin.castLE hn0 i)
            rw [hfn]; ring
          · have h := hdiffs_R3 p d hmem
            have hfn : (fun i : Fin n => x2 (Fin.castLE ((hn0.trans h01).trans h12) i)) =
                (fun i : Fin n => x0 (Fin.castLE hn0 i)) := funext fun i =>
              (hag2 (Fin.castLE (hn0.trans h01) i)).trans (hag1 (Fin.castLE hn0 i))
            rwa [hfn] at h
      · intro M _ hM fenv y3 hy3
        letI := mwField hM
        have hy1 : ∀ q ∈ eqs1, q.evalM hM (fun i : Fin m1 => y3 (Fin.castLE h13 i)) = mZero := by
          intro q hq
          rw [← ExpPoly.evalM_ext_agree hM h13 y3 (heqs1_lt q hq)]
          exact hy3 q (List.mem_append_left _ (List.mem_append_left _ hq))
        have hy2 : ∀ q ∈ eqs2, q.evalM hM (fun i : Fin m2 => y3 (Fin.castLE h23 i)) = mZero := by
          intro q hq
          rw [← ExpPoly.evalM_ext_agree hM h23 y3 (heqs2_lt q hq)]
          exact hy3 q (List.mem_append_left _ (List.mem_append_right _ hq))
        have hy3' : ∀ q ∈ eqs3, q.evalM hM y3 = mZero := fun q hq =>
          hy3 q (List.mem_append_right _ hq)
        intro p d hpd
        simp only [List.zip_cons_cons, List.mem_cons] at hpd
        rcases hpd with heq | hmem
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          change p1.evalM hM y3 + ((-1 : ℤ) : M) * p2.evalM hM y3 = _
          rw [ExpPoly.evalM_ext_agree hM h13 y3 hp1_lt,
            ExpPoly.evalM_ext_agree hM h23 y3 hp2_lt,
            hM1 M hM fenv (fun i : Fin m1 => y3 (Fin.castLE h13 i)) hy1,
            hM2 M hM fenv (fun i : Fin m2 => y3 (Fin.castLE h23 i)) hy2]
          simp [sub_eq_add_neg]
        · exact hM3 M hM fenv y3 hy3' p d hmem

/-- **Macintyre–Wilkie Part A (Existential Completeness)**:
    Assuming Real Schanuel's Conjecture, every existential sentence `∃ x₁ … xₙ, ψ(x)` (with `ψ`
    quantifier-free, locally closed at `n`, no free variables) that holds in `(ℝ, Real.exp)`
    holds in EVERY model `M ⊨ mwAxioms`. -/
theorem schanuel_existential_complete.{u} (hSchanuel : RealSchanuelProp)
    {n : ℕ} (ψ : REForm) (hqf : ψ.isQF = true) (hlc : ψ.lcAt n = true) (hfv : ψ.maxFVar = 0)
    (hreal : letI := ringUnaryStructure ℝ Real.exp; (REForm.exN n ψ).eval (fun _ => (0 : ℝ)) []) :
    ∀ (M : Type u) [ringUnaryLang.Structure M], ModelsMW M →
      ∀ fenv : ℕ → M, (REForm.exN n ψ).eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  rw [REForm.eval_exN] at hreal
  obtain ⟨x, hx⟩ := hreal
  rw [List.append_nil] at hx
  obtain ⟨E, N, hER, hNR, hElc, hNlc, hM_imp⟩ :=
    (qf_extract_literals.{u} x ψ hqf hlc hfv).1 hx
  -- Flatten E and N
  obtain ⟨m1, hn1, defE, diffsE, hdefE_lt, hdiffsE_lt, hRE, hlenE, hME⟩ :=
    flatten_term_pairs.{u} E hElc n le_rfl
  obtain ⟨m2, h12, defN, diffsN, hdefN_lt, hdiffsN_lt, hRN, hlenN, hMN⟩ :=
    flatten_term_pairs.{u} N hNlc m1 hn1
  -- Build real witness x2 : Fin m2 → ℝ
  obtain ⟨x1, hag1, hdefE_R, hdiffsE_R⟩ := hRE x
  obtain ⟨x2, hag2, hdefN_R, hdiffsN_R⟩ := hRN x1
  let allEqs : List ExpPoly := defE ++ diffsE ++ defN
  let allIneqs : List ExpPoly := diffsN.map fun d => ExpPoly.mul d d
  have hallEqs_R : ∀ q ∈ allEqs, q.evalR (ExpPoly.extVec x2) = 0 := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | hdefN
    · rcases List.mem_append.mp h1 with hdefE | hdiffE
      · rw [ExpPoly.evalR_ext_agree h12 x1 x2 hag2 (hdefE_lt q hdefE)]
        exact hdefE_R q hdefE
      · rw [ExpPoly.evalR_ext_agree h12 x1 x2 hag2 (hdiffsE_lt q hdiffE)]
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hdiffE
        have hidxE : idx < E.length := hlenE ▸ hidx
        have hzip : (E[idx], diffsE[idx]) ∈ E.zip diffsE := by
          rw [List.mem_iff_getElem]
          exact ⟨idx, by simp [hidxE, hidx], by simp⟩
        rw [hdiffsE_R E[idx] diffsE[idx] hzip]
        have heq := hER E[idx] (List.getElem_mem hidxE)
        exact sub_eq_zero.mpr heq
    · exact hdefN_R q hdefN
  have hallIneqs_R : ∀ g ∈ allIneqs, 0 < g.evalR (ExpPoly.extVec x2) := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
    have hidxN : idx < N.length := hlenN ▸ hidx
    have hzip : (N[idx], diffsN[idx]) ∈ N.zip diffsN := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hidxN, hidx], by simp⟩
    simp only [ExpPoly.evalR]
    rw [hdiffsN_R N[idx] diffsN[idx] hzip]
    have hfn : (fun i : Fin n => x1 (Fin.castLE hn1 i)) = x := funext fun i => hag1 i
    rw [hfn]
    exact mul_self_pos.mpr (sub_ne_zero.mpr (hNR N[idx] (List.getElem_mem hidxN)))
  -- Transfer to any model M ⊨ mwAxioms!
  intro M _ hM fenv
  letI := mwField hM; letI := mwLinearOrder hM
  haveI : IsStrictOrderedRing M := mwIsStrictOrderedRing hM
  obtain ⟨y2, hy2_eqs, hy2_ineqs⟩ :=
    schanuel_existential_system hSchanuel hM m2 allEqs allIneqs ⟨x2, hallEqs_R, hallIneqs_R⟩
  let y : Fin n → M := fun i => y2 (Fin.castLE (hn1.trans h12) i)
  rw [REForm.eval_exN]
  refine ⟨y, ?_⟩
  rw [List.append_nil]
  apply hM_imp M fenv y
  · intro pr hpr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpr
    have hidxD : idx < diffsE.length := hlenE.symm ▸ hidx
    have hzip : (E[idx], diffsE[idx]) ∈ E.zip diffsE := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hidx, hidxD], by simp⟩
    have hdefE_M : ∀ q ∈ defE, q.evalM hM (fun i : Fin m1 => y2 (Fin.castLE h12 i)) = 0 := by
      intro q hq
      rw [← ExpPoly.evalM_ext_agree hM h12 y2 (hdefE_lt q hq)]
      exact hy2_eqs q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hd_eq := hME M hM fenv (fun i : Fin m1 => y2 (Fin.castLE h12 i)) hdefE_M
      E[idx] diffsE[idx] hzip
    have hd_zero : diffsE[idx].evalM hM (fun i : Fin m1 => y2 (Fin.castLE h12 i)) = 0 := by
      rw [← ExpPoly.evalM_ext_agree hM h12 y2 (hdiffsE_lt _ (List.getElem_mem hidxD))]
      exact hy2_eqs _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hidxD)))
    rw [hd_zero] at hd_eq
    exact sub_eq_zero.mp hd_eq.symm
  · intro pr hpr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpr
    have hidxD : idx < diffsN.length := hlenN.symm ▸ hidx
    have hzip : (N[idx], diffsN[idx]) ∈ N.zip diffsN := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hidx, hidxD], by simp⟩
    have hdefN_M : ∀ q ∈ defN, q.evalM hM y2 = 0 := fun q hq =>
      hy2_eqs q (List.mem_append_right _ hq)
    have hd_eq := hMN M hM fenv y2 hdefN_M N[idx] diffsN[idx] hzip
    have hsq_pos : 0 < (ExpPoly.mul diffsN[idx] diffsN[idx]).evalM hM y2 :=
      hy2_ineqs _ (List.mem_map.mpr ⟨diffsN[idx], List.getElem_mem hidxD, rfl⟩)
    intro heq
    have hd0 : diffsN[idx].evalM hM y2 = 0 := by
      rw [hd_eq, heq, sub_self]
    have hsq0 : (ExpPoly.mul diffsN[idx] diffsN[idx]).evalM hM y2 = 0 := by
      change diffsN[idx].evalM hM y2 * diffsN[idx].evalM hM y2 = 0
      rw [hd0, mul_zero]
    rw [hsq0] at hsq_pos
    exact lt_irrefl 0 hsq_pos

end FODecide.RealExp


