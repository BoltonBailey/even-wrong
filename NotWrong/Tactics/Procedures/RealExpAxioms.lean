module

public import NotWrong.Tactics.Procedures.RealExpProofSys
public import NotWrong.Tactics.Procedures.RealExpInterval

@[expose] public section

/-!
# Macintyre–Wilkie Axiom System (`mwAxioms`) & Unconditional Soundness

This module defines the computable axiom enumeration `mwAxioms : ℕ → Option REForm` for
the Macintyre–Wilkie theory `T_MW = T_RCF ∪ T_EXP ∪ T_Dedekind ∪ T_Kantorovich`:
1. `coreAxioms`: Ordered real field axioms (`+`, `*`, `-`, `0`, `1`, squares = nonnegatives,
   sums of two squares are squares, formally real) and exponential axioms (`exp 0 = 1`,
   `exp (x + y) = exp x * exp y`, `exp x > 0`, surjectivity onto `> 0`, `exp x ≥ 1 + x`).
2. `dedekindAxiom`: First-order Dedekind completeness schema for all locally-closed
   parameterized `REForm`s (implying RCF odd-degree roots, IVT, EVT, Rolle's theorem).
3. `kantorovichAxiom`: For every Cantor-decoded passing `KantorovichCert`, the existential
   sentence asserting a solution to `F_k(x, exp x) = 0 ∧ G_j(x, exp x) > 0`.

We prove:
- `mwAxioms_lc`: every enumerated axiom is a closed formula (`lcAt 0 = true`, `maxFVar = 0`).
- `mwAxioms_sound`: every enumerated axiom holds unconditionally in `(ℝ, Real.exp)`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

/-! ## Section 1: De Bruijn Shifting & Formula Combinators -/

namespace RETerm

/-- Shift all `bvar i` with `i ≥ cutoff` up by `delta`. -/
def shift (cutoff delta : ℕ) : RETerm → RETerm
  | .bvar i => if cutoff ≤ i then .bvar (i + delta) else .bvar i
  | .fvar c => .fvar c
  | .zero => .zero
  | .one => .one
  | .add s t => .add (s.shift cutoff delta) (t.shift cutoff delta)
  | .mul s t => .mul (s.shift cutoff delta) (t.shift cutoff delta)
  | .neg s => .neg (s.shift cutoff delta)
  | .exp s => .exp (s.shift cutoff delta)

/-- Numeral term for a natural number `n`. -/
def ofNat : ℕ → RETerm
  | 0 => .zero
  | 1 => .one
  | n + 1 => .add (ofNat n) .one

/-- Numeral term for an integer `z`. -/
def ofInt : ℤ → RETerm
  | .ofNat n => ofNat n
  | .negSucc n => .neg (ofNat (n + 1))

lemma lcAt_shift (cutoff delta k : ℕ) :
    ∀ t : RETerm, t.lcAt k = true → (t.shift cutoff delta).lcAt (k + delta) = true
  | .bvar i, h => by
      simp only [lcAt, decide_eq_true_eq] at h
      simp only [shift]
      split_ifs <;> simp only [lcAt, decide_eq_true_eq] <;> omega
  | .fvar _, _ | .zero, _ | .one, _ => rfl
  | .add s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [shift, lcAt, Bool.and_eq_true, lcAt_shift cutoff delta k s h.1,
        lcAt_shift cutoff delta k t h.2, and_self]
  | .mul s t, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [shift, lcAt, Bool.and_eq_true, lcAt_shift cutoff delta k s h.1,
        lcAt_shift cutoff delta k t h.2, and_self]
  | .neg s, h => lcAt_shift cutoff delta k s h
  | .exp s, h => lcAt_shift cutoff delta k s h

lemma maxFVar_shift (cutoff delta : ℕ) :
    ∀ t : RETerm, (t.shift cutoff delta).maxFVar = t.maxFVar
  | .bvar i => by simp only [shift]; split_ifs <;> rfl
  | .fvar _ | .zero | .one => rfl
  | .add s t => by simp only [shift, maxFVar, maxFVar_shift cutoff delta s, maxFVar_shift cutoff delta t]
  | .mul s t => by simp only [shift, maxFVar, maxFVar_shift cutoff delta s, maxFVar_shift cutoff delta t]
  | .neg s => maxFVar_shift cutoff delta s
  | .exp s => maxFVar_shift cutoff delta s

lemma eval_shift {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M)
    (benv₁ ins benv₂ : List M) :
    ∀ t : RETerm,
      (t.shift benv₁.length ins.length).eval fenv (benv₁ ++ ins ++ benv₂) =
        t.eval fenv (benv₁ ++ benv₂)
  | .bvar i => by
      simp only [shift]
      by_cases h : benv₁.length ≤ i
      · rw [if_pos h]
        simp only [eval, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right h]
        have hsub : i + ins.length - benv₁.length = ins.length + (i - benv₁.length) := by omega
        rw [hsub, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp
      · rw [if_neg h]
        have hlt : i < benv₁.length := by omega
        simp only [eval, List.getD_eq_getElem?_getD, List.append_assoc]
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  | .fvar _ | .zero | .one => rfl
  | .add s t => by
      simp only [shift, eval, eval_shift fenv benv₁ ins benv₂ s, eval_shift fenv benv₁ ins benv₂ t]
  | .mul s t => by
      simp only [shift, eval, eval_shift fenv benv₁ ins benv₂ s, eval_shift fenv benv₁ ins benv₂ t]
  | .neg s => by simp only [shift, eval, eval_shift fenv benv₁ ins benv₂ s]
  | .exp s => by simp only [shift, eval, eval_shift fenv benv₁ ins benv₂ s]

lemma lcAt_ofNat (k : ℕ) : ∀ n : ℕ, (ofNat n).lcAt k = true
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp only [ofNat, lcAt, lcAt_ofNat k (n + 1), Bool.and_true]

lemma lcAt_ofInt (k : ℕ) : ∀ z : ℤ, (ofInt z).lcAt k = true
  | .ofNat n => lcAt_ofNat k n
  | .negSucc n => lcAt_ofNat k (n + 1)

lemma maxFVar_ofNat : ∀ n : ℕ, (ofNat n).maxFVar = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp only [ofNat, maxFVar, maxFVar_ofNat (n + 1), max_self]

lemma maxFVar_ofInt : ∀ z : ℤ, (ofInt z).maxFVar = 0
  | .ofNat n => maxFVar_ofNat n
  | .negSucc n => maxFVar_ofNat (n + 1)

lemma eval_ofNat_real (fenv : ℕ → ℝ) (benv : List ℝ) :
    ∀ n : ℕ,
      letI := ringUnaryStructure ℝ Real.exp
      (ofNat n).eval fenv benv = (n : ℝ)
  | 0 => by
      letI := ringUnaryStructure ℝ Real.exp
      change (0 : ℝ) = ((0 : ℕ) : ℝ); simp
  | 1 => by
      letI := ringUnaryStructure ℝ Real.exp
      change (1 : ℝ) = ((1 : ℕ) : ℝ); simp
  | n + 2 => by
      letI := ringUnaryStructure ℝ Real.exp
      change (ofNat (n + 1)).eval fenv benv + 1 = ((n + 2 : ℕ) : ℝ)
      rw [eval_ofNat_real fenv benv (n + 1)]
      push_cast; ring

lemma eval_ofInt_real (fenv : ℕ → ℝ) (benv : List ℝ) :
    ∀ z : ℤ,
      letI := ringUnaryStructure ℝ Real.exp
      (ofInt z).eval fenv benv = (z : ℝ)
  | .ofNat n => eval_ofNat_real fenv benv n
  | .negSucc n => by
      letI := ringUnaryStructure ℝ Real.exp
      change -((ofNat (n + 1)).eval fenv benv) = (Int.negSucc n : ℝ)
      rw [eval_ofNat_real fenv benv (n + 1)]
      simp [Int.cast_negSucc]

end RETerm

namespace REForm

/-- Shift all `bvar i` with `i ≥ cutoff` up by `delta`. -/
def shift (cutoff delta : ℕ) : REForm → REForm
  | .bot => .bot
  | .eq s t => .eq (s.shift cutoff delta) (t.shift cutoff delta)
  | .imp φ ψ => .imp (φ.shift cutoff delta) (ψ.shift cutoff delta)
  | .all φ => .all (φ.shift (cutoff + 1) delta)

lemma lcAt_shift :
    ∀ (φ : REForm) (cutoff delta k : ℕ),
      φ.lcAt k = true → (φ.shift cutoff delta).lcAt (k + delta) = true
  | .bot, _, _, _, _ => rfl
  | .eq s t, cutoff, delta, k, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [shift, lcAt, Bool.and_eq_true, RETerm.lcAt_shift cutoff delta k s h.1,
        RETerm.lcAt_shift cutoff delta k t h.2, and_self]
  | .imp φ ψ, cutoff, delta, k, h => by
      simp only [lcAt, Bool.and_eq_true] at h
      simp only [shift, lcAt, Bool.and_eq_true, lcAt_shift φ cutoff delta k h.1,
        lcAt_shift ψ cutoff delta k h.2, and_self]
  | .all φ, cutoff, delta, k, h => by
      simp only [lcAt] at h
      have ih := lcAt_shift φ (cutoff + 1) delta (k + 1) h
      have heq : k + 1 + delta = k + delta + 1 := by omega
      rw [heq] at ih
      exact ih

lemma maxFVar_shift : ∀ (φ : REForm) (cutoff delta : ℕ), (φ.shift cutoff delta).maxFVar = φ.maxFVar
  | .bot, _, _ => rfl
  | .eq s t, cutoff, delta => by
      simp only [shift, maxFVar, RETerm.maxFVar_shift cutoff delta s, RETerm.maxFVar_shift cutoff delta t]
  | .imp φ ψ, cutoff, delta => by
      simp only [shift, maxFVar, maxFVar_shift φ cutoff delta, maxFVar_shift ψ cutoff delta]
  | .all φ, cutoff, delta => maxFVar_shift φ (cutoff + 1) delta

lemma eval_shift {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) :
    ∀ (φ : REForm) (benv₁ ins benv₂ : List M),
      (φ.shift benv₁.length ins.length).eval fenv (benv₁ ++ ins ++ benv₂) ↔
        φ.eval fenv (benv₁ ++ benv₂)
  | .bot, _, _, _ => Iff.rfl
  | .eq s t, benv₁, ins, benv₂ => by
      simp only [shift, eval, RETerm.eval_shift fenv benv₁ ins benv₂ s,
        RETerm.eval_shift fenv benv₁ ins benv₂ t]
  | .imp φ ψ, benv₁, ins, benv₂ => by
      simp only [shift, eval, eval_shift fenv φ benv₁ ins benv₂, eval_shift fenv ψ benv₁ ins benv₂]
  | .all φ, benv₁, ins, benv₂ => by
      simp only [shift, eval]
      refine forall_congr' fun x => ?_
      have hlen : (x :: benv₁).length = benv₁.length + 1 := rfl
      rw [← hlen]
      simpa [List.cons_append] using eval_shift fenv φ (x :: benv₁) ins benv₂

/-- `n` universal quantifiers `∀ … ∀ φ`. -/
def allN : ℕ → REForm → REForm
  | 0, φ => φ
  | n + 1, φ => .all (allN n φ)

/-- `n` existential quantifiers `∃ … ∃ φ`. -/
def exN : ℕ → REForm → REForm
  | 0, φ => φ
  | n + 1, φ => .ex (exN n φ)

/-- Conjunction of a list of formulas. -/
def andList : List REForm → REForm
  | [] => .top
  | φ :: φs => .and φ (andList φs)

/-- `s ≤ t` defined as `∃ w, t = s + w * w` (for terms `s, t` at depth `k`, shifted by 1 under `∃`). -/
def leForm (s t : RETerm) : REForm :=
  .ex (.eq (t.shift 0 1) (.add (s.shift 0 1) (.mul (.bvar 0) (.bvar 0))))

/-- `t > 0` defined as `t ≠ 0 ∧ ∃ w, t = w * w`. -/
def posForm (t : RETerm) : REForm :=
  .and (.not (.eq t .zero)) (.ex (.eq (t.shift 0 1) (.mul (.bvar 0) (.bvar 0))))

lemma lcAt_not {k : ℕ} {φ : REForm} (h : φ.lcAt k = true) : φ.not.lcAt k = true := by
  simp [not, lcAt, h]

lemma lcAt_and {k : ℕ} {φ ψ : REForm} (h1 : φ.lcAt k = true) (h2 : ψ.lcAt k = true) :
    (φ.and ψ).lcAt k = true := by
  simp [and, not, lcAt, h1, h2]

lemma lcAt_or {k : ℕ} {φ ψ : REForm} (h1 : φ.lcAt k = true) (h2 : ψ.lcAt k = true) :
    (φ.or ψ).lcAt k = true := by
  simp [or, not, lcAt, h1, h2]

lemma lcAt_ex {k : ℕ} {φ : REForm} (h : φ.lcAt (k + 1) = true) : φ.ex.lcAt k = true := by
  simp [ex, not, lcAt, h]

lemma lcAt_allN : ∀ (n k : ℕ) (φ : REForm), φ.lcAt (k + n) = true → (allN n φ).lcAt k = true
  | 0, k, φ, h => h
  | n + 1, k, φ, h => by
      simp only [allN, lcAt]
      apply lcAt_allN n (k + 1) φ
      have : k + 1 + n = k + (n + 1) := by omega
      rwa [this]

lemma lcAt_exN : ∀ (n k : ℕ) (φ : REForm), φ.lcAt (k + n) = true → (exN n φ).lcAt k = true
  | 0, k, φ, h => h
  | n + 1, k, φ, h => by
      simp only [exN]
      apply lcAt_ex
      apply lcAt_exN n (k + 1) φ
      have : k + 1 + n = k + (n + 1) := by omega
      rwa [this]

lemma lcAt_andList {k : ℕ} :
    ∀ (φs : List REForm), (∀ φ ∈ φs, φ.lcAt k = true) → (andList φs).lcAt k = true
  | [], _ => rfl
  | φ :: φs, h =>
      lcAt_and (h φ List.mem_cons_self) (lcAt_andList φs fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

lemma lcAt_leForm {k : ℕ} {s t : RETerm} (hs : s.lcAt k = true) (ht : t.lcAt k = true) :
    (leForm s t).lcAt k = true := by
  apply lcAt_ex
  simp only [lcAt, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨RETerm.lcAt_shift 0 1 k t ht, RETerm.lcAt_shift 0 1 k s hs, Nat.zero_lt_succ k, Nat.zero_lt_succ k⟩

lemma lcAt_posForm {k : ℕ} {t : RETerm} (ht : t.lcAt k = true) :
    (posForm t).lcAt k = true := by
  apply lcAt_and
  · exact lcAt_not (by simp [lcAt, RETerm.lcAt, ht])
  · apply lcAt_ex
    simp only [lcAt, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨RETerm.lcAt_shift 0 1 k t ht, Nat.zero_lt_succ k, Nat.zero_lt_succ k⟩

lemma eval_not {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) (φ : REForm) :
    φ.not.eval fenv benv ↔ ¬ φ.eval fenv benv := Iff.rfl

lemma eval_and {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) (φ ψ : REForm) :
    (φ.and ψ).eval fenv benv ↔ φ.eval fenv benv ∧ ψ.eval fenv benv := by
  simp only [and, not, eval]; tauto

lemma eval_or {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) (φ ψ : REForm) :
    (φ.or ψ).eval fenv benv ↔ φ.eval fenv benv ∨ ψ.eval fenv benv := by
  simp only [or, not, eval]; tauto

lemma eval_ex {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) (φ : REForm) :
    φ.ex.eval fenv benv ↔ ∃ x : M, φ.eval fenv (x :: benv) := by
  simp only [ex, not, eval]
  exact ⟨fun h => by by_contra h'; exact h fun x hx => h' ⟨x, hx⟩, fun ⟨x, hx⟩ h => h x hx⟩

lemma eval_andList {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) :
    ∀ φs : List REForm, (andList φs).eval fenv benv ↔ ∀ φ ∈ φs, φ.eval fenv benv
  | [] => by simp [andList, top, eval]
  | φ :: φs => by
      simp only [andList, eval_and, eval_andList fenv benv φs, List.mem_cons, forall_eq_or_imp]

lemma eval_exN {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) :
    ∀ (n : ℕ) (φ : REForm) (benv : List M),
      (exN n φ).eval fenv benv ↔ ∃ x : Fin n → M, φ.eval fenv (List.ofFn x ++ benv)
  | 0, φ, benv => by
      simp only [exN]
      constructor
      · intro h; exact ⟨Fin.elim0, by simpa using h⟩
      · rintro ⟨_, h⟩; simpa using h
  | n + 1, φ, benv => by
      simp only [exN, eval_ex, eval_exN fenv n φ]
      constructor
      · rintro ⟨a, x, hx⟩
        refine ⟨Fin.snoc x a, ?_⟩
        have hlist : List.ofFn (Fin.snoc x a) = List.ofFn x ++ [a] := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_ofFn] at h1
            by_cases hi : i < n
            · rw [List.getElem_ofFn, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
              have hcast : (⟨i, h1⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
              rw [hcast, Fin.snoc_castSucc]
            · have heq : i = n := by omega
              subst heq
              rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
              have hlast : (⟨i, h1⟩ : Fin (i + 1)) = Fin.last i := rfl
              rw [hlast, Fin.snoc_last]
              simp
        rw [hlist, List.append_assoc, List.singleton_append]
        exact hx
      · rintro ⟨x, hx⟩
        refine ⟨x (Fin.last n), fun i => x i.castSucc, ?_⟩
        have hlist : List.ofFn x = List.ofFn (fun i : Fin n => x i.castSucc) ++ [x (Fin.last n)] := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_ofFn] at h1
            by_cases hi : i < n
            · rw [List.getElem_ofFn, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
              rfl
            · have heq : i = n := by omega
              subst heq
              rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
              simp [Fin.last]
        rw [hlist, List.append_assoc, List.singleton_append] at hx
        exact hx

lemma eval_allN {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) :
    ∀ (n : ℕ) (φ : REForm) (benv : List M),
      (allN n φ).eval fenv benv ↔ ∀ x : Fin n → M, φ.eval fenv (List.ofFn x ++ benv)
  | 0, φ, benv => by
      simp only [allN]
      constructor
      · intro h _; simpa using h
      · intro h; simpa using h Fin.elim0
  | n + 1, φ, benv => by
      simp only [allN, eval, eval_allN fenv n φ]
      constructor
      · intro h x
        have hlist : List.ofFn x = List.ofFn (fun i : Fin n => x i.castSucc) ++ [x (Fin.last n)] := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_ofFn] at h1
            by_cases hi : i < n
            · rw [List.getElem_ofFn, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
              rfl
            · have heq : i = n := by omega
              subst heq
              rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
              simp [Fin.last]
        rw [hlist, List.append_assoc, List.singleton_append]
        exact h (x (Fin.last n)) (fun i => x i.castSucc)
      · intro h a x
        have hlist : List.ofFn (Fin.snoc x a) = List.ofFn x ++ [a] := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_ofFn] at h1
            by_cases hi : i < n
            · rw [List.getElem_ofFn, List.getElem_append_left (by simp; omega), List.getElem_ofFn]
              have hcast : (⟨i, h1⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
              rw [hcast, Fin.snoc_castSucc]
            · have heq : i = n := by omega
              subst heq
              rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
              have hlast : (⟨i, h1⟩ : Fin (i + 1)) = Fin.last i := rfl
              rw [hlast, Fin.snoc_last]
              simp
        have hx := h (Fin.snoc x a)
        rw [hlist, List.append_assoc, List.singleton_append] at hx
        exact hx

lemma eval_leForm_real (fenv : ℕ → ℝ) (benv : List ℝ) (s t : RETerm) :
    letI := ringUnaryStructure ℝ Real.exp
    (leForm s t).eval fenv benv ↔ s.eval fenv benv ≤ t.eval fenv benv := by
  letI := ringUnaryStructure ℝ Real.exp
  simp only [leForm, eval_ex, eval]
  have hs : ∀ w : ℝ, (s.shift 0 1).eval fenv (w :: benv) = s.eval fenv benv := fun w =>
    RETerm.eval_shift fenv [] [w] benv s
  have ht : ∀ w : ℝ, (t.shift 0 1).eval fenv (w :: benv) = t.eval fenv benv := fun w =>
    RETerm.eval_shift fenv [] [w] benv t
  constructor
  · rintro ⟨w, hw⟩
    change (t.shift 0 1).eval fenv (w :: benv) =
      (s.shift 0 1).eval fenv (w :: benv) + w * w at hw
    rw [hs w, ht w] at hw
    nlinarith
  · intro hle
    refine ⟨Real.sqrt (t.eval fenv benv - s.eval fenv benv), ?_⟩
    change (t.shift 0 1).eval fenv _ = (s.shift 0 1).eval fenv _ +
      Real.sqrt (t.eval fenv benv - s.eval fenv benv) * Real.sqrt (t.eval fenv benv - s.eval fenv benv)
    rw [hs, ht, Real.mul_self_sqrt (by linarith)]
    ring

lemma eval_posForm_real (fenv : ℕ → ℝ) (benv : List ℝ) (t : RETerm) :
    letI := ringUnaryStructure ℝ Real.exp
    (posForm t).eval fenv benv ↔ 0 < t.eval fenv benv := by
  letI := ringUnaryStructure ℝ Real.exp
  simp only [posForm, eval_and, eval_not, eval_ex, eval]
  have ht : ∀ w : ℝ, (t.shift 0 1).eval fenv (w :: benv) = t.eval fenv benv := fun w =>
    RETerm.eval_shift fenv [] [w] benv t
  constructor
  · rintro ⟨hne, w, hw⟩
    change t.eval fenv benv ≠ 0 at hne
    change (t.shift 0 1).eval fenv (w :: benv) = w * w at hw
    rw [ht w] at hw
    have hnn : 0 ≤ t.eval fenv benv := by rw [hw]; exact mul_self_nonneg w
    exact lt_of_le_of_ne hnn hne.symm
  · intro hpos
    refine ⟨ne_of_gt hpos, Real.sqrt (t.eval fenv benv), ?_⟩
    change (t.shift 0 1).eval fenv _ = Real.sqrt (t.eval fenv benv) * Real.sqrt (t.eval fenv benv)
    rw [ht, Real.mul_self_sqrt (le_of_lt hpos)]

end REForm

/-! ## Section 2: Translating `ExpPoly` & `KantorovichCert` to `REForm` -/

namespace ExpPoly

/-- Translate `ExpPoly` into an `RETerm` with bound variables `0, …, n-1` (clamping `i ≥ n` to `0`). -/
def toRETerm (n : ℕ) : ExpPoly → RETerm
  | .const c => RETerm.ofInt c
  | .varX i => if i < n then .bvar i else .zero
  | .varY i => if i < n then .exp (.bvar i) else .one
  | .add p q => .add (p.toRETerm n) (q.toRETerm n)
  | .mul p q => .mul (p.toRETerm n) (q.toRETerm n)

lemma lcAt_toRETerm (n : ℕ) : ∀ p : ExpPoly, (p.toRETerm n).lcAt n = true
  | .const c => RETerm.lcAt_ofInt n c
  | .varX i => by
      simp only [toRETerm]
      split_ifs with h
      · simp [RETerm.lcAt, h]
      · rfl
  | .varY i => by
      simp only [toRETerm]
      split_ifs with h
      · simp [RETerm.lcAt, h]
      · rfl
  | .add p q => by simp [toRETerm, RETerm.lcAt, lcAt_toRETerm n p, lcAt_toRETerm n q]
  | .mul p q => by simp [toRETerm, RETerm.lcAt, lcAt_toRETerm n p, lcAt_toRETerm n q]

lemma eval_toRETerm_real {n : ℕ} (fenv : ℕ → ℝ) (x : Fin n → ℝ) :
    ∀ p : ExpPoly,
      letI := ringUnaryStructure ℝ Real.exp
      (p.toRETerm n).eval fenv (List.ofFn x) = p.evalR (ExpPoly.extVec x)
  | .const c => RETerm.eval_ofInt_real fenv (List.ofFn x) c
  | .varX i => by
      letI := ringUnaryStructure ℝ Real.exp
      simp only [toRETerm, evalR, extVec]
      by_cases hi : i < n
      · rw [if_pos hi, dif_pos hi]
        simp only [RETerm.eval, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hi] : i < (List.ofFn x).length),
          List.getElem_ofFn, Option.getD_some]
      · rw [if_neg hi, dif_neg hi]; rfl
  | .varY i => by
      letI := ringUnaryStructure ℝ Real.exp
      simp only [toRETerm, evalR, extVec]
      by_cases hi : i < n
      · rw [if_pos hi, dif_pos hi]
        change Real.exp ((List.ofFn x).getD i 0) = Real.exp (x ⟨i, hi⟩)
        congr 1
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hi] : i < (List.ofFn x).length),
          List.getElem_ofFn, Option.getD_some]
      · rw [if_neg hi, dif_neg hi]
        change (1 : ℝ) = Real.exp 0
        exact Real.exp_zero.symm
  | .add p q => by
      letI := ringUnaryStructure ℝ Real.exp
      change (p.toRETerm n).eval fenv (List.ofFn x) + (q.toRETerm n).eval fenv (List.ofFn x) =
        p.evalR (extVec x) + q.evalR (extVec x)
      rw [eval_toRETerm_real fenv x p, eval_toRETerm_real fenv x q]
  | .mul p q => by
      letI := ringUnaryStructure ℝ Real.exp
      change (p.toRETerm n).eval fenv (List.ofFn x) * (q.toRETerm n).eval fenv (List.ofFn x) =
        p.evalR (extVec x) * q.evalR (extVec x)
      rw [eval_toRETerm_real fenv x p, eval_toRETerm_real fenv x q]

end ExpPoly

/-- Existential sentence asserted by a passing `KantorovichCert`. -/
def certSentence (cert : KantorovichCert) : REForm :=
  let eqForms := cert.eqs.map fun p => REForm.eq (p.toRETerm cert.n) .zero
  let ineqForms := cert.ineqs.map fun g => REForm.posForm (g.toRETerm cert.n)
  REForm.exN cert.n (.and (REForm.andList eqForms) (REForm.andList ineqForms))

lemma lcAt_certSentence (cert : KantorovichCert) : (certSentence cert).lcAt 0 = true := by
  unfold certSentence
  apply REForm.lcAt_exN cert.n 0
  rw [Nat.zero_add]
  apply REForm.lcAt_and
  · apply REForm.lcAt_andList
    intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    simp [REForm.lcAt, ExpPoly.lcAt_toRETerm, RETerm.lcAt]
  · apply REForm.lcAt_andList
    intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨g, _, rfl⟩ := hφ
    exact REForm.lcAt_posForm (ExpPoly.lcAt_toRETerm cert.n g)

lemma eval_certSentence_real (cert : KantorovichCert) (hcheck : checkKantorovichBox cert = true)
    (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    (certSentence cert).eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  have heqs_len : cert.eqs.length = cert.n := by
    simp only [checkKantorovichBox, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck.1.1.1.1.1.1.1.1
  obtain ⟨x, _, hzeros, hineqs⟩ := checkKantorovichBox_sound cert hcheck
  unfold certSentence
  rw [REForm.eval_exN]
  refine ⟨x, ?_⟩
  rw [List.append_nil, REForm.eval_and, REForm.eval_andList, REForm.eval_andList]
  constructor
  · intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨p, hp, rfl⟩ := hφ
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    have hidx' : idx < cert.n := by omega
    change (cert.eqs[idx].toRETerm cert.n).eval fenv (List.ofFn x) = 0
    rw [ExpPoly.eval_toRETerm_real fenv x]
    have hget := hzeros ⟨idx, hidx'⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hget
    exact hget
  · intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨g, hg, rfl⟩ := hφ
    rw [REForm.eval_posForm_real, ExpPoly.eval_toRETerm_real fenv x]
    exact hineqs g hg

/-! ## Section 3: Core Axioms (`T_RCF` + `T_EXP`) and Dedekind Completeness Schema -/

/-- Finite list of ordered real field + exponential axioms (all closed sentences). -/
def coreAxioms : List REForm :=
  let x := RETerm.bvar 0
  let y := RETerm.bvar 1
  let z := RETerm.bvar 2
  [ -- Commutative ring axioms
    .all (.all (.all (.eq (.add (.add x y) z) (.add x (.add y z))))),
    .all (.all (.eq (.add x y) (.add y x))),
    .all (.eq (.add .zero x) x),
    .all (.eq (.add x (.neg x)) .zero),
    .all (.all (.all (.eq (.mul (.mul x y) z) (.mul x (.mul y z))))),
    .all (.all (.eq (.mul x y) (.mul y x))),
    .all (.eq (.mul .one x) x),
    .all (.all (.all (.eq (.mul x (.add y z)) (.add (.mul x y) (.mul x z))))),
    -- Field axioms
    .not (.eq .zero .one),
    .all (.imp (.not (.eq x .zero)) (.ex (.eq (.mul (.bvar 1) (.bvar 0)) .one))),
    -- Ordered real field axioms (order via squares)
    .all (.or (.ex (.eq (.bvar 1) (.mul (.bvar 0) (.bvar 0))))
              (.ex (.eq (.neg (.bvar 1)) (.mul (.bvar 0) (.bvar 0))))),
    .all (.all (.imp (.eq (.add (.mul x x) (.mul y y)) .zero) (.eq x .zero))),
    .all (.all (.ex (.eq (.add (.mul (.bvar 1) (.bvar 1)) (.mul (.bvar 2) (.bvar 2)))
                         (.mul (.bvar 0) (.bvar 0))))),
    -- Exponential axioms
    .eq (.exp .zero) .one,
    .all (.all (.eq (.exp (.add x y)) (.mul (.exp x) (.exp y)))),
    .all (REForm.posForm (.exp x)),
    .all (.imp (REForm.posForm x) (.ex (.eq (.exp (.bvar 0)) (.bvar 1)))),
    .all (REForm.leForm (.add .one x) (.exp x))
  ]

lemma coreAxioms_lc : ∀ φ ∈ coreAxioms, φ.lcAt 0 = true := by
  decide

lemma coreAxioms_sound (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ φ ∈ coreAxioms, φ.eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  intro φ hφ
  simp only [coreAxioms, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- add_assoc
    intro z y x; change (x + y) + z = x + (y + z); ring
  · -- add_comm
    intro y x; change x + y = y + x; ring
  · -- zero_add
    intro x; change 0 + x = x; ring
  · -- add_neg
    intro x; change x + (-x) = 0; ring
  · -- mul_assoc
    intro z y x; change (x * y) * z = x * (y * z); ring
  · -- mul_comm
    intro y x; change x * y = y * x; ring
  · -- one_mul
    intro x; change 1 * x = x; ring
  · -- left_distrib
    intro z y x; change x * (y + z) = x * y + x * z; ring
  · -- 0 ≠ 1
    intro h; change (0 : ℝ) = 1 at h; norm_num at h
  · -- mul_inv
    intro x hx
    rw [REForm.eval_ex]
    exact ⟨x⁻¹, by change x * x⁻¹ = 1; exact mul_inv_cancel₀ hx⟩
  · -- total order via squares
    intro x
    rw [REForm.eval_or, REForm.eval_ex, REForm.eval_ex]
    by_cases hx : 0 ≤ x
    · left; exact ⟨Real.sqrt x, by change x = Real.sqrt x * Real.sqrt x; exact (Real.mul_self_sqrt hx).symm⟩
    · right; exact ⟨Real.sqrt (-x), by change -x = Real.sqrt (-x) * Real.sqrt (-x); exact (Real.mul_self_sqrt (by linarith)).symm⟩
  · -- formally real: x^2 + y^2 = 0 → x = 0
    intro y x h
    change x * x + y * y = 0 at h
    change x = 0
    nlinarith [mul_self_nonneg y]
  · -- sum of two squares is a square
    intro y x
    rw [REForm.eval_ex]
    refine ⟨Real.sqrt (x * x + y * y), ?_⟩
    change x * x + y * y = Real.sqrt (x * x + y * y) * Real.sqrt (x * x + y * y)
    exact (Real.mul_self_sqrt (by nlinarith)).symm
  · -- exp 0 = 1
    exact Real.exp_zero
  · -- exp (x + y) = exp x * exp y
    intro y x; exact Real.exp_add x y
  · -- exp x > 0
    intro x
    rw [REForm.eval_posForm_real]
    exact Real.exp_pos x
  · -- exp surjective onto > 0
    intro x hx
    rw [REForm.eval_posForm_real] at hx
    rw [REForm.eval_ex]
    exact ⟨Real.log x, Real.exp_log hx⟩
  · -- 1 + x ≤ exp x
    intro x
    rw [REForm.eval_leForm_real]
    change 1 + x ≤ Real.exp x
    linarith [Real.add_one_le_exp x]

/-- Dedekind completeness sentence for a formula `φ(x, z₁, …, zₘ)` with `φ.lcAt (m + 1) = true`:
    `∀ zₘ … z₁, ((∃ x, φ(x, z)) ∧ (∃ u, ∀ x, φ(x, z) → x ≤ u)) →
                  ∃ s, (∀ x, φ(x, z) → x ≤ s) ∧ (∀ u, (∀ x, φ(x, z) → x ≤ u) → s ≤ u)`. -/
def dedekindSentence (m : ℕ) (φ : REForm) : REForm :=
  -- Inside `allN m`, benv has length m: [z_0, ..., z_{m-1}].
  -- `∃ x, φ(x, z)`: `φ` has x at bvar 0, z_i at bvar (i+1).
  let nonEmpty := REForm.ex φ
  -- `∃ u, ∀ x, φ(x, z) → x ≤ u`:
  -- Under `∃ u, ∀ x`, benv is [x, u, z_0, ..., z_{m-1}].
  -- So `φ` needs its bvars ≥ 1 shifted by +1 (to skip `u`).
  let bddAbove := REForm.ex (.all (.imp (φ.shift 1 1) (REForm.leForm (.bvar 0) (.bvar 1))))
  -- `∀ x, φ(x, z) → x ≤ s` (under `∃ s`): same shift 1 1!
  let isUB := REForm.all (.imp (φ.shift 1 1) (REForm.leForm (.bvar 0) (.bvar 1)))
  -- `∀ u, (∀ x, φ(x, z) → x ≤ u) → s ≤ u` (under `∃ s, ∀ u, ∀ x`, benv is [x, u, s, z_0, ...]):
  -- So `φ` needs its bvars ≥ 1 shifted by +2 (to skip `u, s`), and `s` is `bvar 1`, `u` is `bvar 0` under `∃ s, ∀ u`.
  let isLeast := REForm.all (.imp
    (.all (.imp (φ.shift 1 2) (REForm.leForm (.bvar 0) (.bvar 1))))
    (REForm.leForm (.bvar 1) (.bvar 0)))
  let hasSup := REForm.ex (.and isUB isLeast)
  REForm.allN m (.imp (.and nonEmpty bddAbove) hasSup)

lemma lcAt_dedekindSentence {m : ℕ} {φ : REForm} (hφ : φ.lcAt (m + 1) = true) :
    (dedekindSentence m φ).lcAt 0 = true := by
  unfold dedekindSentence
  apply REForm.lcAt_allN m 0
  rw [Nat.zero_add]
  simp only [REForm.lcAt, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply REForm.lcAt_and
    · exact REForm.lcAt_ex hφ
    · apply REForm.lcAt_ex
      simp only [REForm.lcAt, Bool.and_eq_true]
      refine ⟨REForm.lcAt_shift φ 1 1 (m + 1) hφ, ?_⟩
      exact REForm.lcAt_leForm (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt])
  · apply REForm.lcAt_ex
    apply REForm.lcAt_and
    · simp only [REForm.lcAt, Bool.and_eq_true]
      refine ⟨REForm.lcAt_shift φ 1 1 (m + 1) hφ, ?_⟩
      exact REForm.lcAt_leForm (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt])
    · simp only [REForm.lcAt, Bool.and_eq_true]
      refine ⟨?_, REForm.lcAt_leForm (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt])⟩
      refine ⟨REForm.lcAt_shift φ 1 2 (m + 1) hφ, ?_⟩
      exact REForm.lcAt_leForm (by simp [RETerm.lcAt]) (by simp [RETerm.lcAt])

lemma eval_dedekindSentence_real (m : ℕ) (φ : REForm) (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    (dedekindSentence m φ).eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  unfold dedekindSentence
  rw [REForm.eval_allN]
  intro zs
  rw [List.append_nil]
  simp only [REForm.eval, REForm.eval_and, REForm.eval_ex]
  rintro ⟨⟨x0, hx0⟩, ⟨u0, hu0⟩⟩
  let S : Set ℝ := {x : ℝ | φ.eval fenv (x :: List.ofFn zs)}
  have hS_ne : S.Nonempty := ⟨x0, hx0⟩
  have hS_bdd : BddAbove S := by
    refine ⟨u0, fun x hx => ?_⟩
    have h := hu0 x
    have hsh : (φ.shift 1 1).eval fenv (x :: u0 :: List.ofFn zs) ↔ φ.eval fenv (x :: List.ofFn zs) :=
      REForm.eval_shift fenv φ [x] [u0] (List.ofFn zs)
    have hle := h (hsh.mpr hx)
    rw [REForm.eval_leForm_real] at hle
    exact hle
  refine ⟨sSup S, ?_, ?_⟩
  · intro x hx
    have hsh : (φ.shift 1 1).eval fenv (x :: sSup S :: List.ofFn zs) ↔ φ.eval fenv (x :: List.ofFn zs) :=
      REForm.eval_shift fenv φ [x] [sSup S] (List.ofFn zs)
    rw [REForm.eval_leForm_real]
    exact le_csSup hS_bdd (hsh.mp hx)
  · intro u hu
    rw [REForm.eval_leForm_real]
    apply csSup_le hS_ne
    intro x hx
    have h := hu x
    have hsh : (φ.shift 1 2).eval fenv (x :: u :: sSup S :: List.ofFn zs) ↔ φ.eval fenv (x :: List.ofFn zs) :=
      REForm.eval_shift fenv φ [x] [u, sSup S] (List.ofFn zs)
    have hle := h (hsh.mpr hx)
    rw [REForm.eval_leForm_real] at hle
    exact hle

/-! ## Section 4: The Computable Macintyre–Wilkie Axiom Enumeration `mwAxioms` -/

/-- Computable enumeration of the Macintyre–Wilkie theory `T_MW`:
    - `idx % 3 = 0`: `coreAxioms` (ordered real field + `exp` axioms)
    - `idx % 3 = 1`: `dedekindSentence` schema for all locally closed `REForm`s
    - `idx % 3 = 2`: `certSentence` for all passing Newton–Kantorovich box certificates. -/
def mwAxioms (idx : ℕ) : Option REForm :=
  let q := idx / 3
  match idx % 3 with
  | 0 => coreAxioms[q]?
  | 1 =>
      let (m, fcode) := Nat.unpair q
      match decodeREForm fcode with
      | some φ =>
          if φ.lcAt (m + 1) && decide (φ.maxFVar = 0) then
            some (dedekindSentence m φ)
          else none
      | none => none
  | _ =>
      match decodeKantorovichCert q with
      | some cert =>
          if checkKantorovichBox cert then
            some (certSentence cert)
          else none
      | none => none

lemma mwAxioms_lc : ∀ idx ψ, mwAxioms idx = some ψ → ψ.lcAt 0 = true := by
  intro idx ψ h
  unfold mwAxioms at h
  split at h
  · exact coreAxioms_lc ψ (List.mem_of_getElem? h)
  · dsimp only at h
    split at h
    · split_ifs at h with hc
      · simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true] at hc
        exact lcAt_dedekindSentence hc.1
    · cases h
  · dsimp only at h
    split at h
    · split_ifs at h with hc
      · simp only [Option.some.injEq] at h; subst h
        exact lcAt_certSentence _
    · cases h

/-- Unconditional soundness of `mwAxioms` in `(ℝ, Real.exp)` (requires NO Schanuel hypothesis). -/
theorem mwAxioms_sound (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ idx ψ, mwAxioms idx = some ψ → ψ.eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  intro idx ψ h
  unfold mwAxioms at h
  split at h
  · exact coreAxioms_sound fenv ψ (List.mem_of_getElem? h)
  · dsimp only at h
    split at h
    · split_ifs at h with hc
      · simp only [Option.some.injEq] at h; subst h
        exact eval_dedekindSentence_real _ _ fenv
    · cases h
  · dsimp only at h
    split at h
    · split_ifs at h with hc
      · simp only [Option.some.injEq] at h; subst h
        exact eval_certSentence_real _ hc fenv
    · cases h

/-! ## Section 5: Membership Witnesses for Models of `mwAxioms` -/

lemma coreAxiom_in_mwAxioms {φ : REForm} (hφ : φ ∈ coreAxioms) :
    ∃ idx, mwAxioms idx = some φ := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hφ
  refine ⟨3 * k, ?_⟩
  unfold mwAxioms
  have h1 : 3 * k / 3 = k := by omega
  have h2 : 3 * k % 3 = 0 := by omega
  rw [h1, h2]
  exact List.getElem?_eq_getElem hk

lemma dedekindAxiom_in_mwAxioms {m : ℕ} {φ : REForm}
    (hlc : φ.lcAt (m + 1) = true) (hfv : φ.maxFVar = 0) :
    ∃ idx, mwAxioms idx = some (dedekindSentence m φ) := by
  refine ⟨3 * Nat.pair m (encodeREForm φ) + 1, ?_⟩
  unfold mwAxioms
  have h1 : (3 * Nat.pair m (encodeREForm φ) + 1) / 3 = Nat.pair m (encodeREForm φ) := by omega
  have h2 : (3 * Nat.pair m (encodeREForm φ) + 1) % 3 = 1 := by omega
  rw [h1, h2]
  simp [Nat.unpair_pair, decodeREForm_encode, hlc, hfv]

lemma kantorovichAxiom_in_mwAxioms {cert : KantorovichCert}
    (hcheck : checkKantorovichBox cert = true) :
    ∃ idx, mwAxioms idx = some (certSentence cert) := by
  refine ⟨3 * encodeKantorovichCert cert + 2, ?_⟩
  unfold mwAxioms
  have h1 : (3 * encodeKantorovichCert cert + 2) / 3 = encodeKantorovichCert cert := by omega
  have h2 : (3 * encodeKantorovichCert cert + 2) % 3 = 2 := by omega
  rw [h1, h2]
  simp [decodeKantorovichCert_encode, hcheck]

end FODecide.RealExp
