module

public import NotWrong.Tactics.Procedures.RealExpAxioms
public import NotWrong.Tactics.Procedures.RealExpKhovanskiiMain
public import NotWrong.Tactics.Procedures.RealExpSchanuel

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Computable First-Order Khovanskii Finiteness Axiom Schema

This module extends `mwAxioms` to `mwFullAxioms` by adding the computable first-order
Khovanskii finiteness axiom schema: for every `n, d : ℕ`, any `n × n` system of degree-`≤ d`
exponential polynomials in `(x_0, ..., x_{n-1}, exp(x_0), ..., exp(x_{n-1}))` has at most
`khovanskiiBound' n n d` non-degenerate zeros.

Soundness in `(ℝ, Real.exp)` follows unconditionally from `khovanskii_nondeg_zeros`
in `RealExpKhovanskiiMain.lean`.
-/

namespace FODecide.RealExp

open FirstOrder Language MvPolynomial Theories

/-! ## Section 1: Computable Monomial Enumeration & Term Builders -/

/-- All exponent lists of length `m` with sum `≤ d`. -/
def monomialsList : ℕ → ℕ → List (List ℕ)
  | 0, _ => [ [] ]
  | m + 1, d =>
      (List.range (d + 1)).flatMap fun k =>
        (monomialsList m (d - k)).map (k :: ·)

lemma length_mem_monomialsList : ∀ (m d : ℕ) {e : List ℕ}, e ∈ monomialsList m d → e.length = m
  | 0, _, _, he => by simp [monomialsList] at he; subst he; rfl
  | m + 1, d, e, he => by
      simp only [monomialsList, List.mem_flatMap, List.mem_map] at he
      obtain ⟨k, _, e', he', rfl⟩ := he
      simp [length_mem_monomialsList m (d - k) he']

lemma sum_mem_monomialsList : ∀ (m d : ℕ) {e : List ℕ}, e ∈ monomialsList m d → e.sum ≤ d
  | 0, _, _, he => by simp [monomialsList] at he; subst he; simp
  | m + 1, d, e, he => by
      simp only [monomialsList, List.mem_flatMap, List.mem_range, List.mem_map] at he
      obtain ⟨k, hk, e', he', rfl⟩ := he
      have hsub := sum_mem_monomialsList m (d - k) he'
      simp only [List.sum_cons]
      omega

lemma nodup_monomialsList : ∀ (m d : ℕ), (monomialsList m d).Nodup
  | 0, _ => by simp [monomialsList]
  | m + 1, d => by
      simp only [monomialsList]
      rw [List.nodup_flatMap]
      refine ⟨fun k _ => (nodup_monomialsList m (d - k)).map (List.cons_injective), ?_⟩
      refine List.nodup_range.imp_of_mem fun {a b} _ _ hab => ?_
      intro e ha hb
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, heq⟩ := hb
      exact hab (List.cons.inj heq).1.symm

lemma ofFn_mem_monomialsList :
    ∀ (m d : ℕ) (α : Fin m → ℕ), (∑ i : Fin m, α i) ≤ d → List.ofFn α ∈ monomialsList m d
  | 0, d, α, _ => by simp [monomialsList]
  | m + 1, d, α, hsum => by
      simp only [monomialsList, List.mem_flatMap, List.mem_range, List.mem_map]
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨α 0, by omega, List.ofFn (fun i : Fin m => α i.succ),
        ofFn_mem_monomialsList m (d - α 0) (fun i => α i.succ) (by omega), ?_⟩
      rw [List.ofFn_succ]

/-- Sum of a list of `RETerm`s. -/
def sumTerms : List RETerm → RETerm
  | [] => .zero
  | t :: ts => .add t (sumTerms ts)

/-- Product of a list of `RETerm`s. -/
def prodTerms : List RETerm → RETerm
  | [] => .one
  | t :: ts => .mul t (prodTerms ts)

/-- Power `t ^ k` as an `RETerm`. -/
def powTerm (t : RETerm) : ℕ → RETerm
  | 0 => .one
  | k + 1 => .mul t (powTerm t k)

/-- Natural number constant `k` as an `RETerm`. -/
def natTerm : ℕ → RETerm
  | 0 => .zero
  | k + 1 => .add (natTerm k) .one

/-- Disjunction of a list of `REForm`s. -/
def orList : List REForm → REForm
  | [] => .bot
  | φ :: φs => .or φ (orList φs)

lemma eval_sumTerms {M : Type*} [CommRing M] {f : M → M} (fenv : ℕ → M) (benv : List M) :
    ∀ ts : List RETerm,
      letI := ringUnaryStructure M f
      (sumTerms ts).eval fenv benv = (ts.map fun t => t.eval fenv benv).sum
  | [] => rfl
  | t :: ts => by
      letI := ringUnaryStructure M f
      change t.eval fenv benv + (sumTerms ts).eval fenv benv = _
      rw [eval_sumTerms fenv benv ts, List.map_cons, List.sum_cons]

lemma eval_prodTerms {M : Type*} [CommRing M] {f : M → M} (fenv : ℕ → M) (benv : List M) :
    ∀ ts : List RETerm,
      letI := ringUnaryStructure M f
      (prodTerms ts).eval fenv benv = (ts.map fun t => t.eval fenv benv).prod
  | [] => rfl
  | t :: ts => by
      letI := ringUnaryStructure M f
      change t.eval fenv benv * (prodTerms ts).eval fenv benv = _
      rw [eval_prodTerms fenv benv ts, List.map_cons, List.prod_cons]

lemma eval_powTerm {M : Type*} [CommRing M] {f : M → M} (fenv : ℕ → M) (benv : List M)
    (t : RETerm) :
    ∀ k : ℕ,
      letI := ringUnaryStructure M f
      (powTerm t k).eval fenv benv = (t.eval fenv benv) ^ k
  | 0 => by
      letI := ringUnaryStructure M f
      change (1 : M) = _ ^ 0; simp
  | k + 1 => by
      letI := ringUnaryStructure M f
      change t.eval fenv benv * (powTerm t k).eval fenv benv = _
      rw [eval_powTerm fenv benv t k, pow_succ']

lemma eval_natTerm {M : Type*} [CommRing M] {f : M → M} (fenv : ℕ → M) (benv : List M) :
    ∀ k : ℕ,
      letI := ringUnaryStructure M f
      (natTerm k).eval fenv benv = (k : M)
  | 0 => by
      letI := ringUnaryStructure M f
      change (0 : M) = ((0 : ℕ) : M); simp
  | k + 1 => by
      letI := ringUnaryStructure M f
      change (natTerm k).eval fenv benv + 1 = ((k + 1 : ℕ) : M)
      rw [eval_natTerm fenv benv k, Nat.cast_succ]

lemma eval_orList {M : Type*} [ringUnaryLang.Structure M] (fenv : ℕ → M) (benv : List M) :
    ∀ φs : List REForm, (orList φs).eval fenv benv ↔ ∃ φ ∈ φs, φ.eval fenv benv
  | [] => by simp [orList, REForm.eval]
  | φ :: φs => by
      simp only [orList, REForm.eval_or, eval_orList fenv benv φs, List.mem_cons, exists_eq_or_imp]

lemma lcAt_sumTerms {k : ℕ} :
    ∀ ts : List RETerm, (∀ t ∈ ts, t.lcAt k = true) → (sumTerms ts).lcAt k = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [sumTerms, RETerm.lcAt, Bool.and_eq_true]
      exact ⟨h t List.mem_cons_self, lcAt_sumTerms ts fun u hu => h u (List.mem_cons_of_mem t hu)⟩

lemma lcAt_prodTerms {k : ℕ} :
    ∀ ts : List RETerm, (∀ t ∈ ts, t.lcAt k = true) → (prodTerms ts).lcAt k = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [prodTerms, RETerm.lcAt, Bool.and_eq_true]
      exact ⟨h t List.mem_cons_self, lcAt_prodTerms ts fun u hu => h u (List.mem_cons_of_mem t hu)⟩

lemma lcAt_powTerm {k : ℕ} {t : RETerm} (ht : t.lcAt k = true) :
    ∀ m : ℕ, (powTerm t m).lcAt k = true
  | 0 => rfl
  | m + 1 => by simp [powTerm, RETerm.lcAt, ht, lcAt_powTerm ht m]

lemma lcAt_natTerm {k : ℕ} : ∀ m : ℕ, (natTerm m).lcAt k = true
  | 0 => rfl
  | m + 1 => by simp [natTerm, RETerm.lcAt, lcAt_natTerm m]

lemma lcAt_orList {k : ℕ} :
    ∀ φs : List REForm, (∀ φ ∈ φs, φ.lcAt k = true) → (orList φs).lcAt k = true
  | [], _ => rfl
  | φ :: φs, h =>
      REForm.lcAt_or (h φ List.mem_cons_self)
        (lcAt_orList φs fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

lemma maxFVar_sumTerms :
    ∀ ts : List RETerm, (∀ t ∈ ts, t.maxFVar = 0) → (sumTerms ts).maxFVar = 0
  | [], _ => rfl
  | t :: ts, h => by
      simp [sumTerms, RETerm.maxFVar, h t List.mem_cons_self,
        maxFVar_sumTerms ts fun u hu => h u (List.mem_cons_of_mem t hu)]

lemma maxFVar_prodTerms :
    ∀ ts : List RETerm, (∀ t ∈ ts, t.maxFVar = 0) → (prodTerms ts).maxFVar = 0
  | [], _ => rfl
  | t :: ts, h => by
      simp [prodTerms, RETerm.maxFVar, h t List.mem_cons_self,
        maxFVar_prodTerms ts fun u hu => h u (List.mem_cons_of_mem t hu)]

lemma maxFVar_powTerm {t : RETerm} (ht : t.maxFVar = 0) : ∀ m : ℕ, (powTerm t m).maxFVar = 0
  | 0 => rfl
  | m + 1 => by simp [powTerm, RETerm.maxFVar, ht, maxFVar_powTerm ht m]

lemma maxFVar_natTerm : ∀ m : ℕ, (natTerm m).maxFVar = 0
  | 0 => rfl
  | m + 1 => by simp [natTerm, RETerm.maxFVar, maxFVar_natTerm m]

lemma maxFVar_orList :
    ∀ φs : List REForm, (∀ φ ∈ φs, φ.maxFVar = 0) → (orList φs).maxFVar = 0
  | [], _ => rfl
  | φ :: φs, h => by
      simp [orList, REForm.or, REForm.not, REForm.maxFVar, h φ List.mem_cons_self,
        maxFVar_orList φs fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)]

lemma maxFVar_andList :
    ∀ φs : List REForm, (∀ φ ∈ φs, φ.maxFVar = 0) → (REForm.andList φs).maxFVar = 0
  | [], _ => rfl
  | φ :: φs, h => by
      simp [REForm.andList, REForm.and, REForm.not, REForm.maxFVar, h φ List.mem_cons_self,
        maxFVar_andList φs fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)]

lemma maxFVar_allN : ∀ (n : ℕ) (φ : REForm), φ.maxFVar = 0 → (REForm.allN n φ).maxFVar = 0
  | 0, _, h => h
  | n + 1, φ, h => maxFVar_allN n φ h

lemma maxFVar_exN : ∀ (n : ℕ) (φ : REForm), φ.maxFVar = 0 → (REForm.exN n φ).maxFVar = 0
  | 0, _, h => h
  | n + 1, φ, h => by
      simp only [REForm.exN, REForm.ex, REForm.not, REForm.maxFVar, Nat.max_zero]
      exact maxFVar_exN n φ h

/-! ## Section 2: Determinant Term & Generic Exponential Polynomial Terms -/

/-- Recursive cofactor expansion along row 0 for the determinant of an `m × m` matrix of `RETerm`s. -/
def detTerm : ∀ m : ℕ, (Fin m → Fin m → RETerm) → RETerm
  | 0, _ => .one
  | m + 1, A =>
      sumTerms (List.ofFn fun j : Fin (m + 1) =>
        let sub := detTerm m (fun i k => A i.succ (j.succAbove k))
        let prod := RETerm.mul (A 0 j) sub
        if j.1 % 2 = 0 then prod else .neg prod)

lemma eval_detTerm {M : Type*} [CommRing M] {f : M → M} (fenv : ℕ → M) (benv : List M) :
    ∀ (m : ℕ) (A : Fin m → Fin m → RETerm),
      letI := ringUnaryStructure M f
      (detTerm m A).eval fenv benv = (Matrix.of fun i j => (A i j).eval fenv benv).det
  | 0, A => by
      letI := ringUnaryStructure M f
      change (1 : M) = _; rw [Matrix.det_fin_zero]
  | m + 1, A => by
      letI := ringUnaryStructure M f
      rw [detTerm, eval_sumTerms, Matrix.det_succ_row_zero]
      rw [List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      have ih := eval_detTerm (f := f) fenv benv m (fun i k => A i.succ (j.succAbove k))
      have hsub : (Matrix.of fun i k => (A i.succ (j.succAbove k)).eval fenv benv) =
          (Matrix.of fun i j => (A i j).eval fenv benv).submatrix Fin.succ j.succAbove := rfl
      rw [hsub] at ih
      dsimp only [Function.comp_apply]
      by_cases heven : j.1 % 2 = 0
      · rw [if_pos heven]
        have hsign : ((-1 : M) ^ (j : ℕ)) = 1 := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero heven
          rw [hk, pow_mul, neg_one_sq, one_pow]
        change (A 0 j).eval fenv benv * (detTerm m _).eval fenv benv = _
        rw [ih, hsign, one_mul]; rfl
      · rw [if_neg heven]
        have hsign : ((-1 : M) ^ (j : ℕ)) = -1 := by
          have hk : j.1 = 2 * (j.1 / 2) + 1 := by omega
          rw [hk, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        change -((A 0 j).eval fenv benv * (detTerm m _).eval fenv benv) = _
        rw [ih, hsign, neg_one_mul]; change -(RETerm.eval fenv benv (A 0 j) * _) = -(RETerm.eval fenv benv (A 0 j)) * _; ring

lemma lcAt_detTerm {k : ℕ} :
    ∀ (m : ℕ) (A : Fin m → Fin m → RETerm),
      (∀ i j, (A i j).lcAt k = true) → (detTerm m A).lcAt k = true
  | 0, _, _ => rfl
  | m + 1, A, hA => by
      rw [detTerm]
      apply lcAt_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      have hsub := lcAt_detTerm m (fun i l => A i.succ (j.succAbove l)) fun i l => hA i.succ (j.succAbove l)
      split_ifs <;> simp [RETerm.lcAt, hA 0 j, hsub]

lemma maxFVar_detTerm :
    ∀ (m : ℕ) (A : Fin m → Fin m → RETerm),
      (∀ i j, (A i j).maxFVar = 0) → (detTerm m A).maxFVar = 0
  | 0, _, _ => rfl
  | m + 1, A, hA => by
      rw [detTerm]
      apply maxFVar_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      have hsub := maxFVar_detTerm m (fun i l => A i.succ (j.succAbove l)) fun i l => hA i.succ (j.succAbove l)
      split_ifs <;> simp [RETerm.maxFVar, hA 0 j, hsub]

/-- Evaluate an exponent list `e` of length `2 * n` at `x_0, ..., x_{n-1}, exp(x_0), ..., exp(x_{n-1})`
where `x_k` is `bvar (xOffset + k)`. -/
def monomialExpTerm (n xOffset : ℕ) (e : List ℕ) : RETerm :=
  prodTerms (List.ofFn fun k : Fin (n + n) =>
    let base : RETerm :=
      if k.1 < n then .bvar (xOffset + k.1)
      else .exp (.bvar (xOffset + (k.1 - n)))
    powTerm base (e.getD k.1 0))

/-- Formal `∂/∂x_col` of the monomial `e` (i.e. `∂/∂X_col + exp(x_col) * ∂/∂Y_col`). -/
def monomialExpDerivTerm (n xOffset col : ℕ) (e : List ℕ) : RETerm :=
  let ex := e.getD col 0
  let ey := e.getD (n + col) 0
  let termX : RETerm :=
    if ex = 0 then .zero
    else .mul (natTerm ex) (monomialExpTerm n xOffset (e.set col (ex - 1)))
  let termY : RETerm :=
    if ey = 0 then .zero
    else .mul (natTerm ey) (monomialExpTerm n xOffset e)
  .add termX termY

/-- Generic degree-`≤ d` exponential polynomial `P_i(c, x)` with coefficient offset `cOffset`
and point offset `xOffset`. -/
def genericExpPolyTerm (n d cOffset xOffset i : ℕ) : RETerm :=
  let mons := monomialsList (n + n) d
  let M := mons.length
  sumTerms (List.ofFn fun j : Fin M =>
    .mul (.bvar (cOffset + i * M + j.1)) (monomialExpTerm n xOffset (mons.get j)))

/-- Formal `∂P_i / ∂x_col` of the generic degree-`≤ d` exponential polynomial. -/
def genericExpPolyDerivTerm (n d cOffset xOffset i col : ℕ) : RETerm :=
  let mons := monomialsList (n + n) d
  let M := mons.length
  sumTerms (List.ofFn fun j : Fin M =>
    .mul (.bvar (cOffset + i * M + j.1)) (monomialExpDerivTerm n xOffset col (mons.get j)))

/-- Jacobian determinant `det (∂P_i / ∂x_col)` of the generic `n × n` degree-`≤ d` system. -/
def genericJacDetTerm (n d cOffset xOffset : ℕ) : RETerm :=
  detTerm n fun i col => genericExpPolyDerivTerm n d cOffset xOffset i.1 col.1

/-! ## Section 3: The Computable Khovanskii Finiteness Sentence -/

/-- The computable closed first-order sentence asserting that any `n × n` degree-`≤ d`
exponential polynomial system has at most `khovanskiiBound' n n d` non-degenerate zeros. -/
def khovanskiiSentence (n d : ℕ) : REForm :=
  let M := (monomialsList (n + n) d).length
  let B := khovanskiiBound' n n d
  let cOffset := (B + 1) * n
  let pointConds : List REForm :=
    List.ofFn fun r : Fin (B + 1) =>
      let xOff := r.1 * n
      let zeroConds := List.ofFn fun i : Fin n =>
        REForm.eq (genericExpPolyTerm n d cOffset xOff i.1) .zero
      let jacCond := REForm.not (REForm.eq (genericJacDetTerm n d cOffset xOff) .zero)
      REForm.and (REForm.andList zeroConds) jacCond
  let distinctConds : List REForm :=
    (List.ofFn fun r : Fin (B + 1) =>
      List.ofFn fun s : Fin (B + 1) =>
        if r.1 < s.1 then
          orList (List.ofFn fun k : Fin n =>
            REForm.not (REForm.eq (.bvar (r.1 * n + k.1)) (.bvar (s.1 * n + k.1))))
        else .top).flatten
  let body := REForm.and (REForm.andList pointConds) (REForm.andList distinctConds)
  REForm.allN (n * M) (REForm.not (REForm.exN ((B + 1) * n) body))

/-! ## Section 4: Closedness & Evaluation Semantics -/

lemma lcAt_monomialExpTerm {k n xOffset : ℕ} (h : xOffset + n ≤ k) (e : List ℕ) :
    (monomialExpTerm n xOffset e).lcAt k = true := by
  rw [monomialExpTerm]
  apply lcAt_prodTerms
  intro t ht
  rw [List.mem_ofFn] at ht
  obtain ⟨j, rfl⟩ := ht
  apply lcAt_powTerm
  split_ifs with hj
  · simp [RETerm.lcAt]; omega
  · simp [RETerm.lcAt]; omega

lemma lcAt_monomialExpDerivTerm {k n xOffset col : ℕ} (h : xOffset + n ≤ k) (e : List ℕ) :
    (monomialExpDerivTerm n xOffset col e).lcAt k = true := by
  unfold monomialExpDerivTerm
  simp only [RETerm.lcAt, Bool.and_eq_true]
  constructor
  · split_ifs
    · rfl
    · simp [RETerm.lcAt, lcAt_natTerm, lcAt_monomialExpTerm h]
  · split_ifs
    · rfl
    · simp [RETerm.lcAt, lcAt_natTerm, lcAt_monomialExpTerm h]

lemma maxFVar_monomialExpTerm (n xOffset : ℕ) (e : List ℕ) :
    (monomialExpTerm n xOffset e).maxFVar = 0 := by
  rw [monomialExpTerm]
  apply maxFVar_prodTerms
  intro t ht
  rw [List.mem_ofFn] at ht
  obtain ⟨j, rfl⟩ := ht
  apply maxFVar_powTerm
  split_ifs <;> rfl

lemma maxFVar_monomialExpDerivTerm (n xOffset col : ℕ) (e : List ℕ) :
    (monomialExpDerivTerm n xOffset col e).maxFVar = 0 := by
  unfold monomialExpDerivTerm
  simp only [RETerm.maxFVar]
  have h1 : (if e.getD col 0 = 0 then RETerm.zero
      else RETerm.mul (natTerm (e.getD col 0))
        (monomialExpTerm n xOffset (e.set col (e.getD col 0 - 1)))).maxFVar = 0 := by
    split_ifs <;> simp [RETerm.maxFVar, maxFVar_natTerm, maxFVar_monomialExpTerm]
  have h2 : (if e.getD (n + col) 0 = 0 then RETerm.zero
      else RETerm.mul (natTerm (e.getD (n + col) 0))
        (monomialExpTerm n xOffset e)).maxFVar = 0 := by
    split_ifs <;> simp [RETerm.maxFVar, maxFVar_natTerm, maxFVar_monomialExpTerm]
  rw [h1, h2]; rfl

lemma khovanskiiSentence_lc (n d : ℕ) : (khovanskiiSentence n d).lcAt 0 = true := by
  unfold khovanskiiSentence
  dsimp only
  set M := (monomialsList (n + n) d).length
  set B := khovanskiiBound' n n d
  set K := n * M + (B + 1) * n
  apply REForm.lcAt_allN (n * M) 0
  apply REForm.lcAt_not
  apply REForm.lcAt_exN ((B + 1) * n) (0 + n * M)
  have hK : 0 + n * M + (B + 1) * n = K := by omega
  rw [hK]
  apply REForm.lcAt_and
  · apply REForm.lcAt_andList
    intro φ hφ
    rw [List.mem_ofFn] at hφ
    obtain ⟨r, rfl⟩ := hφ
    have hxn : r.1 * n + n ≤ K := by
      have hr : r.1 + 1 ≤ B + 1 := r.2
      have h1 : (r.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n hr
      rw [Nat.add_mul, one_mul] at h1
      omega
    apply REForm.lcAt_and
    · apply REForm.lcAt_andList
      intro ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨i, rfl⟩ := hψ
      simp only [REForm.lcAt, RETerm.lcAt, Bool.and_eq_true, and_true]
      unfold genericExpPolyTerm
      apply lcAt_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, lcAt_monomialExpTerm hxn _⟩
      have hi : i.1 * M + j.1 < n * M := by
        have h1 : i.1 * M + M ≤ n * M := by
          have := Nat.mul_le_mul_right M i.2
          linarith
        omega
      change (B + 1) * n + i.1 * M + j.1 < n * M + (B + 1) * n
      linarith
    · apply REForm.lcAt_not
      simp only [REForm.lcAt, RETerm.lcAt, Bool.and_eq_true, and_true]
      unfold genericJacDetTerm
      apply lcAt_detTerm
      intro i col
      unfold genericExpPolyDerivTerm
      apply lcAt_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      simp only [RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, lcAt_monomialExpDerivTerm hxn _⟩
      have hi : i.1 * M + j.1 < n * M := by
        have h1 : i.1 * M + M ≤ n * M := by
          have := Nat.mul_le_mul_right M i.2
          linarith
        omega
      change (B + 1) * n + i.1 * M + j.1 < n * M + (B + 1) * n
      linarith
  · apply REForm.lcAt_andList
    intro φ hφ
    rw [List.mem_flatten] at hφ
    obtain ⟨l, hl, hφl⟩ := hφ
    rw [List.mem_ofFn] at hl
    obtain ⟨r, rfl⟩ := hl
    rw [List.mem_ofFn] at hφl
    obtain ⟨s, rfl⟩ := hφl
    split_ifs with hrs
    · apply lcAt_orList
      intro ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨k, rfl⟩ := hψ
      apply REForm.lcAt_not
      simp only [REForm.lcAt, RETerm.lcAt, Bool.and_eq_true, decide_eq_true_eq]
      have hr : r.1 * n + k.1 < (B + 1) * n := by
        have h1 : (r.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n r.2
        have h2 : r.1 * n + k.1 < r.1 * n + n := by omega
        linarith
      have hs : s.1 * n + k.1 < (B + 1) * n := by
        have h1 : (s.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n s.2
        have h2 : s.1 * n + k.1 < s.1 * n + n := by omega
        linarith
      omega
    · rfl

lemma khovanskiiSentence_maxFVar (n d : ℕ) : (khovanskiiSentence n d).maxFVar = 0 := by
  unfold khovanskiiSentence
  dsimp only
  apply maxFVar_allN
  simp only [REForm.not, REForm.maxFVar, Nat.max_zero]
  apply maxFVar_exN
  simp only [REForm.and, REForm.not, REForm.maxFVar, Nat.max_zero, Nat.max_eq_zero_iff]
  constructor
  · apply maxFVar_andList
    intro φ hφ
    rw [List.mem_ofFn] at hφ
    obtain ⟨r, rfl⟩ := hφ
    simp only [REForm.and, REForm.not, REForm.maxFVar, Nat.max_zero, Nat.max_eq_zero_iff]
    constructor
    · apply maxFVar_andList
      intro ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨i, rfl⟩ := hψ
      simp only [REForm.maxFVar, RETerm.maxFVar, Nat.max_zero]
      unfold genericExpPolyTerm
      apply maxFVar_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      simp [RETerm.maxFVar, maxFVar_monomialExpTerm]
    · simp only [REForm.maxFVar, RETerm.maxFVar, Nat.max_zero]
      refine ⟨?_, trivial⟩
      unfold genericJacDetTerm
      apply maxFVar_detTerm
      intro i col
      unfold genericExpPolyDerivTerm
      apply maxFVar_sumTerms
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨j, rfl⟩ := ht
      simp [RETerm.maxFVar, maxFVar_monomialExpDerivTerm]
  · apply maxFVar_andList
    intro φ hφ
    rw [List.mem_flatten] at hφ
    obtain ⟨l, hl, hφl⟩ := hφ
    rw [List.mem_ofFn] at hl
    obtain ⟨r, rfl⟩ := hl
    rw [List.mem_ofFn] at hφl
    obtain ⟨s, rfl⟩ := hφl
    split_ifs
    · apply maxFVar_orList
      intro ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨k, rfl⟩ := hψ
      rfl
    · rfl

/-! ## Section 5: Evaluation Agreement with `MvPolynomial` and Soundness in `ℝ` -/

/-- Lift a point `x : Fin n → M` to `(x_0, ..., x_{n-1}, exp(x_0), ..., exp(x_{n-1}))` in any
commutative ring with an exponential function `f : M → M`. -/
def expLiftRing {M : Type*} (f : M → M) (n : ℕ) (x : Fin n → M) : Fin (n + n) → M :=
  fun k =>
    if h : k.1 < n then x ⟨k.1, h⟩
    else f (x ⟨k.1 - n, by omega⟩)

/-- Symbolic partial derivative `∂P/∂X_j + Y_j * ∂P/∂Y_j` over any commutative ring `M`. -/
noncomputable def expPDerivRing {M : Type*} [CommRing M] (n : ℕ) (j : Fin n)
    (P : MvPolynomial (Fin (n + n)) M) : MvPolynomial (Fin (n + n)) M :=
  pderiv (Fin.castAdd n j) P + X (Fin.natAdd n j) * pderiv (Fin.natAdd n j) P

/-- Jacobian matrix of `n` exponential polynomials over any commutative ring `M`. -/
noncomputable def expSysJacRing {M : Type*} [CommRing M] (f : M → M) (n : ℕ)
    (P : Fin n → MvPolynomial (Fin (n + n)) M) (x : Fin n → M) : Matrix (Fin n) (Fin n) M :=
  Matrix.of fun i j => aeval (expLiftRing f n x) (expPDerivRing n j (P i))

/-- Convert a list of exponents `e` of length `n + n` to a `Finsupp` `Fin (n + n) →₀ ℕ`. -/
noncomputable def listToMonomial (n : ℕ) (e : List ℕ) : Fin (n + n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => e.getD k.1 0

/-- Build the `MvPolynomial` corresponding to a coefficient vector `c : Fin M → M`
for the monomials `monomialsList (n + n) d`. -/
noncomputable def coeffsToMvPoly {M : Type*} [CommRing M] (n d : ℕ)
    (c : Fin (monomialsList (n + n) d).length → M) : MvPolynomial (Fin (n + n)) M :=
  ∑ j : Fin (monomialsList (n + n) d).length,
    monomial (listToMonomial n ((monomialsList (n + n) d).get j)) (c j)

lemma totalDegree_coeffsToMvPoly {M : Type*} [CommRing M] (n d : ℕ)
    (c : Fin (monomialsList (n + n) d).length → M) :
    (coeffsToMvPoly n d c).totalDegree ≤ d := by
  classical
  rw [coeffsToMvPoly]
  have hsum_deg : ∀ s : Finset (Fin (monomialsList (n + n) d).length),
      (∑ j ∈ s, monomial (listToMonomial n ((monomialsList (n + n) d).get j)) (c j)).totalDegree ≤ d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
        refine le_trans (MvPolynomial.totalDegree_monomial_le _ (c j)) ?_
        have hsum_e : ((monomialsList (n + n) d).get j).sum ≤ d :=
          sum_mem_monomialsList (n + n) d (List.get_mem _ j)
        have hlen_e : ((monomialsList (n + n) d).get j).length = n + n :=
          length_mem_monomialsList (n + n) d (List.get_mem _ j)
        have hdeg_eq : (listToMonomial n ((monomialsList (n + n) d).get j)).sum (fun _ => id) =
            ((monomialsList (n + n) d).get j).sum := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem
          · rw [List.length_ofFn, hlen_e]
          · intro k hk1 hk2
            rw [List.getElem_ofFn]
            change ((monomialsList (n + n) d).get j).getD k 0 = _
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
        rw [hdeg_eq]
        exact hsum_e
  exact hsum_deg Finset.univ

lemma eval_monomialExpTerm {M : Type*} [CommRing M] {f : M → M}
    (fenv : ℕ → M) (benv : List M) (n xOffset : ℕ) (x : Fin n → M)
    (hx : ∀ k : Fin n, benv.getD (xOffset + k.1) 0 = x k) (e : List ℕ) :
    letI := ringUnaryStructure M f
    (monomialExpTerm n xOffset e).eval fenv benv =
      aeval (expLiftRing f n x) (monomial (listToMonomial n e) (1 : M)) := by
  letI := ringUnaryStructure M f
  rw [monomialExpTerm, eval_prodTerms, List.map_ofFn, List.prod_ofFn]
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, eval_powTerm, expLiftRing]
  change _ ^ (e.getD k.1 0) = _ ^ (e.getD k.1 0)
  congr 1
  split_ifs with hk
  · change benv.getD (xOffset + k.1) 0 = x ⟨k.1, hk⟩
    exact hx ⟨k.1, hk⟩
  · change f (benv.getD (xOffset + (k.1 - n)) 0) = f (x ⟨k.1 - n, by omega⟩)
    rw [hx ⟨k.1 - n, by omega⟩]

lemma eval_monomialExpDerivTerm {M : Type*} [CommRing M] {f : M → M}
    (fenv : ℕ → M) (benv : List M) (n xOffset : ℕ) (col : Fin n) (x : Fin n → M)
    (hx : ∀ k : Fin n, benv.getD (xOffset + k.1) 0 = x k) (e : List ℕ) (hlen : e.length = n + n) :
    letI := ringUnaryStructure M f
    (monomialExpDerivTerm n xOffset col.1 e).eval fenv benv =
      aeval (expLiftRing f n x) (expPDerivRing n col (monomial (listToMonomial n e) (1 : M))) := by
  letI := ringUnaryStructure M f
  rw [expPDerivRing, map_add, map_mul, aeval_X]
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  change (if e.getD col.1 0 = 0 then RETerm.zero
      else RETerm.mul (natTerm (e.getD col.1 0))
        (monomialExpTerm n xOffset (e.set col.1 (e.getD col.1 0 - 1)))).eval fenv benv +
    (if e.getD (n + col.1) 0 = 0 then RETerm.zero
      else RETerm.mul (natTerm (e.getD (n + col.1) 0))
        (monomialExpTerm n xOffset e)).eval fenv benv = _
  congr 1
  · have hget : (listToMonomial n e) (Fin.castAdd n col) = e.getD col.1 0 := rfl
    rw [hget]
    by_cases h0 : e.getD col.1 0 = 0
    · rw [if_pos h0, h0]; change (0 : M) = _; simp
    · rw [if_neg h0]
      change (natTerm (e.getD col.1 0)).eval fenv benv *
        (monomialExpTerm n xOffset (e.set col.1 (e.getD col.1 0 - 1))).eval fenv benv = _
      rw [eval_natTerm, eval_monomialExpTerm fenv benv n xOffset x hx]
      have hmon : listToMonomial n (e.set col.1 (e.getD col.1 0 - 1)) =
          listToMonomial n e - Finsupp.single (Fin.castAdd n col) 1 := by
        ext k
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        change (e.set col.1 (e.getD col.1 0 - 1)).getD k.1 0 =
          e.getD k.1 0 - if Fin.castAdd n col = k then 1 else 0
        by_cases hk : k = Fin.castAdd n col
        · subst hk
          have hlt : col.1 < e.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]
        · have hkne : col.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
          rw [if_neg (Ne.symm hk), tsub_zero]
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hkne]
      rw [hmon, aeval_monomial, aeval_monomial]; simp
  · have hget : (listToMonomial n e) (Fin.natAdd n col) = e.getD (n + col.1) 0 := rfl
    rw [hget]
    by_cases h0 : e.getD (n + col.1) 0 = 0
    · rw [if_pos h0, h0]; change (0 : M) = _; simp
    · rw [if_neg h0]
      change (natTerm (e.getD (n + col.1) 0)).eval fenv benv *
        (monomialExpTerm n xOffset e).eval fenv benv = _
      rw [eval_natTerm, eval_monomialExpTerm fenv benv n xOffset x hx]
      rw [aeval_monomial, aeval_monomial]
      simp only [map_one, one_mul, mul_one, Algebra.algebraMap_self, RingHom.id_apply]
      have hprod : (listToMonomial n e).prod (fun i k => expLiftRing f n x i ^ k) =
          expLiftRing f n x (Fin.natAdd n col) *
            ((listToMonomial n e - Finsupp.single (Fin.natAdd n col) 1 : Fin (n + n) →₀ ℕ).prod
              (fun i k => expLiftRing f n x i ^ k)) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.natAdd n col)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.natAdd n col))]
        have hpos : 0 < (listToMonomial n e) (Fin.natAdd n col) := Nat.pos_of_ne_zero h0
        have hpow : expLiftRing f n x (Fin.natAdd n col) ^ (listToMonomial n e) (Fin.natAdd n col) =
            expLiftRing f n x (Fin.natAdd n col) *
              expLiftRing f n x (Fin.natAdd n col) ^
                ((listToMonomial n e - Finsupp.single (Fin.natAdd n col) 1 : Fin (n + n) →₀ ℕ)
                  (Fin.natAdd n col)) := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        rw [hpow, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne : Fin.natAdd n col ≠ k := (Finset.mem_erase.mp hk).1.symm
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, tsub_zero]
      rw [hprod]
      change ((e.getD (n + col.1) 0 : ℕ) : M) * _ = _
      ring

lemma eval_genericExpPolyTerm {M : Type*} [CommRing M] {f : M → M}
    (fenv : ℕ → M) (benv : List M) (n d cOffset xOffset : ℕ) (i : Fin n)
    (c : Fin n → Fin (monomialsList (n + n) d).length → M)
    (x : Fin n → M)
    (hc : ∀ j : Fin (monomialsList (n + n) d).length,
      benv.getD (cOffset + i.1 * (monomialsList (n + n) d).length + j.1) 0 = c i j)
    (hx : ∀ k : Fin n, benv.getD (xOffset + k.1) 0 = x k) :
    letI := ringUnaryStructure M f
    (genericExpPolyTerm n d cOffset xOffset i.1).eval fenv benv =
      aeval (expLiftRing f n x) (coeffsToMvPoly n d (c i)) := by
  letI := ringUnaryStructure M f
  rw [genericExpPolyTerm, eval_sumTerms, List.map_ofFn, List.sum_ofFn, coeffsToMvPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change benv.getD (cOffset + i.1 * (monomialsList (n + n) d).length + j.1) 0 *
    (monomialExpTerm n xOffset ((monomialsList (n + n) d).get j)).eval fenv benv = _
  rw [hc j, eval_monomialExpTerm fenv benv n xOffset x hx]
  rw [aeval_monomial, aeval_monomial, map_one, one_mul]; rfl

lemma eval_genericJacDetTerm {M : Type*} [CommRing M] {f : M → M}
    (fenv : ℕ → M) (benv : List M) (n d cOffset xOffset : ℕ)
    (c : Fin n → Fin (monomialsList (n + n) d).length → M)
    (x : Fin n → M)
    (hc : ∀ (i : Fin n) (j : Fin (monomialsList (n + n) d).length),
      benv.getD (cOffset + i.1 * (monomialsList (n + n) d).length + j.1) 0 = c i j)
    (hx : ∀ k : Fin n, benv.getD (xOffset + k.1) 0 = x k) :
    letI := ringUnaryStructure M f
    (genericJacDetTerm n d cOffset xOffset).eval fenv benv =
      (expSysJacRing f n (fun i => coeffsToMvPoly n d (c i)) x).det := by
  letI := ringUnaryStructure M f
  rw [genericJacDetTerm, eval_detTerm]
  congr 1
  ext i col
  simp only [Matrix.of_apply, expSysJacRing, genericExpPolyDerivTerm, eval_sumTerms,
    List.map_ofFn, List.sum_ofFn, coeffsToMvPoly, expPDerivRing, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change benv.getD (cOffset + i.1 * (monomialsList (n + n) d).length + j.1) 0 *
    (monomialExpDerivTerm n xOffset col.1 ((monomialsList (n + n) d).get j)).eval fenv benv = _
  rw [hc i j, eval_monomialExpDerivTerm fenv benv n xOffset col x hx _
    (length_mem_monomialsList (n + n) d (List.get_mem _ j))]
  rw [expPDerivRing, map_add, map_mul, aeval_X, map_add, map_mul, aeval_X]
  simp only [MvPolynomial.pderiv_monomial, aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply, map_one, one_mul, mul_one]
  ring

/-- Soundness of `khovanskiiSentence n d` in `(ℝ, Real.exp)`, proved unconditionally
from `khovanskii_nondeg_zeros`. -/
theorem eval_khovanskiiSentence_real (n d : ℕ) (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    (khovanskiiSentence n d).eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  unfold khovanskiiSentence
  dsimp only
  set M := (monomialsList (n + n) d).length
  set B := khovanskiiBound' n n d
  rw [REForm.eval_allN]
  intro cFlat
  rw [REForm.eval_not, REForm.eval_exN]
  rintro ⟨xFlat, hbody⟩
  rw [REForm.eval_and, REForm.eval_andList, REForm.eval_andList] at hbody
  obtain ⟨hpts, hdist⟩ := hbody
  let c : Fin n → Fin M → ℝ := fun i j =>
    cFlat ⟨i.1 * M + j.1, by
      have h1 : i.1 * M + M ≤ n * M := by
        have := Nat.mul_le_mul_right M i.2; linarith
      omega⟩
  let pts : Fin (B + 1) → Fin n → ℝ := fun r k =>
    xFlat ⟨r.1 * n + k.1, by
      have h1 : (r.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n r.2
      have h2 : r.1 * n + k.1 < r.1 * n + n := by omega
      linarith⟩
  let benv := List.ofFn xFlat ++ (List.ofFn cFlat ++ [])
  have hget_x : ∀ (r : Fin (B + 1)) (k : Fin n), benv.getD (r.1 * n + k.1) 0 = pts r k := by
    intro r k
    have hlt : r.1 * n + k.1 < (B + 1) * n := by
      have h1 : (r.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n r.2
      have h2 : r.1 * n + k.1 < r.1 * n + n := by omega
      linarith
    simp only [benv, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem?_ofFn,
      dif_pos hlt]
    rfl
  have hget_c : ∀ (i : Fin n) (j : Fin M),
      benv.getD ((B + 1) * n + i.1 * M + j.1) 0 = c i j := by
    intro i j
    have hlt : i.1 * M + j.1 < n * M := by
      have h1 : i.1 * M + M ≤ n * M := by
        have := Nat.mul_le_mul_right M i.2; linarith
      omega
    have hge : (List.ofFn xFlat).length ≤ (B + 1) * n + i.1 * M + j.1 := by
      rw [List.length_ofFn]; omega
    have hsub : (B + 1) * n + i.1 * M + j.1 - (B + 1) * n = i.1 * M + j.1 := by omega
    simp only [benv, List.append_nil, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hge, List.length_ofFn, hsub, List.getElem?_ofFn, dif_pos hlt]
    rfl
  let P : Fin n → MvPolynomial (Fin (n + n)) ℝ := fun i => coeffsToMvPoly n d (c i)
  have hdeg : ∀ i, (P i).totalDegree ≤ d := fun i => totalDegree_coeffsToMvPoly n d (c i)
  have hzeros : ∀ r : Fin (B + 1), ∀ i : Fin n, evalExpPoly n n (le_refl n) (P i) (pts r) = 0 := by
    intro r i
    have hr := hpts _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
    rw [REForm.eval_and, REForm.eval_andList] at hr
    have hi := hr.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change (genericExpPolyTerm n d ((B + 1) * n) (r.1 * n) i.1).eval fenv benv = 0 at hi
    rw [eval_genericExpPolyTerm fenv benv n d ((B + 1) * n) (r.1 * n) i c (pts r) (hget_c i)
      (hget_x r)] at hi
    have hlift : expLift n n (le_refl n) (pts r) = expLiftRing Real.exp n (pts r) := by
      ext k
      cases k using Fin.addCases with
      | left j => simp [expLift, expLiftRing, Fin.append_left]
      | right j =>
          have hnot : ¬ (n + j.1 < n) := by omega
          simp only [expLift, expLiftRing, Fin.append_right, Fin.val_natAdd, dif_neg hnot]
          congr 2; ext; simp
    rw [evalExpPoly, hlift]
    exact hi
  have hnondeg : ∀ r : Fin (B + 1), (expSysJac n n n (le_refl n) P (pts r)).det ≠ 0 := by
    intro r
    have hr := hpts _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
    rw [REForm.eval_and, REForm.eval_not] at hr
    have hjac : (genericJacDetTerm n d ((B + 1) * n) (r.1 * n)).eval fenv benv ≠ 0 := hr.2
    rw [eval_genericJacDetTerm fenv benv n d ((B + 1) * n) (r.1 * n) c (pts r) hget_c
      (hget_x r)] at hjac
    have hmat : expSysJac n n n (le_refl n) P (pts r) = expSysJacRing Real.exp n P (pts r) := by
      ext i j
      simp only [expSysJac, expSysJacRing, Matrix.of_apply, evalExpPoly, expPDeriv, expPDerivRing,
        dif_pos j.2]
      have hlift : expLift n n (le_refl n) (pts r) = expLiftRing Real.exp n (pts r) := by
        ext k
        cases k using Fin.addCases with
        | left l => simp [expLift, expLiftRing, Fin.append_left]
        | right l =>
            have hnot : ¬ (n + l.1 < n) := by omega
            simp only [expLift, expLiftRing, Fin.append_right, Fin.val_natAdd, dif_neg hnot]
            congr 2; ext; simp
      rw [hlift]
    rw [hmat]
    exact hjac
  have hinj : Function.Injective pts := by
    intro r s hrs
    by_contra hne
    have hlt_or : r.1 < s.1 ∨ s.1 < r.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hpair : ∀ (a b : Fin (B + 1)), a.1 < b.1 → pts a ≠ pts b := by
      intro a b hab heq
      have hmem : (if a.1 < b.1 then
            orList (List.ofFn fun k : Fin n =>
              REForm.not (REForm.eq (.bvar (a.1 * n + k.1)) (.bvar (b.1 * n + k.1))))
          else .top) ∈
          (List.ofFn fun r : Fin (B + 1) =>
            List.ofFn fun s : Fin (B + 1) =>
              if r.1 < s.1 then
                orList (List.ofFn fun k : Fin n =>
                  REForm.not (REForm.eq (.bvar (r.1 * n + k.1)) (.bvar (s.1 * n + k.1))))
              else .top).flatten := by
        rw [List.mem_flatten]
        exact ⟨_, List.mem_ofFn.mpr ⟨a, rfl⟩, List.mem_ofFn.mpr ⟨b, rfl⟩⟩
      have hcond := hdist _ hmem
      rw [if_pos hab, eval_orList] at hcond
      obtain ⟨ψ, hψ, hψ_ev⟩ := hcond
      rw [List.mem_ofFn] at hψ
      obtain ⟨k, rfl⟩ := hψ
      rw [REForm.eval_not] at hψ_ev
      apply hψ_ev
      change benv.getD (a.1 * n + k.1) 0 = benv.getD (b.1 * n + k.1) 0
      rw [hget_x a k, hget_x b k, heq]
    rcases hlt_or with h1 | h2
    · exact hpair r s h1 hrs
    · exact hpair s r h2 hrs.symm
  let S : Finset (Fin n → ℝ) := Finset.univ.image pts
  have hcard : S.card = B + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hbound : S.card ≤ B :=
    khovanskii_nondeg_zeros n (le_refl n) P hdeg S
      (fun a ha i => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha; exact hzeros r i)
      (fun a ha => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha; exact hnondeg r)
  omega

/-! ## Section 6: `mwFullAxioms` and Its Model-Theoretic Consequence -/

/-- The computable axiom enumeration extending `mwAxioms` with `khovanskiiSentence n d`. -/
def mwFullAxioms (idx : ℕ) : Option REForm :=
  if idx % 2 = 0 then
    mwAxioms (idx / 2)
  else
    let (n, d) := Nat.unpair (idx / 2)
    some (khovanskiiSentence n d)

lemma mwFullAxioms_lc (idx : ℕ) (φ : REForm) (h : mwFullAxioms idx = some φ) :
    φ.lcAt 0 = true := by
  unfold mwFullAxioms at h
  split_ifs at h with heven
  · exact mwAxioms_lc (idx / 2) φ h
  · dsimp only at h
    injection h with hφ
    subst hφ
    exact khovanskiiSentence_lc _ _

/-- Every axiom of `mwAxioms` is also in `mwFullAxioms`. -/
lemma mwAxioms_subset_mwFullAxioms (idx : ℕ) (φ : REForm) (h : mwAxioms idx = some φ) :
    mwFullAxioms (2 * idx) = some φ := by
  unfold mwFullAxioms
  have hev : (2 * idx) % 2 = 0 := by omega
  have hdiv : (2 * idx) / 2 = idx := by omega
  rw [if_pos hev, hdiv]
  exact h

/-- `khovanskiiSentence n d` is in `mwFullAxioms`. -/
lemma khovanskiiSentence_mem_mwFullAxioms (n d : ℕ) :
    mwFullAxioms (2 * Nat.pair n d + 1) = some (khovanskiiSentence n d) := by
  unfold mwFullAxioms
  have hodd : (2 * Nat.pair n d + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * Nat.pair n d + 1) / 2 = Nat.pair n d := by omega
  rw [if_neg hodd, hdiv, Nat.unpair_pair]

/-- Unconditional soundness of `mwFullAxioms` in `(ℝ, Real.exp)`. -/
theorem mwFullAxioms_sound (fenv : ℕ → ℝ) :
    letI := ringUnaryStructure ℝ Real.exp
    ∀ idx ψ, mwFullAxioms idx = some ψ → ψ.eval fenv [] := by
  letI := ringUnaryStructure ℝ Real.exp
  intro idx ψ h
  unfold mwFullAxioms at h
  split_ifs at h with heven
  · exact mwAxioms_sound fenv (idx / 2) ψ h
  · dsimp only at h
    injection h with hψ
    subst hψ
    exact eval_khovanskiiSentence_real _ _ fenv

/-- In any model `M ⊨ mwFullAxioms`, any `n × n` degree-`≤ d` exponential polynomial system
with coefficients in `M` has at most `khovanskiiBound' n n d` non-degenerate zeros. -/
theorem mwFull_khovanskii_nondeg_zeros {M : Type*} [ringUnaryLang.Structure M]
    (hM : ∀ idx φ, mwFullAxioms idx = some φ → ∀ fenv : ℕ → M, φ.eval fenv []) :
    letI : CommRing M := mwCommRing (fun idx φ h => hM (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h))
    ∀ {n d : ℕ}
      (P : Fin n → MvPolynomial (Fin (n + n)) M)
      (_hdeg : ∀ i, (P i).totalDegree ≤ d)
      (S : Finset (Fin n → M))
      (_hzeros : ∀ a ∈ S, ∀ i, aeval (expLiftRing (mExp (M := M)) n a) (P i) = 0)
      (_hnondeg : ∀ a ∈ S, (expSysJacRing (mExp (M := M)) n P a).det ≠ 0),
      S.card ≤ khovanskiiBound' n n d := by
  classical
  have hM_mw : ModelsMW M :=
    fun idx φ h => hM (2 * idx) φ (mwAxioms_subset_mwFullAxioms idx φ h)
  letI : CommRing M := mwCommRing hM_mw
  intro n d P hdeg S hzeros hnondeg
  have hstruct : (inferInstance : ringUnaryLang.Structure M) =
      ringUnaryStructure M (mExp (M := M)) := by
    ext n f v
    · cases f with
      | zero =>
          have hv : v = ![] := Subsingleton.elim _ _; subst hv; rfl
      | one =>
          have hv : v = ![] := Subsingleton.elim _ _; subst hv; rfl
      | neg =>
          have hv : v = ![v 0] := by ext i; fin_cases i; rfl
          rw [hv]; rfl
      | add =>
          have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
          rw [hv]; rfl
      | mul =>
          have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
          rw [hv]; rfl
      | f =>
          have hv : v = ![v 0] := by ext i; fin_cases i; rfl
          rw [hv]; rfl
    · cases f
  by_contra hgt
  push_neg at hgt
  set B := khovanskiiBound' n n d
  set Mon := (monomialsList (n + n) d).length
  have hge : B + 1 ≤ S.card := hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  let eT : Fin (B + 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let pts : Fin (B + 1) → Fin n → M := fun r => (eT r).1
  have hpts_inj : Function.Injective pts := fun r s h => eT.injective (Subtype.ext h)
  have hpts_mem : ∀ r, pts r ∈ S := fun r => hTS (eT r).2
  let c : Fin n → Fin Mon → M := fun i j =>
    (P i).coeff (listToMonomial n ((monomialsList (n + n) d).get j))
  have hP_eq : ∀ i : Fin n, coeffsToMvPoly n d (c i) = P i := by
    intro i
    ext m
    rw [coeffsToMvPoly, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ (P i).support
    · have hmsum : (∑ k : Fin (n + n), m k) ≤ d := by
        have hle : m.sum (fun _ e => e) ≤ (P i).totalDegree := MvPolynomial.le_totalDegree hm
        have hd : (P i).totalDegree ≤ d := hdeg i
        have heq : m.sum (fun _ e => e) = ∑ k : Fin (n + n), m k :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        omega
      have hmem : List.ofFn (fun k : Fin (n + n) => m k) ∈ monomialsList (n + n) d :=
        ofFn_mem_monomialsList (n + n) d (fun k => m k) hmsum
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      have hmj : listToMonomial n ((monomialsList (n + n) d).get j) = m := by
        ext k
        change ((monomialsList (n + n) d).get j).getD k.1 0 = m k
        rw [hj, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos k.2, Option.getD_some]
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_monomial, if_pos hmj]; simp only [c, hmj]
      · intro j' _ hjne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hjne
        have he_eq : (monomialsList (n + n) d).get j' = (monomialsList (n + n) d).get j := by
          apply List.ext_getElem
          · rw [length_mem_monomialsList (n + n) d (List.get_mem _ j'),
                length_mem_monomialsList (n + n) d (List.get_mem _ j)]
          · intro k hk1 hk2
            have hk_lt : k < n + n := by
              rw [length_mem_monomialsList (n + n) d (List.get_mem _ j')] at hk1; exact hk1
            have hfk := congr_arg (fun f : Fin (n + n) →₀ ℕ => f ⟨k, hk_lt⟩) (heq.trans hmj.symm)
            change ((monomialsList (n + n) d).get j').getD k 0 =
              ((monomialsList (n + n) d).get j).getD k 0 at hfk
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hfk
            exact hfk
        exact (List.nodup_iff_injective_get.mp (nodup_monomialsList (n + n) d)) he_eq
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hc0 : (P i).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [hc0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; exact hc0
      · rfl
  have hax_raw := hM (2 * Nat.pair n d + 1) (khovanskiiSentence n d)
    (khovanskiiSentence_mem_mwFullAxioms n d) (fun _ => 0)
  have hax : @REForm.eval M (ringUnaryStructure M (mExp (M := M)))
      (fun _ => 0) [] (khovanskiiSentence n d) := by
    rwa [← hstruct]
  letI := ringUnaryStructure M (mExp (M := M))
  unfold khovanskiiSentence at hax
  dsimp only at hax
  rw [REForm.eval_allN] at hax
  let cFlat : Fin (n * Mon) → M := fun idx =>
    if hM0 : Mon = 0 then 0
    else c ⟨idx.1 / Mon, Nat.div_lt_of_lt_mul (mul_comm n Mon ▸ idx.2)⟩
      ⟨idx.1 % Mon, Nat.mod_lt _ (Nat.pos_of_ne_zero hM0)⟩
  have hax' := hax cFlat
  rw [REForm.eval_not, REForm.eval_exN] at hax'
  apply hax'
  let xFlat : Fin ((B + 1) * n) → M := fun idx =>
    if hn0 : n = 0 then 0
    else pts ⟨idx.1 / n, Nat.div_lt_of_lt_mul (mul_comm (B + 1) n ▸ idx.2)⟩
      ⟨idx.1 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
  refine ⟨xFlat, ?_⟩
  let benv := List.ofFn xFlat ++ (List.ofFn cFlat ++ [])
  have hget_x : ∀ (r : Fin (B + 1)) (k : Fin n), benv.getD (r.1 * n + k.1) 0 = pts r k := by
    intro r k
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt k.2)
    have hlt : r.1 * n + k.1 < (B + 1) * n := by
      have h1 : (r.1 + 1) * n ≤ (B + 1) * n := Nat.mul_le_mul_right n r.2
      have h2 : r.1 * n + k.1 < r.1 * n + n := by omega
      linarith
    simp only [benv, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem?_ofFn,
      dif_pos hlt]
    simp only [Option.getD_some, xFlat, dif_neg hn0]
    have hdiv : (r.1 * n + k.1) / n = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hn0), Nat.div_eq_of_lt k.2, add_zero]
    have hmod : (r.1 * n + k.1) % n = k.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  have hget_c : ∀ (i : Fin n) (j : Fin Mon),
      benv.getD ((B + 1) * n + i.1 * Mon + j.1) 0 = c i j := by
    intro i j
    have hM0 : Mon ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.2)
    have hlt : i.1 * Mon + j.1 < n * Mon := by
      have h1 : i.1 * Mon + Mon ≤ n * Mon := by
        have := Nat.mul_le_mul_right Mon i.2; linarith
      omega
    have hge : (List.ofFn xFlat).length ≤ (B + 1) * n + i.1 * Mon + j.1 := by
      rw [List.length_ofFn]; omega
    have hsub : (B + 1) * n + i.1 * Mon + j.1 - (B + 1) * n = i.1 * Mon + j.1 := by omega
    simp only [benv, List.append_nil, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right hge, List.length_ofFn, hsub, List.getElem?_ofFn, dif_pos hlt]
    simp only [Option.getD_some, cFlat, dif_neg hM0]
    have hdiv : (i.1 * Mon + j.1) / Mon = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hM0), Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * Mon + j.1) % Mon = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  rw [REForm.eval_and, REForm.eval_andList, REForm.eval_andList]
  constructor
  · intro φ hφ
    rw [List.mem_ofFn] at hφ
    obtain ⟨r, rfl⟩ := hφ
    rw [REForm.eval_and, REForm.eval_andList, REForm.eval_not]
    constructor
    · intro ψ hψ
      rw [List.mem_ofFn] at hψ
      obtain ⟨i, rfl⟩ := hψ
      change (genericExpPolyTerm n d ((B + 1) * n) (r.1 * n) i.1).eval (fun _ => 0) benv = 0
      rw [eval_genericExpPolyTerm (fun _ => 0) benv n d ((B + 1) * n) (r.1 * n) i c (pts r)
        (hget_c i) (hget_x r), hP_eq i]
      exact hzeros (pts r) (hpts_mem r) i
    · change (genericJacDetTerm n d ((B + 1) * n) (r.1 * n)).eval (fun _ => 0) benv ≠ 0
      rw [eval_genericJacDetTerm (fun _ => 0) benv n d ((B + 1) * n) (r.1 * n) c (pts r)
        hget_c (hget_x r)]
      have hPfun : (fun i => coeffsToMvPoly n d (c i)) = P := funext hP_eq
      rw [hPfun]
      exact hnondeg (pts r) (hpts_mem r)
  · intro φ hφ
    rw [List.mem_flatten] at hφ
    obtain ⟨l, hl, hφl⟩ := hφ
    rw [List.mem_ofFn] at hl
    obtain ⟨r, rfl⟩ := hl
    rw [List.mem_ofFn] at hφl
    obtain ⟨s, rfl⟩ := hφl
    split_ifs with hrs
    · rw [eval_orList]
      have hne : pts r ≠ pts s := fun h => (Nat.ne_of_lt hrs) (congr_arg Fin.val (hpts_inj h))
      have hex : ∃ k : Fin n, pts r k ≠ pts s k := by
        by_contra hall
        push_neg at hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      refine ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      rw [REForm.eval_not]
      change benv.getD (r.1 * n + k.1) 0 ≠ benv.getD (s.1 * n + k.1) 0
      rw [hget_x r k, hget_x s k]
      exact hk
    · simp [REForm.top, REForm.eval]

end FODecide.RealExp
