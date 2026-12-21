module

public import NotWrong.Tactics.Procedures.RealExpDim1

@[expose] public section

set_option maxHeartbeats 1600000

/-!
# Real Closed Field Existential Completeness in `ModelsMW`

This module proves that for any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms`,
`M` is existentially closed in `N` for all purely algebraic (0-exponential) sign conditions
(`mw_rcf_sign_ec`) and in particular for all polynomial systems (`mw_rcf_polySysEC`), via
semantic Cohen–Hörmander sign tables over arbitrary models of `mwAxioms`.

This provides the `r = 0` base case for induction on the number of exponentials.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language MvPolynomial Polynomial FODecide.Theories

section RCFExistentialComplete

/-! ## Section 1: 1D Polynomial IVT, Rolle, and Asymptotic Signs in `ModelsMW` -/

/-- Embed a univariate polynomial `p : Polynomial R` into `MvPolynomial (Fin (1 + 1)) R`
as a polynomial in `X 0` (independent of `X 1`). -/
noncomputable def polyToMv1 {R : Type*} [CommRing R] (p : Polynomial R) :
    MvPolynomial (Fin (1 + 1)) R :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin (1 + 1))) p

lemma ev1_polyToMv1 {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (x : M) :
    letI := mwField hM
    ev1 hM (polyToMv1 p) x = p.eval x := by
  letI := mwField hM
  induction p using Polynomial.induction_on with
  | C c =>
      unfold polyToMv1
      rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.eval_C, ev1_C]
  | add p₁ p₂ ih₁ ih₂ =>
      unfold polyToMv1 at ih₁ ih₂ ⊢
      rw [map_add, Polynomial.eval_add, ev1_add, ih₁, ih₂]
  | monomial n c _ =>
      unfold polyToMv1
      rw [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Polynomial.aeval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [ev1_mul, ev1_C]
      congr 1
      have hpow : ∀ k : ℕ, ev1 hM (MvPolynomial.X (0 : Fin (1 + 1)) ^ k) x = x ^ k := by
        intro k
        induction k with
        | zero => simp [ev1, expLiftRing]
        | succ m ihm => rw [pow_succ, pow_succ, ev1_mul, ev1_X0, ihm]
      exact hpow (n + 1)

private lemma expPDerivRing_mul_1 {R : Type*} [CommRing R] (A B : MvPolynomial (Fin (1 + 1)) R) :
    expPDerivRing 1 0 (A * B) = A * expPDerivRing 1 0 B + B * expPDerivRing 1 0 A := by
  simp only [expPDerivRing, Derivation.leibniz, smul_eq_mul]
  ring

lemma expPDerivRing_polyToMv1 {R : Type*} [CommRing R] (p : Polynomial R) :
    expPDerivRing 1 0 (polyToMv1 p) = polyToMv1 p.derivative := by
  induction p using Polynomial.induction_on with
  | C c =>
      simp [polyToMv1, expPDerivRing, MvPolynomial.algebraMap_eq]
  | add p₁ p₂ ih₁ ih₂ =>
      simp only [polyToMv1, map_add, expPDerivRing] at ih₁ ih₂ ⊢
      rw [← ih₁, ← ih₂]
      ring
  | monomial n c _ =>
      simp only [polyToMv1, map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
      have h0 : expPDerivRing 1 0 (MvPolynomial.C c : MvPolynomial (Fin (1 + 1)) R) = 0 := by
        simp [expPDerivRing]
      have hX0 : expPDerivRing 1 0 (MvPolynomial.X (0 : Fin (1 + 1)) : MvPolynomial (Fin (1 + 1)) R) = 1 := by
        simp [expPDerivRing, MvPolynomial.pderiv_X]
      have hpow : ∀ k : ℕ,
          expPDerivRing 1 0 ((MvPolynomial.X (0 : Fin (1 + 1)) : MvPolynomial (Fin (1 + 1)) R) ^ k) =
          (k : MvPolynomial (Fin (1 + 1)) R) * (MvPolynomial.X (0 : Fin (1 + 1))) ^ (k - 1) := by
        intro k
        induction k with
        | zero => simp [expPDerivRing]
        | succ m ihm =>
            rw [pow_succ, expPDerivRing_mul_1, ihm, hX0, mul_one, Nat.add_sub_cancel]
            cases m with
            | zero => simp
            | succ m' =>
                simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                rw [pow_succ]
                ring
      rw [expPDerivRing_mul_1, h0, mul_zero, add_zero, hpow (n + 1)]
      simp only [Nat.add_sub_cancel, map_natCast]

/-- 1D IVT for univariate polynomials in any `M ⊨ mwAxioms`. -/
theorem mw_ivt_poly {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a ≤ b → p.eval a ≤ 0 → 0 ≤ p.eval b →
    ∃ c : M, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro hab ha hb
  rw [← ev1_polyToMv1 hM p a] at ha
  rw [← ev1_polyToMv1 hM p b] at hb
  obtain ⟨c, hac, hcb, hc0⟩ := mw_ivt_expPoly hM (polyToMv1 p) a b hab ha hb
  exact ⟨c, hac, hcb, by rwa [← ev1_polyToMv1 hM p c]⟩

/-- 1D IVT (decreasing direction) for univariate polynomials in any `M ⊨ mwAxioms`. -/
theorem mw_ivt_poly_neg {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a ≤ b → 0 ≤ p.eval a → p.eval b ≤ 0 →
    ∃ c : M, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab ha hb
  obtain ⟨c, hac, hcb, hc0⟩ := mw_ivt_poly hM (-p) a b hab
    (by simp only [Polynomial.eval_neg]; linarith)
    (by simp only [Polynomial.eval_neg]; linarith)
  exact ⟨c, hac, hcb, by simp only [Polynomial.eval_neg, neg_eq_zero] at hc0; exact hc0⟩

/-- 1D Rolle's theorem for univariate polynomials in any `M ⊨ mwAxioms`. -/
theorem mw_rolle_poly {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a < b → p.eval a = p.eval b →
    ∃ c : M, a < c ∧ c < b ∧ p.derivative.eval c = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro hab heq
  rw [← ev1_polyToMv1 hM p a, ← ev1_polyToMv1 hM p b] at heq
  obtain ⟨c, hac, hcb, hc0⟩ := mw_rolle_expPoly hM (polyToMv1 p) a b hab heq
  rw [expPDerivRing_polyToMv1, ev1_polyToMv1] at hc0
  exact ⟨c, hac, hcb, hc0⟩

/-- Helper: sign of a polynomial at `+∞` matches `SignType.sign p.leadingCoeff`. -/
lemma poly_sign_atTop {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Polynomial K) (hp : p ≠ 0) :
    ∃ B : K, ∀ x : K, B < x → SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  let d := p.natDegree
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr hlc
  let S : K := ∑ k ∈ Finset.range d, |p.coeff k|
  let B : K := max 1 (1 + S / |p.leadingCoeff|)
  refine ⟨B, fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hB2 : 1 + S / |p.leadingCoeff| < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hev : p.eval x = p.leadingCoeff * x ^ d + ∑ k ∈ Finset.range d, p.coeff k * x ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have htail : |∑ k ∈ Finset.range d, p.coeff k * x ^ k| ≤ S * x ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, p.coeff k * x ^ k|
        ≤ ∑ k ∈ Finset.range d, |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |p.coeff k| * x ^ k :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow, abs_of_pos hx0]
      _ ≤ ∑ k ∈ Finset.range d, |p.coeff k| * x ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkd : k ≤ d - 1 := by
            have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hx1) hkd) (abs_nonneg _)
      _ = S * x ^ (d - 1) := by rw [← Finset.sum_mul]
  cases hd : p.natDegree with
  | zero =>
      have hev0 : p.eval x = p.leadingCoeff := by
        rw [hev]; simp [d, hd]
      rw [hev0]
  | succ m =>
      have hpow_pos : 0 < x ^ m := pow_pos hx0 m
      have hS_lt : S < |p.leadingCoeff| * x := by
        have h1 : S / |p.leadingCoeff| < x := by linarith
        have h2 := (div_lt_iff₀ hlc_pos).mp h1
        linarith
      have htail_lt : |∑ k ∈ Finset.range (m + 1), p.coeff k * x ^ k| < |p.leadingCoeff| * x ^ (m + 1) := by
        have htail' : |∑ k ∈ Finset.range (m + 1), p.coeff k * x ^ k| ≤ S * x ^ m := by
          simpa [d, hd] using htail
        calc |∑ k ∈ Finset.range (m + 1), p.coeff k * x ^ k|
            ≤ S * x ^ m := htail'
          _ < (|p.leadingCoeff| * x) * x ^ m := mul_lt_mul_of_pos_right hS_lt hpow_pos
          _ = |p.leadingCoeff| * x ^ (m + 1) := by rw [pow_succ]; ring
      rw [hev]; simp only [d, hd]
      rcases lt_or_gt_of_ne hlc with hneg | hpos
      · have habs : |p.leadingCoeff| = -p.leadingCoeff := abs_of_neg hneg
        rw [habs] at htail_lt
        have hlt0 : p.leadingCoeff * x ^ (m + 1) + ∑ k ∈ Finset.range (m + 1), p.coeff k * x ^ k < 0 := by
          have := (abs_lt.mp htail_lt).2
          linarith
        rw [sign_neg hlt0, sign_neg hneg]
      · have habs : |p.leadingCoeff| = p.leadingCoeff := abs_of_pos hpos
        rw [habs] at htail_lt
        have hgt0 : 0 < p.leadingCoeff * x ^ (m + 1) + ∑ k ∈ Finset.range (m + 1), p.coeff k * x ^ k := by
          have := (abs_lt.mp htail_lt).1
          linarith
        rw [sign_pos hgt0, sign_pos hpos]

/-- Helper: sign of a polynomial at `-∞` matches `SignType.sign p.leadingCoeff * (-1)^p.natDegree`. -/
lemma poly_sign_atBot {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Polynomial K) (hp : p ≠ 0) :
    ∃ B : K, ∀ x : K, x < B →
      SignType.sign (p.eval x) = SignType.sign p.leadingCoeff * (-1 : SignType) ^ p.natDegree := by
  let q : Polynomial K := p.comp (-Polynomial.X)
  have hq_eval : ∀ x : K, q.eval x = p.eval (-x) := fun x => by
    simp [q, Polynomial.eval_comp]
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hp
    have h1 : q.comp (-Polynomial.X) = p := by
      simp [q, Polynomial.comp_assoc]
    rw [h0, Polynomial.zero_comp] at h1
    exact h1.symm
  have hq_deg : q.natDegree = p.natDegree := by
    simp [q, Polynomial.natDegree_comp]
  have hq_lc : q.leadingCoeff = p.leadingCoeff * (-1 : K) ^ p.natDegree := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hq_deg]
    have hcoeff : ∀ k, q.coeff k = p.coeff k * (-1 : K) ^ k := fun k => by
      dsimp only [q]
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      rw [← Polynomial.lcoeff_apply (R := K), map_sum]
      have hneg1 : (-1 : Polynomial K) = Polynomial.C (-1 : K) := by simp
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single k]
        · rw [Polynomial.lcoeff_apply, neg_eq_neg_one_mul, mul_pow, hneg1,
            ← map_pow, mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          ring
        · intro j _ hjk
          rw [Polynomial.lcoeff_apply, neg_eq_neg_one_mul, mul_pow, hneg1,
            ← map_pow, mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow,
            if_neg (Ne.symm hjk), mul_zero]
        · intro h; exact absurd hk h
      · rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        rw [Polynomial.lcoeff_apply, neg_eq_neg_one_mul, mul_pow, hneg1,
          ← map_pow, mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow,
          if_neg (Ne.symm hjk), mul_zero]
    exact hcoeff p.natDegree
  obtain ⟨B, hB⟩ := poly_sign_atTop q hq_ne
  refine ⟨-B, fun x hx => ?_⟩
  have hnx : B < -x := by linarith
  have h1 := hB (-x) hnx
  have hpow_sign : ∀ n : ℕ, SignType.sign ((-1 : K) ^ n) = (-1 : SignType) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ, sign_mul, ihm, sign_neg (by norm_num : (-1 : K) < 0)]
  rw [hq_eval, neg_neg, hq_lc, sign_mul, hpow_sign] at h1
  exact h1

/-! ## Section 2: Ordered-Field Sign Tables -/

/-- A sign table over an ordered field: value on `(-∞, x₁)`, then `(point value, next interval value)` pairs. -/
structure KTab (V W : Type*) where
  first : V
  cells : List (W × V)

/-- Validity of `cells` after `lo` (either `⊥` for `-∞`, or a point `a : K`). -/
def KValidFrom {K : Type*} [LinearOrder K] {V W : Type*}
    (oi : K → V) (op : K → W) : WithBot K → V → List (W × V) → Prop
  | lo, iv, [] => ∀ x : K, lo < (x : WithBot K) → oi x = iv
  | lo, iv, (pv, iv') :: cs =>
      ∃ a : K, lo < (a : WithBot K) ∧ (∀ x : K, lo < (x : WithBot K) → x < a → oi x = iv) ∧
        op a = pv ∧ KValidFrom oi op (a : WithBot K) iv' cs

def KValid {K : Type*} [LinearOrder K] {V W : Type*}
    (oi : K → V) (op : K → W) (T : KTab V W) : Prop :=
  KValidFrom oi op ⊥ T.first T.cells

def kMapCells {V W V' W' : Type*} (fi : V → V') (fp : W → W') (cs : List (W × V)) : List (W' × V') :=
  cs.map fun c => (fp c.1, fi c.2)

lemma KValidFrom.map {K : Type*} [LinearOrder K] {V W V' W' : Type*}
    {oi : K → V} {op : K → W} {oi' : K → V'} {op' : K → W'}
    {fi : V → V'} {fp : W → W'}
    (hi : ∀ x, fi (oi x) = oi' x) (hp : ∀ x, fp (op x) = op' x)
    {lo : WithBot K} {iv : V} {cs : List (W × V)} (h : KValidFrom oi op lo iv cs) :
    KValidFrom oi' op' lo (fi iv) (kMapCells fi fp cs) := by
  induction cs generalizing lo iv with
  | nil => intro x hx; rw [← hi, h x hx]
  | cons c cs ih =>
      obtain ⟨a, hla, h1, h2, h3⟩ := h
      exact ⟨a, hla, fun x hx hxa => by rw [← hi, h1 x hx hxa], by rw [← hp, h2], ih h3⟩

lemma KValid.map {K : Type*} [LinearOrder K] {V W V' W' : Type*}
    {oi : K → V} {op : K → W} {oi' : K → V'} {op' : K → W'}
    {fi : V → V'} {fp : W → W'}
    (hi : ∀ x, fi (oi x) = oi' x) (hp : ∀ x, fp (op x) = op' x)
    {T : KTab V W} (h : KValid oi op T) :
    KValid oi' op' ⟨fi T.first, kMapCells fi fp T.cells⟩ :=
  KValidFrom.map hi hp h

def kValsCells {V : Type*} : List (V × V) → List V
  | [] => []
  | (p, i) :: cs => p :: i :: kValsCells cs

def KTab.vals {V : Type*} (T : KTab V V) : List V := T.first :: kValsCells T.cells

lemma KValidFrom.mem_vals {K : Type*} [LinearOrder K] {V : Type*}
    {o : K → V} {lo : WithBot K} {iv : V} {cs : List (V × V)}
    (h : KValidFrom o o lo iv cs) {x : K} (hx : lo < (x : WithBot K)) :
    o x ∈ iv :: kValsCells cs := by
  induction cs generalizing lo iv with
  | nil =>
      simp only [kValsCells, List.mem_singleton]
      exact h x hx
  | cons c cs ih =>
      obtain ⟨a, hla, h1, h2, h3⟩ := h
      rcases lt_trichotomy x a with hlt | rfl | hgt
      · rw [h1 x hx hlt]; exact List.mem_cons_self
      · rw [h2]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · have := ih h3 (WithBot.coe_lt_coe.mpr hgt)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)

lemma KValid.mem_vals {K : Type*} [LinearOrder K] {V : Type*}
    {o : K → V} {T : KTab V V} (h : KValid o o T) (x : K) :
    o x ∈ T.vals :=
  KValidFrom.mem_vals h (WithBot.bot_lt_coe x)

lemma KValidFrom.exists_of_mem_vals {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} {o : K → V} {lo : WithBot K} {iv : V} {cs : List (V × V)}
    (h : KValidFrom o o lo iv cs) {v : V} (hv : v ∈ iv :: kValsCells cs) :
    ∃ x : K, lo < (x : WithBot K) ∧ o x = v := by
  induction cs generalizing lo iv with
  | nil =>
      simp only [kValsCells, List.mem_singleton] at hv
      subst hv
      cases lo with
      | bot => exact ⟨0, WithBot.bot_lt_coe 0, h 0 (WithBot.bot_lt_coe 0)⟩
      | coe b =>
          exact ⟨b + 1, WithBot.coe_lt_coe.mpr (by linarith),
            h (b + 1) (WithBot.coe_lt_coe.mpr (by linarith))⟩
  | cons c cs ih =>
      obtain ⟨a, hla, h1, h2, h3⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv'
      · cases lo with
        | bot =>
            exact ⟨a - 1, WithBot.bot_lt_coe _, h1 (a - 1) (WithBot.bot_lt_coe _) (by linarith)⟩
        | coe b =>
            have hba : b < a := WithBot.coe_lt_coe.mp hla
            let mid := (b + a) / 2
            exact ⟨mid, WithBot.coe_lt_coe.mpr (by dsimp [mid]; linarith),
              h1 mid (WithBot.coe_lt_coe.mpr (by dsimp [mid]; linarith)) (by dsimp [mid]; linarith)⟩
      · rcases List.mem_cons.mp hv' with rfl | hv''
        · exact ⟨a, hla, h2⟩
        · obtain ⟨x, hax, hox⟩ := ih h3 hv''
          exact ⟨x, lt_trans hla hax, hox⟩

lemma KValid.exists_of_mem_vals {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {V : Type*} {o : K → V} {T : KTab V V} (h : KValid o o T) {v : V} (hv : v ∈ T.vals) :
    ∃ x : K, o x = v := by
  obtain ⟨x, _, hox⟩ := KValidFrom.exists_of_mem_vals h hv
  exact ⟨x, hox⟩

/-- Merge adjacent intervals of a table when a cell point has the same value as both adjacent intervals. -/
def kMergeCells {V : Type*} [DecidableEq V] : V → List (V × V) → List (V × V)
  | _, [] => []
  | iv, (pv, iv') :: cs =>
      if pv = iv ∧ iv' = iv then kMergeCells iv cs
      else (pv, iv') :: kMergeCells iv' cs

lemma KValidFrom.merge {K : Type*} [LinearOrder K] {V : Type*} [DecidableEq V]
    {o : K → V} {lo : WithBot K} {iv : V} {cs : List (V × V)}
    (h : KValidFrom o o lo iv cs) :
    KValidFrom o o lo iv (kMergeCells iv cs) := by
  induction cs generalizing lo iv with
  | nil => exact h
  | cons c cs ih =>
      rcases c with ⟨pv, iv'⟩
      obtain ⟨a, hla, h1, h2, h3⟩ := h
      unfold kMergeCells
      split_ifs with heq
      · rcases heq with ⟨hpv, hiv'⟩
        rw [hpv] at h2
        rw [hiv'] at h3
        have h3' := ih h3
        -- Combine `(-, a)`, `a`, and `(a, -)` into one valid range from `lo`!
        clear ih h3
        cases hcs : kMergeCells iv cs with
        | nil =>
            rw [hcs] at h3'
            intro x hx
            rcases lt_trichotomy x a with hlt | rfl | hgt
            · exact h1 x hx hlt
            · exact h2
            · exact h3' x (WithBot.coe_lt_coe.mpr hgt)
        | cons d ds =>
            rw [hcs] at h3'
            obtain ⟨b, hab, hb1, hb2, hb3⟩ := h3'
            refine ⟨b, lt_trans hla hab, ?_, hb2, hb3⟩
            intro x hx hxb
            rcases lt_trichotomy x a with hlt | rfl | hgt
            · exact h1 x hx hlt
            · exact h2
            · exact hb1 x (WithBot.coe_lt_coe.mpr hgt) hxb
      · exact ⟨a, hla, h1, h2, ih h3⟩

lemma KValid.merge {K : Type*} [LinearOrder K] {V : Type*} [DecidableEq V]
    {o : K → V} {T : KTab V V} (h : KValid o o T) :
    KValid o o ⟨T.first, kMergeCells T.first T.cells⟩ :=
  KValidFrom.merge h

/-- Insert a polynomial `p` (with `sBot` = sign at `-∞`, `sTop` = sign at `+∞`,
`dSign : V → SignType` = sign of `p'` on an open interval with value `iv`, and
`cells` carrying `(sign p at point, point value, next interval value)`) into a table. -/
def kInsCells {V : Type*} (dSign : V → SignType) (sTop : SignType) :
    SignType → V → List ((SignType × V) × V) → List ((SignType × V) × (SignType × V))
  | sL, iv, [] =>
      if sL ≠ 0 ∧ sTop ≠ 0 ∧ sL ≠ sTop then
        [((0, iv), (sTop, iv))]
      else []
  | sL, iv, ((sp, pv), iv') :: cs =>
      if sL ≠ 0 ∧ sp ≠ 0 ∧ sL ≠ sp then
        ((0, iv), (sp, iv)) :: ((sp, pv), (sp, iv')) :: kInsCells dSign sTop sp iv' cs
      else
        let sNext := if sp = 0 then dSign iv' else sp
        ((sp, pv), (sNext, iv')) :: kInsCells dSign sTop sNext iv' cs

lemma sign_ne_zero_iff {K : Type*} [LinearOrder K] [Zero K] (x : K) :
    SignType.sign x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx; subst hx; exact h (by simp)
  · intro h h0
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [sign_neg hlt] at h0; exact absurd h0 (by decide)
    · rw [sign_pos hgt] at h0; exact absurd h0 (by decide)

lemma sign_eq_pos_iff {K : Type*} [LinearOrder K] [Zero K] (x : K) :
    SignType.sign x = 1 ↔ 0 < x := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [sign_neg hlt] at h; exact absurd h (by decide)
    · simp at h
    · exact hgt
  · exact sign_pos

lemma sign_eq_neg_iff {K : Type*} [LinearOrder K] [Zero K] (x : K) :
    SignType.sign x = -1 ↔ x < 0 := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact hlt
    · simp at h
    · rw [sign_pos hgt] at h; exact absurd h (by decide)
  · exact sign_neg

/-- If `p' ≠ 0` on an open interval `(lo, hi)` (where `lo : WithBot K`, `hi : WithTop K`),
then `p` is strictly monotone (injective!) on `(lo, hi)`. -/
lemma poly_strictMono_or_anti_on_interval {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (lo : WithBot M) (hi : WithTop M) :
    letI := mwField hM; letI := mwLinearOrder hM
    (∀ x : M, lo < (x : WithBot M) → (x : WithTop M) < hi → p.derivative.eval x ≠ 0) →
    (∀ x y : M, lo < (x : WithBot M) → x < y → (y : WithTop M) < hi → p.eval x ≠ p.eval y) := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro hderiv x y hlo hxy hhi heq
  obtain ⟨c, hxc, hcy, hc0⟩ := mw_rolle_poly hM p x y hxy heq
  exact hderiv c (lt_trans hlo (WithBot.coe_lt_coe.mpr hxc))
    (lt_trans (WithTop.coe_lt_coe.mpr hcy) hhi) hc0

/-- If `p' ≠ 0` on `(a, b)` and `p(a) = 0`, then `p` has constant nonzero sign on `(a, b)`. -/
lemma poly_sign_const_of_no_root {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (lo : WithBot M) (hi : WithTop M) :
    letI := mwField hM; letI := mwLinearOrder hM
    (∀ x : M, lo < (x : WithBot M) → (x : WithTop M) < hi → p.eval x ≠ 0) →
    ∀ x y : M, lo < (x : WithBot M) → (x : WithTop M) < hi →
      lo < (y : WithBot M) → (y : WithTop M) < hi →
      SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  letI := mwField hM; letI := mwLinearOrder hM
  intro hno x y hxl hxh hyl hyh
  wlog hxy : x ≤ y generalizing x y
  · exact (this y x hyl hyh hxl hxh (le_of_not_ge hxy)).symm
  have hx0 := hno x hxl hxh
  have hy0 := hno y hyl hyh
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;> rcases lt_or_gt_of_ne hy0 with hyneg | hypos
  · rw [sign_neg hxneg, sign_neg hyneg]
  · obtain ⟨c, hxc, hcy, hc0⟩ := mw_ivt_poly hM p x y hxy (le_of_lt hxneg) (le_of_lt hypos)
    exact absurd hc0 (hno c (lt_of_lt_of_le hxl (WithBot.coe_le_coe.mpr hxc))
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hcy) hyh))
  · obtain ⟨c, hxc, hcy, hc0⟩ := mw_ivt_poly_neg hM p x y hxy (le_of_lt hxpos) (le_of_lt hyneg)
    exact absurd hc0 (hno c (lt_of_lt_of_le hxl (WithBot.coe_le_coe.mpr hxc))
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hcy) hyh))
  · rw [sign_pos hxpos, sign_pos hypos]

/-- Predicate asserting `p'` has constant nonzero sign `dSign iv` on every open interval of a
table `cs` starting at `lo`, AND `o` is valid on `cs`, with point observation `(sign p, o)`. -/
def KValidForIns {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M) {V : Type*}
    (p : letI := mwField hM; Polynomial M) (o : M → V) (dSign : V → SignType) :
    letI := mwLinearOrder hM
    WithBot M → V → List ((SignType × V) × V) → Prop :=
  letI := mwField hM; letI := mwLinearOrder hM
  fun lo iv cs =>
    match cs with
    | [] =>
        dSign iv ≠ 0 ∧
        (∀ x : M, lo < (x : WithBot M) → o x = iv) ∧
        (∀ x : M, lo < (x : WithBot M) → SignType.sign (p.derivative.eval x) = dSign iv)
    | ((sp, pv), iv') :: cs' =>
        dSign iv ≠ 0 ∧
        ∃ a : M, lo < (a : WithBot M) ∧
          (∀ x : M, lo < (x : WithBot M) → x < a → o x = iv) ∧
          (∀ x : M, lo < (x : WithBot M) → x < a → SignType.sign (p.derivative.eval x) = dSign iv) ∧
          SignType.sign (p.eval a) = sp ∧ o a = pv ∧
          KValidForIns hM p o dSign (a : WithBot M) iv' cs'

/-- Mean Value Theorem for univariate polynomials in `ModelsMW`: if `a < b`, then `∃ c ∈ (a, b)`
with `p'(c) = (p(b) - p(a)) / (b - a)`. -/
lemma mw_mvt_poly {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M)
    (p : letI := mwField hM; Polynomial M) (a b : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    a < b → ∃ c : M, a < c ∧ c < b ∧ p.derivative.eval c = (p.eval b - p.eval a) / (b - a) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro hab
  let m : M := (p.eval b - p.eval a) / (b - a)
  let h : Polynomial M := p - Polynomial.C m * (Polynomial.X - Polynomial.C a)
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hha : h.eval a = p.eval a := by simp [h]
  have hhb : h.eval b = p.eval a := by
    simp only [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp [m]
    field_simp
    ring
  obtain ⟨c, hac, hcb, hc0⟩ := mw_rolle_poly hM h a b hab (hha.trans hhb.symm)
  have hderiv : h.derivative = p.derivative - Polynomial.C m := by
    simp [h]
  rw [hderiv, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hc0
  exact ⟨c, hac, hcb, hc0⟩

/-- Main insertion theorem for `kInsCells`: if `p ≠ 0` has sign `sTop ≠ 0` at `+∞`, sign `sL ≠ 0`
just to the right of `lo`, and `p'` has constant nonzero sign `dSign iv` on every open interval
of `cs`, then `kInsCells dSign sTop sL iv cs` is a valid table for `x ↦ (sign(p(x)), o x)`. -/
lemma KValidForIns.ins {M : Type*} [ringUnaryLang.Structure M] (hM : ModelsMW M) {V : Type*}
    (p : letI := mwField hM; Polynomial M) (hp_ne : p ≠ 0) (o : M → V) (dSign : V → SignType)
    (sTop : SignType) (hsTop : sTop ≠ 0)
    (hTop : letI := mwField hM; letI := mwLinearOrder hM;
      ∃ B : M, ∀ x : M, B < x → SignType.sign (p.eval x) = sTop) :
    ∀ (cs : List ((SignType × V) × V)) (lo : WithBot M) (sL : SignType) (iv : V),
      letI := mwField hM; letI := mwLinearOrder hM
      sL ≠ 0 →
      (∃ B : M, lo < (B : WithBot M) ∧
        ∀ x : M, lo < (x : WithBot M) → x < B → SignType.sign (p.eval x) = sL) →
      KValidForIns hM p o dSign lo iv cs →
      KValidFrom (fun x => (SignType.sign (p.eval x), o x))
        (fun x => (SignType.sign (p.eval x), o x))
        lo (sL, iv) (kInsCells dSign sTop sL iv cs) := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  intro cs
  induction cs with
  | nil =>
      intro lo sL iv hsL ⟨BL, hloBL, hBL⟩ ⟨hd_ne, ho, hderivS⟩
      have hderiv : ∀ x : M, lo < (x : WithBot M) → p.derivative.eval x ≠ 0 := fun x hx =>
        (sign_ne_zero_iff _).mp ((hderivS x hx).symm ▸ hd_ne)
      unfold kInsCells
      obtain ⟨BT, hBT⟩ := hTop
      -- Take `xL` in `(lo, BL)` and `xT > max BT xL`
      have hexL : ∃ xL : M, lo < (xL : WithBot M) ∧ xL < BL := by
        cases lo with
        | bot => exact ⟨BL - 1, WithBot.bot_lt_coe _, by linarith⟩
        | coe b =>
            have hb : b < BL := WithBot.coe_lt_coe.mp hloBL
            exact ⟨(b + BL) / 2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
      obtain ⟨xL, hloxL, hxLBL⟩ := hexL
      have hsxL : SignType.sign (p.eval xL) = sL := hBL xL hloxL hxLBL
      let xT : M := max BT xL + 1
      have hxLT : xL < xT := by dsimp [xT]; linarith [le_max_right BT xL]
      have hxBT : BT < xT := by dsimp [xT]; linarith [le_max_left BT xL]
      have hsxT : SignType.sign (p.eval xT) = sTop := hBT xT hxBT
      split_ifs with hopp
      · -- Opposite nonzero signs `sL ≠ sTop`: `p` has a unique root `r` in `(lo, ∞)`!
        have hex_r : ∃ r : M, xL < r ∧ r < xT ∧ p.eval r = 0 := by
          have hne_sL : p.eval xL ≠ 0 := (sign_ne_zero_iff _).mp (hsxL.symm ▸ hsL)
          have hne_sT : p.eval xT ≠ 0 := (sign_ne_zero_iff _).mp (hsxT.symm ▸ hsTop)
          rcases lt_or_gt_of_ne hne_sL with hLneg | hLpos <;>
          rcases lt_or_gt_of_ne hne_sT with hTneg | hTpos
          · rw [sign_neg hLneg] at hsxL; rw [sign_neg hTneg] at hsxT
            exact absurd (hsxL.symm.trans hsxT) hopp.2.2
          · obtain ⟨r, h1, h2, hr0⟩ := mw_ivt_poly hM p xL xT (le_of_lt hxLT) (le_of_lt hLneg) (le_of_lt hTpos)
            exact ⟨r, lt_of_le_of_ne h1 (fun h => hne_sL (h ▸ hr0)),
              lt_of_le_of_ne h2 (fun h => hne_sT (h.symm ▸ hr0)), hr0⟩
          · obtain ⟨r, h1, h2, hr0⟩ := mw_ivt_poly_neg hM p xL xT (le_of_lt hxLT) (le_of_lt hLpos) (le_of_lt hTneg)
            exact ⟨r, lt_of_le_of_ne h1 (fun h => hne_sL (h ▸ hr0)),
              lt_of_le_of_ne h2 (fun h => hne_sT (h.symm ▸ hr0)), hr0⟩
          · rw [sign_pos hLpos] at hsxL; rw [sign_pos hTpos] at hsxT
            exact absurd (hsxL.symm.trans hsxT) hopp.2.2
        obtain ⟨r, hxLr, hrxT, hr0⟩ := hex_r
        have hlor : lo < (r : WithBot M) := lt_trans hloxL (WithBot.coe_lt_coe.mpr hxLr)
        have hno_left : ∀ x : M, lo < (x : WithBot M) → x < r → p.eval x ≠ 0 := fun x hx hxr h0 =>
          poly_strictMono_or_anti_on_interval hM p lo ⊤
            (fun c hc _ => hderiv c hc) x r hx hxr (WithTop.coe_lt_top r) (h0.trans hr0.symm)
        have hno_right : ∀ x : M, r < x → p.eval x ≠ 0 := fun x hrx h0 =>
          poly_strictMono_or_anti_on_interval hM p lo ⊤
            (fun c hc _ => hderiv c hc) r x hlor hrx (WithTop.coe_lt_top x) (hr0.trans h0.symm)
        refine ⟨r, hlor, ?_, ?_, ?_⟩
        · intro x hx hxr
          ext
          · have h1 := poly_sign_const_of_no_root hM p lo (r : WithTop M)
              (fun z hzl hzr => hno_left z hzl (WithTop.coe_lt_coe.mp hzr))
              x xL hx (WithTop.coe_lt_coe.mpr hxr) hloxL (WithTop.coe_lt_coe.mpr hxLr)
            exact h1.trans hsxL
          · exact ho x hx
        · ext
          · simp [hr0]
          · exact ho r hlor
        · intro x hx
          have hrx : r < x := WithBot.coe_lt_coe.mp hx
          ext
          · have h1 := poly_sign_const_of_no_root hM p (r : WithBot M) ⊤
              (fun z hzl _ => hno_right z (WithBot.coe_lt_coe.mp hzl))
              x xT hx (WithTop.coe_lt_top x) (WithBot.coe_lt_coe.mpr hrxT) (WithTop.coe_lt_top xT)
            exact h1.trans hsxT
          · exact ho x (lt_trans hlor hx)
      · -- Same sign `sL = sTop`: `p` has NO root on `(lo, ∞)`!
        have heq_s : sL = sTop := by
          by_contra hne; exact hopp ⟨hsL, hsTop, hne⟩
        have hno : ∀ x : M, lo < (x : WithBot M) → p.eval x ≠ 0 := by
          intro x hx h0
          -- Take `x1 < x < x2` with `p(x1)` sign `sL` and `p(x2)` sign `sTop = sL`!
          have hex1 : ∃ x1 : M, lo < (x1 : WithBot M) ∧ x1 < x ∧ SignType.sign (p.eval x1) = sL := by
            cases lo with
            | bot =>
                let z := min BL x - 1
                exact ⟨z, WithBot.bot_lt_coe _, by dsimp [z]; linarith [min_le_right BL x],
                  hBL z (WithBot.bot_lt_coe _) (by dsimp [z]; linarith [min_le_left BL x])⟩
            | coe b =>
                have hb1 : b < BL := WithBot.coe_lt_coe.mp hloBL
                have hb2 : b < x := WithBot.coe_lt_coe.mp hx
                let z := (b + min BL x) / 2
                have hmin : b < min BL x := lt_min hb1 hb2
                exact ⟨z, WithBot.coe_lt_coe.mpr (by dsimp [z]; linarith),
                  by dsimp [z]; linarith [min_le_right BL x],
                  hBL z (WithBot.coe_lt_coe.mpr (by dsimp [z]; linarith))
                    (by dsimp [z]; linarith [min_le_left BL x])⟩
          obtain ⟨x1, hlox1, hx1x, hs1⟩ := hex1
          let x2 := max BT x + 1
          have hxx2 : x < x2 := by dsimp [x2]; linarith [le_max_right BT x]
          have hs2 : SignType.sign (p.eval x2) = sL := (hBT x2 (by dsimp [x2]; linarith [le_max_left BT x])).trans heq_s.symm
          -- Since `p(x1)` and `p(x2)` have the same nonzero sign `sL` and `p(x) = 0`, `p` takes the same value
          -- on `(x1, x)` and `(x, x2)` (by IVT on `min(|p(x1)|, |p(x2)|) / 2`), contradicting injectivity!
          have hne1 : p.eval x1 ≠ 0 := (sign_ne_zero_iff _).mp (hs1.symm ▸ hsL)
          have hne2 : p.eval x2 ≠ 0 := (sign_ne_zero_iff _).mp (hs2.symm ▸ hsL)
          rcases lt_or_gt_of_ne hne1 with h1neg | h1pos
          · have h2neg : p.eval x2 < 0 := (sign_eq_neg_iff _).mp (hs2.trans (hs1.symm.trans (sign_neg h1neg)))
            let v := max (p.eval x1) (p.eval x2) / 2
            have hv1 : p.eval x1 ≤ v := by dsimp [v]; linarith [le_max_left (p.eval x1) (p.eval x2)]
            have hv2 : p.eval x2 ≤ v := by dsimp [v]; linarith [le_max_right (p.eval x1) (p.eval x2)]
            have hv0 : v < 0 := by dsimp [v]; linarith [max_lt h1neg h2neg]
            obtain ⟨c1, hc1l, hc1r, hc1eq⟩ := mw_ivt_poly hM (p - Polynomial.C v) x1 x (le_of_lt hx1x)
              (by simp; linarith) (by simp [h0]; linarith)
            obtain ⟨c2, hc2l, hc2r, hc2eq⟩ := mw_ivt_poly_neg hM (p - Polynomial.C v) x x2 (le_of_lt hxx2)
              (by simp [h0]; linarith) (by simp; linarith)
            simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hc1eq hc2eq
            have hc1_lt : c1 < x := lt_of_le_of_ne hc1r (fun h => by rw [h, h0] at hc1eq; linarith)
            have hc2_gt : x < c2 := lt_of_le_of_ne hc2l (fun h => by rw [← h, h0] at hc2eq; linarith)
            exact poly_strictMono_or_anti_on_interval hM p lo ⊤
              (fun c hc _ => hderiv c hc) c1 c2
              (lt_of_lt_of_le hlox1 (WithBot.coe_le_coe.mpr hc1l))
              (lt_trans hc1_lt hc2_gt) (WithTop.coe_lt_top c2) (hc1eq.trans hc2eq.symm)
          · have h2pos : 0 < p.eval x2 := (sign_eq_pos_iff _).mp (hs2.trans (hs1.symm.trans (sign_pos h1pos)))
            let v := min (p.eval x1) (p.eval x2) / 2
            have hv1 : v ≤ p.eval x1 := by dsimp [v]; linarith [min_le_left (p.eval x1) (p.eval x2)]
            have hv2 : v ≤ p.eval x2 := by dsimp [v]; linarith [min_le_right (p.eval x1) (p.eval x2)]
            have hv0 : 0 < v := by dsimp [v]; linarith [lt_min h1pos h2pos]
            obtain ⟨c1, hc1l, hc1r, hc1eq⟩ := mw_ivt_poly_neg hM (p - Polynomial.C v) x1 x (le_of_lt hx1x)
              (by simp; linarith) (by simp [h0]; linarith)
            obtain ⟨c2, hc2l, hc2r, hc2eq⟩ := mw_ivt_poly hM (p - Polynomial.C v) x x2 (le_of_lt hxx2)
              (by simp [h0]; linarith) (by simp; linarith)
            simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hc1eq hc2eq
            have hc1_lt : c1 < x := lt_of_le_of_ne hc1r (fun h => by rw [h, h0] at hc1eq; linarith)
            have hc2_gt : x < c2 := lt_of_le_of_ne hc2l (fun h => by rw [← h, h0] at hc2eq; linarith)
            exact poly_strictMono_or_anti_on_interval hM p lo ⊤
              (fun c hc _ => hderiv c hc) c1 c2
              (lt_of_lt_of_le hlox1 (WithBot.coe_le_coe.mpr hc1l))
              (lt_trans hc1_lt hc2_gt) (WithTop.coe_lt_top c2) (hc1eq.trans hc2eq.symm)
        intro x hx
        ext
        · exact (poly_sign_const_of_no_root hM p lo ⊤ (fun z hzl _ => hno z hzl)
            x xL hx (WithTop.coe_lt_top x) hloxL (WithTop.coe_lt_top xL)).trans hsxL
        · exact ho x hx
  | cons c cs ih =>
      rcases c with ⟨⟨sp, pv⟩, iv'⟩
      intro lo sL iv hsL ⟨BL, hloBL, hBL⟩ ⟨hd_ne, a, hloa, ho, hderivS, hpa, hoa, hrest⟩
      have hderiv : ∀ x : M, lo < (x : WithBot M) → x < a → p.derivative.eval x ≠ 0 := fun x hx hxa =>
        (sign_ne_zero_iff _).mp ((hderivS x hx hxa).symm ▸ hd_ne)
      unfold kInsCells
      -- Find `xL ∈ (lo, min BL a)` with `sign(p(xL)) = sL`
      have hexL : ∃ xL : M, lo < (xL : WithBot M) ∧ xL < a ∧ SignType.sign (p.eval xL) = sL := by
        cases lo with
        | bot =>
            let z := min BL a - 1
            exact ⟨z, WithBot.bot_lt_coe _, by dsimp [z]; linarith [min_le_right BL a],
              hBL z (WithBot.bot_lt_coe _) (by dsimp [z]; linarith [min_le_left BL a])⟩
        | coe b =>
            have hb1 : b < BL := WithBot.coe_lt_coe.mp hloBL
            have hb2 : b < a := WithBot.coe_lt_coe.mp hloa
            let z := (b + min BL a) / 2
            have hmin : b < min BL a := lt_min hb1 hb2
            exact ⟨z, WithBot.coe_lt_coe.mpr (by dsimp [z]; linarith),
              by dsimp [z]; linarith [min_le_right BL a],
              hBL z (WithBot.coe_lt_coe.mpr (by dsimp [z]; linarith))
                (by dsimp [z]; linarith [min_le_left BL a])⟩
      obtain ⟨xL, hloxL, hxLa, hsxL⟩ := hexL
      -- Also: on `(a, aR)`, `p'` has constant nonzero sign `dSign iv'`!
      have hex_aR : dSign iv' ≠ 0 ∧ ∃ aR : M, a < aR ∧
          ∀ x : M, a < x → x < aR → SignType.sign (p.derivative.eval x) = dSign iv' := by
        cases cs with
        | nil =>
            exact ⟨hrest.1, a + 1, by linarith, fun x hax _ => hrest.2.2 x (WithBot.coe_lt_coe.mpr hax)⟩
        | cons d ds =>
            obtain ⟨hd', b, hab, _, hdb, _⟩ := hrest
            exact ⟨hd', b, WithBot.coe_lt_coe.mp hab, fun x hax hxb => hdb x (WithBot.coe_lt_coe.mpr hax) hxb⟩
      obtain ⟨hd'_ne, aR, haaR, hderivR⟩ := hex_aR
      -- Helper: if `p(a) ≠ 0`, then `p` has sign `sp` just to the right of `a` (by continuity of polynomials!)
      have hright_nonzero : sp ≠ 0 →
          ∃ B : M, (a : WithBot M) < (B : WithBot M) ∧
            ∀ x : M, (a : WithBot M) < (x : WithBot M) → x < B → SignType.sign (p.eval x) = sp := by
        intro hsp_ne
        have hpa_ne : p.eval a ≠ 0 := (sign_ne_zero_iff _).mp (hpa.symm ▸ hsp_ne)
        -- Polynomial Lipschitz bound on `[a, a + 1]`
        obtain ⟨L0, hL0nn, hLip⟩ := ev1_lipschitz hM (polyToMv1 p) a (a + 1) (by linarith)
        let L := L0 + 1
        have hLpos : 0 < L := by dsimp [L]; linarith
        let δ := min (2⁻¹ : M) (|p.eval a| / (2 * L))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (abs_pos.mpr hpa_ne) (by linarith))
        refine ⟨a + δ, WithBot.coe_lt_coe.mpr (by linarith), fun x hax hxB => ?_⟩
        have hax' : a < x := WithBot.coe_lt_coe.mp hax
        have hxa_le_half : |x - a| ≤ (2⁻¹ : M) := by
          rw [abs_of_pos (by linarith)]
          exact le_trans (le_of_lt (by linarith)) (min_le_left _ _)
        have hx1 : x ≤ a + 1 := by
          have : x - a ≤ 2⁻¹ := (abs_le.mp hxa_le_half).2
          linarith
        have hdiff0 := hLip a x (le_refl a) (by linarith) (le_of_lt hax') hx1 hxa_le_half
        rw [ev1_polyToMv1, ev1_polyToMv1] at hdiff0
        have hdiff : |p.eval x - p.eval a| ≤ L * |x - a| := by
          dsimp [L]; nlinarith [abs_nonneg (x - a)]
        have hxa_lt : |x - a| < |p.eval a| / (2 * L) := by
          rw [abs_of_pos (by linarith)]
          exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
        have hsmall : |p.eval x - p.eval a| < |p.eval a| / 2 := by
          calc |p.eval x - p.eval a| ≤ L * |x - a| := hdiff
            _ < L * (|p.eval a| / (2 * L)) := mul_lt_mul_of_pos_left hxa_lt hLpos
            _ = |p.eval a| / 2 := by field_simp
        rw [← hpa]
        rcases lt_or_gt_of_ne hpa_ne with hneg | hpos
        · rw [abs_of_neg hneg] at hsmall
          have : p.eval x < 0 := by linarith [(abs_lt.mp hsmall).2]
          rw [sign_neg this, sign_neg hneg]
        · rw [abs_of_pos hpos] at hsmall
          have : 0 < p.eval x := by linarith [(abs_lt.mp hsmall).1]
          rw [sign_pos this, sign_pos hpos]
      by_cases hopp : sL ≠ 0 ∧ sp ≠ 0 ∧ sL ≠ sp
      · rw [if_pos hopp]
        -- Opposite nonzero signs `sL ≠ sp`: `p` has a unique root `r ∈ (lo, a)`!
        have hne_sL : p.eval xL ≠ 0 := (sign_ne_zero_iff _).mp (hsxL.symm ▸ hsL)
        have hne_sp : p.eval a ≠ 0 := (sign_ne_zero_iff _).mp (hpa.symm ▸ hopp.2.1)
        have hex_r : ∃ r : M, xL < r ∧ r < a ∧ p.eval r = 0 := by
          rcases lt_or_gt_of_ne hne_sL with hLneg | hLpos <;>
          rcases lt_or_gt_of_ne hne_sp with hPneg | hPpos
          · rw [sign_neg hLneg] at hsxL; rw [sign_neg hPneg] at hpa
            exact absurd (hsxL.symm.trans hpa) hopp.2.2
          · obtain ⟨r, h1, h2, hr0⟩ := mw_ivt_poly hM p xL a (le_of_lt hxLa) (le_of_lt hLneg) (le_of_lt hPpos)
            exact ⟨r, lt_of_le_of_ne h1 (fun h => hne_sL (h ▸ hr0)),
              lt_of_le_of_ne h2 (fun h => hne_sp (h.symm ▸ hr0)), hr0⟩
          · obtain ⟨r, h1, h2, hr0⟩ := mw_ivt_poly_neg hM p xL a (le_of_lt hxLa) (le_of_lt hLpos) (le_of_lt hPneg)
            exact ⟨r, lt_of_le_of_ne h1 (fun h => hne_sL (h ▸ hr0)),
              lt_of_le_of_ne h2 (fun h => hne_sp (h.symm ▸ hr0)), hr0⟩
          · rw [sign_pos hLpos] at hsxL; rw [sign_pos hPpos] at hpa
            exact absurd (hsxL.symm.trans hpa) hopp.2.2
        obtain ⟨r, hxLr, hra, hr0⟩ := hex_r
        have hlor : lo < (r : WithBot M) := lt_trans hloxL (WithBot.coe_lt_coe.mpr hxLr)
        have hno_left : ∀ x : M, lo < (x : WithBot M) → x < r → p.eval x ≠ 0 := fun x hx hxr h0 =>
          poly_strictMono_or_anti_on_interval hM p lo (a : WithTop M)
            (fun c hc1 hc2 => hderiv c hc1 (WithTop.coe_lt_coe.mp hc2))
            x r hx hxr (WithTop.coe_lt_coe.mpr hra) (h0.trans hr0.symm)
        have hno_mid : ∀ x : M, r < x → x < a → p.eval x ≠ 0 := fun x hrx hxa h0 =>
          poly_strictMono_or_anti_on_interval hM p lo (a : WithTop M)
            (fun c hc1 hc2 => hderiv c hc1 (WithTop.coe_lt_coe.mp hc2))
            r x hlor hrx (WithTop.coe_lt_coe.mpr hxa) (hr0.trans h0.symm)
        -- Sign on `(r, a)` is `sp` (since `p(a)` has nonzero sign `sp` and `p` has no root on `(r, a]`!)
        have hmid_sign : ∀ x : M, r < x → x < a → SignType.sign (p.eval x) = sp := by
          intro x hrx hxa
          have hno_ra : ∀ z : M, (r : WithBot M) < (z : WithBot M) → z ≤ a → p.eval z ≠ 0 := fun z hrz hza => by
            rcases lt_or_eq_of_le hza with hlt | rfl
            · exact hno_mid z (WithBot.coe_lt_coe.mp hrz) hlt
            · exact hne_sp
          -- Compare `x` and `a` via IVT on `[x, a]`
          have hx0 := hno_mid x hrx hxa
          rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;> rcases lt_or_gt_of_ne hne_sp with haneg | hapos
          · rw [sign_neg hxneg, ← hpa, sign_neg haneg]
          · obtain ⟨c, hxc, hca, hc0⟩ := mw_ivt_poly hM p x a (le_of_lt hxa) (le_of_lt hxneg) (le_of_lt hapos)
            exact absurd hc0 (hno_ra c (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le hrx hxc)) hca)
          · obtain ⟨c, hxc, hca, hc0⟩ := mw_ivt_poly_neg hM p x a (le_of_lt hxa) (le_of_lt hxpos) (le_of_lt haneg)
            exact absurd hc0 (hno_ra c (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le hrx hxc)) hca)
          · rw [sign_pos hxpos, ← hpa, sign_pos hapos]
        refine ⟨r, hlor, ?_, ?_, ⟨a, WithBot.coe_lt_coe.mpr hra, ?_, ?_,
          ih (a : WithBot M) sp iv' hopp.2.1 (hright_nonzero hopp.2.1) hrest⟩⟩
        · intro x hx hxr
          ext
          · exact (poly_sign_const_of_no_root hM p lo (r : WithTop M)
              (fun z hzl hzr => hno_left z hzl (WithTop.coe_lt_coe.mp hzr))
              x xL hx (WithTop.coe_lt_coe.mpr hxr) hloxL (WithTop.coe_lt_coe.mpr hxLr)).trans hsxL
          · exact ho x hx (lt_trans hxr hra)
        · ext
          · simp [hr0]
          · exact ho r hlor hra
        · intro x hrx hxa
          ext
          · exact hmid_sign x (WithBot.coe_lt_coe.mp hrx) hxa
          · exact ho x (lt_trans hlor hrx) hxa
        · ext <;> assumption
      · rw [if_neg hopp]
        -- Either `sp = 0` or `sp = sL`: NO root of `p` on `(lo, a)`!
        have hno_left : ∀ x : M, lo < (x : WithBot M) → x < a → p.eval x ≠ 0 := by
          intro x hx hxa h0
          -- Take `x1 ∈ (lo, x)` with `sign(p(x1)) = sL`
          have hex1 : ∃ x1 : M, lo < (x1 : WithBot M) ∧ x1 < x ∧ SignType.sign (p.eval x1) = sL := by
            cases lo with
            | bot =>
                let z := min BL x - 1
                exact ⟨z, WithBot.bot_lt_coe _, by dsimp [z]; linarith [min_le_right BL x],
                  hBL z (WithBot.bot_lt_coe _) (by dsimp [z]; linarith [min_le_left BL x])⟩
            | coe b =>
                have hb1 : b < BL := WithBot.coe_lt_coe.mp hloBL
                have hb2 : b < x := WithBot.coe_lt_coe.mp hx
                let z := (b + min BL x) / 2
                have hmin : b < min BL x := lt_min hb1 hb2
                exact ⟨z, WithBot.coe_lt_coe.mpr (by dsimp [z]; linarith),
                  by dsimp [z]; linarith [min_le_right BL x],
                  hBL z (WithBot.coe_lt_coe.mpr (by dsimp [z]; linarith))
                    (by dsimp [z]; linarith [min_le_left BL x])⟩
          obtain ⟨x1, hlox1, hx1x, hs1⟩ := hex1
          by_cases hsp0 : sp = 0
          · -- `p(a) = 0 = p(x)`, contradicting injectivity on `(lo, a]`? Wait: `mw_rolle_poly` on `[x, a]`!
            have hpa0 : p.eval a = 0 := by
              by_contra hne
              exact (sign_ne_zero_iff _).mpr hne (hpa.trans hsp0)
            obtain ⟨c, hxc, hca, hc0⟩ := mw_rolle_poly hM p x a hxa (h0.trans hpa0.symm)
            exact hderiv c (lt_trans hx (WithBot.coe_lt_coe.mpr hxc)) hca hc0
          · -- `sp = sL ≠ 0`: `p(x1)` and `p(a)` have the same nonzero sign `sL`, while `p(x) = 0`,
            -- contradicting `mw_rolle_poly` on `(lo, a)`!
            have heq_sp : sp = sL := by
              by_contra hne; exact hopp ⟨hsL, hsp0, Ne.symm hne⟩
            have hne1 : p.eval x1 ≠ 0 := (sign_ne_zero_iff _).mp (hs1.symm ▸ hsL)
            have hne2 : p.eval a ≠ 0 := (sign_ne_zero_iff _).mp (hpa.symm ▸ hsp0)
            rcases lt_or_gt_of_ne hne1 with h1neg | h1pos
            · have h2neg : p.eval a < 0 := (sign_eq_neg_iff _).mp (hpa.trans (heq_sp.trans (hs1.symm.trans (sign_neg h1neg))))
              let v := max (p.eval x1) (p.eval a) / 2
              have hv1 : p.eval x1 ≤ v := by dsimp [v]; linarith [le_max_left (p.eval x1) (p.eval a)]
              have hv2 : p.eval a ≤ v := by dsimp [v]; linarith [le_max_right (p.eval x1) (p.eval a)]
              have hv0 : v < 0 := by dsimp [v]; linarith [max_lt h1neg h2neg]
              obtain ⟨c1, hc1l, hc1r, hc1eq⟩ := mw_ivt_poly hM (p - Polynomial.C v) x1 x (le_of_lt hx1x)
                (by simp; linarith) (by simp [h0]; linarith)
              obtain ⟨c2, hc2l, hc2r, hc2eq⟩ := mw_ivt_poly_neg hM (p - Polynomial.C v) x a (le_of_lt hxa)
                (by simp [h0]; linarith) (by simp; linarith)
              simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hc1eq hc2eq
              have hc1_lt : c1 < x := lt_of_le_of_ne hc1r (fun h => by rw [h, h0] at hc1eq; linarith)
              have hc2_gt : x < c2 := lt_of_le_of_ne hc2l (fun h => by rw [← h, h0] at hc2eq; linarith)
              obtain ⟨c, h1c, hc2, hc0⟩ := mw_rolle_poly hM p c1 c2 (lt_trans hc1_lt hc2_gt) (hc1eq.trans hc2eq.symm)
              exact hderiv c (lt_trans (lt_of_lt_of_le hlox1 (WithBot.coe_le_coe.mpr hc1l)) (WithBot.coe_lt_coe.mpr h1c))
                (lt_of_lt_of_le hc2 hc2r) hc0
            · have h2pos : 0 < p.eval a := (sign_eq_pos_iff _).mp (hpa.trans (heq_sp.trans (hs1.symm.trans (sign_pos h1pos))))
              let v := min (p.eval x1) (p.eval a) / 2
              have hv1 : v ≤ p.eval x1 := by dsimp [v]; linarith [min_le_left (p.eval x1) (p.eval a)]
              have hv2 : v ≤ p.eval a := by dsimp [v]; linarith [min_le_right (p.eval x1) (p.eval a)]
              have hv0 : 0 < v := by dsimp [v]; linarith [lt_min h1pos h2pos]
              obtain ⟨c1, hc1l, hc1r, hc1eq⟩ := mw_ivt_poly_neg hM (p - Polynomial.C v) x1 x (le_of_lt hx1x)
                (by simp; linarith) (by simp [h0]; linarith)
              obtain ⟨c2, hc2l, hc2r, hc2eq⟩ := mw_ivt_poly hM (p - Polynomial.C v) x a (le_of_lt hxa)
                (by simp [h0]; linarith) (by simp; linarith)
              simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hc1eq hc2eq
              have hc1_lt : c1 < x := lt_of_le_of_ne hc1r (fun h => by rw [h, h0] at hc1eq; linarith)
              have hc2_gt : x < c2 := lt_of_le_of_ne hc2l (fun h => by rw [← h, h0] at hc2eq; linarith)
              obtain ⟨c, h1c, hc2, hc0⟩ := mw_rolle_poly hM p c1 c2 (lt_trans hc1_lt hc2_gt) (hc1eq.trans hc2eq.symm)
              exact hderiv c (lt_trans (lt_of_lt_of_le hlox1 (WithBot.coe_le_coe.mpr hc1l)) (WithBot.coe_lt_coe.mpr h1c))
                (lt_of_lt_of_le hc2 hc2r) hc0
        -- Now compute `sNext := if sp = 0 then dSign iv' else sp` and prove `p` has sign `sNext` just to the right of `a`!
        let sNext := if sp = 0 then dSign iv' else sp
        have hsNext_ne : sNext ≠ 0 := by
          by_cases hsp0 : sp = 0
          · simp [sNext, hsp0, hd'_ne]
          · simp [sNext, hsp0]
        have hright_next : ∃ B : M, (a : WithBot M) < (B : WithBot M) ∧
            ∀ x : M, (a : WithBot M) < (x : WithBot M) → x < B → SignType.sign (p.eval x) = sNext := by
          by_cases hsp0 : sp = 0
          · simp only [sNext, hsp0, ↓reduceIte]
            have hpa0 : p.eval a = 0 := by
              by_contra hne
              exact (sign_ne_zero_iff _).mpr hne (hpa.trans hsp0)
            refine ⟨aR, WithBot.coe_lt_coe.mpr haaR, fun x hax hxaR => ?_⟩
            have hax' : a < x := WithBot.coe_lt_coe.mp hax
            obtain ⟨c, hac, hcx, hc_eq⟩ := mw_mvt_poly hM p a x hax'
            rw [hpa0, sub_zero] at hc_eq
            have hxa_pos : 0 < x - a := sub_pos.mpr hax'
            have hpx : p.eval x = p.derivative.eval c * (x - a) := by
              rw [hc_eq, div_mul_cancel₀ _ (ne_of_gt hxa_pos)]
            rw [hpx, sign_mul, sign_pos hxa_pos, mul_one]
            exact hderivR c hac (lt_trans hcx hxaR)
          · simp only [sNext, hsp0, ↓reduceIte]
            exact hright_nonzero hsp0
        change KValidFrom (fun x => (SignType.sign (p.eval x), o x))
          (fun x => (SignType.sign (p.eval x), o x)) lo (sL, iv)
          (((sp, pv), (sNext, iv')) :: kInsCells dSign sTop sNext iv' cs)
        refine ⟨a, hloa, ?_, ?_, ih (a : WithBot M) sNext iv' hsNext_ne hright_next hrest⟩
        · intro x hx hxa
          ext
          · exact (poly_sign_const_of_no_root hM p lo (a : WithTop M)
              (fun z hzl hzr => hno_left z hzl (WithTop.coe_lt_coe.mp hzr))
              x xL hx (WithTop.coe_lt_coe.mpr hxa) hloxL (WithTop.coe_lt_coe.mpr hxLa)).trans hsxL
          · exact ho x hx hxa
        · ext <;> assumption

/-! ## Section 3: Pseudo-Remainder and Semantic Cohen–Hörmander over `ModelsMW` -/

/-- One step of pseudo-division of `p` by `q` over a commutative ring `R`. -/
noncomputable def pseudoRemStep {R : Type*} [CommRing R] (p q : Polynomial R) : Polynomial R :=
  Polynomial.C q.leadingCoeff * p -
    Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree) * q

open Classical in
/-- `k` steps of pseudo-division of `p` by `q`, returning `(remainder, exponent)`. -/
noncomputable def pseudoRemAux {R : Type*} [CommRing R] :
    ℕ → Polynomial R → Polynomial R → Polynomial R × ℕ
  | 0, p, _ => (p, 0)
  | k + 1, p, q =>
      if p = 0 ∨ p.natDegree < q.natDegree then (p, 0)
      else
        let res := pseudoRemAux k (pseudoRemStep p q) q
        (res.1, res.2 + 1)

noncomputable def pseudoRem {R : Type*} [CommRing R] (p q : Polynomial R) : Polynomial R :=
  (pseudoRemAux (p.natDegree + 1) p q).1

noncomputable def pseudoRemExp {R : Type*} [CommRing R] (p q : Polynomial R) : ℕ :=
  (pseudoRemAux (p.natDegree + 1) p q).2

lemma pseudoRemStep_deg_lt {R : Type*} [CommRing R] {p q : Polynomial R}
    (hp : p ≠ 0) (hle : q.natDegree ≤ p.natDegree) :
    pseudoRemStep p q = 0 ∨ (pseudoRemStep p q).natDegree < p.natDegree := by
  by_cases h0 : pseudoRemStep p q = 0
  · exact Or.inl h0
  · right
    have hge : ∀ j, p.natDegree ≤ j → (pseudoRemStep p q).coeff j = 0 := by
      intro j hj
      unfold pseudoRemStep
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      by_cases hjeq : j = p.natDegree
      · subst hjeq
        rw [if_pos (Nat.sub_le _ _), Nat.sub_sub_self hle]
        change q.leadingCoeff * p.leadingCoeff - p.leadingCoeff * q.leadingCoeff = 0
        ring
      · have hgt : p.natDegree < j := lt_of_le_of_ne hj (Ne.symm hjeq)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
        split_ifs with hsub
        · have hgtq : q.natDegree < j - (p.natDegree - q.natDegree) := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgtq, mul_zero, sub_self]
        · rw [mul_zero, sub_self]
    by_contra hnot
    push Not at hnot
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 (hge _ hnot)

lemma pseudoRemAux_deg_lt {R : Type*} [CommRing R] (q : Polynomial R) :
    ∀ (k : ℕ) (p : Polynomial R), p.natDegree < k →
      (pseudoRemAux k p q).1 = 0 ∨ (pseudoRemAux k p q).1.natDegree < q.natDegree := by
  intro k
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
      intro p hp
      unfold pseudoRemAux
      split_ifs with hstop
      · rcases hstop with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr hlt
      · push Not at hstop
        rcases pseudoRemStep_deg_lt hstop.1 hstop.2 with h0 | hlt
        · rw [h0]
          cases k with
          | zero => exact Or.inl rfl
          | succ k' => simp [pseudoRemAux]
        · exact ih (pseudoRemStep p q) (by omega)

lemma pseudoRem_deg_lt {R : Type*} [CommRing R] (p q : Polynomial R) :
    pseudoRem p q = 0 ∨ (pseudoRem p q).natDegree < q.natDegree :=
  pseudoRemAux_deg_lt q (p.natDegree + 1) p (Nat.lt_succ_self _)

lemma pseudoRemAux_spec {R : Type*} [CommRing R] (q : Polynomial R) :
    ∀ (k : ℕ) (p : Polynomial R),
      ∃ S : Polynomial R,
        Polynomial.C q.leadingCoeff ^ (pseudoRemAux k p q).2 * p = S * q + (pseudoRemAux k p q).1 := by
  intro k
  induction k with
  | zero => intro p; exact ⟨0, by simp [pseudoRemAux]⟩
  | succ k ih =>
      intro p
      unfold pseudoRemAux
      split_ifs with hstop
      · exact ⟨0, by simp⟩
      · obtain ⟨S, hS⟩ := ih (pseudoRemStep p q)
        refine ⟨S + Polynomial.C q.leadingCoeff ^ (pseudoRemAux k (pseudoRemStep p q) q).2 *
          Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree), ?_⟩
        dsimp only
        rw [pow_succ, mul_assoc, ← sub_add_cancel (Polynomial.C q.leadingCoeff * p)
          (Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree) * q)]
        change Polynomial.C q.leadingCoeff ^ (pseudoRemAux k (pseudoRemStep p q) q).2 *
          (pseudoRemStep p q + Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree) * q) = _
        rw [mul_add, hS]
        ring

lemma pseudoRem_sign_at_root {R K : Type*} [CommRing R] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : R →+* K) (p q : Polynomial R) (x : K)
    (hlc : φ q.leadingCoeff ≠ 0) (hx : (q.map φ).eval x = 0) :
    SignType.sign ((p.map φ).eval x) =
      SignType.sign (((pseudoRem p q).map φ).eval x) *
        SignType.sign (φ q.leadingCoeff) ^ pseudoRemExp p q := by
  obtain ⟨S, hS⟩ := pseudoRemAux_spec q (p.natDegree + 1) p
  have hmap := congr_arg (fun f => (f.map φ).eval x) hS
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    hx, mul_zero, zero_add] at hmap
  have hs := congr_arg SignType.sign hmap
  have hpow_sign : ∀ (c : K) (e : ℕ), SignType.sign (c ^ e) = SignType.sign c ^ e := by
    intro c e; induction e with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ, sign_mul, ihm]
  rw [sign_mul, hpow_sign] at hs
  have hsq : SignType.sign (φ q.leadingCoeff) * SignType.sign (φ q.leadingCoeff) = 1 := by
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · rw [sign_neg hneg]; decide
    · rw [sign_pos hpos]; decide
  have hpow_sq : ∀ e : ℕ, SignType.sign (φ q.leadingCoeff) ^ e * SignType.sign (φ q.leadingCoeff) ^ e = 1 := by
    intro e; induction e with
    | zero => simp
    | succ m ihm =>
        let s := SignType.sign (φ q.leadingCoeff)
        change s ^ (m + 1) * s ^ (m + 1) = 1
        rw [pow_succ]
        calc s ^ m * s * (s ^ m * s)
            = s ^ m * (s * (s ^ m * s)) := mul_assoc _ _ _
          _ = s ^ m * (s * s ^ m * s) := by rw [mul_assoc s (s ^ m) s]
          _ = s ^ m * (s ^ m * s * s) := by rw [mul_comm s (s ^ m)]
          _ = s ^ m * (s ^ m * (s * s)) := by rw [mul_assoc (s ^ m) s s]
          _ = (s ^ m * s ^ m) * (s * s) := (mul_assoc _ _ _).symm
          _ = 1 * 1 := by rw [ihm, hsq]
          _ = 1 := one_mul 1
  dsimp only [pseudoRem, pseudoRemExp]
  calc SignType.sign ((p.map φ).eval x)
      = 1 * SignType.sign ((p.map φ).eval x) := (one_mul _).symm
    _ = (SignType.sign (φ q.leadingCoeff) ^ (pseudoRemAux (p.natDegree + 1) p q).2 *
          SignType.sign (φ q.leadingCoeff) ^ (pseudoRemAux (p.natDegree + 1) p q).2) *
          SignType.sign ((p.map φ).eval x) := by rw [hpow_sq]
    _ = SignType.sign (φ q.leadingCoeff) ^ (pseudoRemAux (p.natDegree + 1) p q).2 *
          (SignType.sign (φ q.leadingCoeff) ^ (pseudoRemAux (p.natDegree + 1) p q).2 *
            SignType.sign ((p.map φ).eval x)) := mul_assoc _ _ _
    _ = SignType.sign (φ q.leadingCoeff) ^ (pseudoRemAux (p.natDegree + 1) p q).2 *
          SignType.sign (((pseudoRemAux (p.natDegree + 1) p q).1.map φ).eval x) := by rw [hs]
    _ = SignType.sign (((pseudoRemAux (p.natDegree + 1) p q).1.map φ).eval x) *
          SignType.sign (φ q.leadingCoeff) ^ (pseudoRemAux (p.natDegree + 1) p q).2 := mul_comm _ _

/-- Max degree of a list of polynomials. -/
noncomputable def listMaxDeg {R : Type*} [CommRing R] : List (Polynomial R) → ℕ
  | [] => 0
  | p :: ps => max p.natDegree (listMaxDeg ps)

lemma le_listMaxDeg {R : Type*} [CommRing R] {F : List (Polynomial R)} {p : Polynomial R}
    (hp : p ∈ F) : p.natDegree ≤ listMaxDeg F := by
  induction F with
  | nil => cases hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

lemma listMaxDeg_le_iff {R : Type*} [CommRing R] {F : List (Polynomial R)} {D : ℕ} :
    listMaxDeg F ≤ D ↔ ∀ p ∈ F, p.natDegree ≤ D := by
  induction F with
  | nil => simp [listMaxDeg]
  | cons q qs ih =>
      simp only [listMaxDeg, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Count of polynomials in `F` with `natDegree = D`. -/
noncomputable def countDegEq {R : Type*} [CommRing R] (D : ℕ) : List (Polynomial R) → ℕ
  | [] => 0
  | p :: ps => (if p.natDegree = D then 1 else 0) + countDegEq D ps

lemma countDegEq_append {R : Type*} [CommRing R] (D : ℕ) (F G : List (Polynomial R)) :
    countDegEq D (F ++ G) = countDegEq D F + countDegEq D G := by
  induction F with
  | nil => simp [countDegEq]
  | cons p ps ih => simp only [List.cons_append, countDegEq, ih]; omega

lemma countDegEq_zero_of_lt {R : Type*} [CommRing R] {D : ℕ} {F : List (Polynomial R)}
    (h : ∀ p ∈ F, p.natDegree < D) : countDegEq D F = 0 := by
  induction F with
  | nil => rfl
  | cons p ps ih =>
      simp only [countDegEq]
      have hp : p.natDegree ≠ D := ne_of_lt (h p List.mem_cons_self)
      rw [if_neg hp, zero_add]
      exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Sum of `natDegree`s of polynomials in `F`. -/
noncomputable def sumDeg {R : Type*} [CommRing R] : List (Polynomial R) → ℕ
  | [] => 0
  | p :: ps => p.natDegree + sumDeg ps

/-- Evaluate a list of univariate polynomials over `MvPolynomial (Fin n) M` at `(x, y)` and take signs. -/
noncomputable def signVec {M K : Type*} [CommRing M] [Field K] [LinearOrder K] [Algebra M K]
    (y : Fin n → K) (F : List (Polynomial (MvPolynomial (Fin n) M))) (x : K) : List SignType :=
  F.map fun p => SignType.sign ((p.map (MvPolynomial.aeval y).toRingHom).eval x)

/-- Replace the `i`-th element of a list `F` with `q`. -/
def listSet {α : Type*} : List α → ℕ → α → List α
  | [], _, _ => []
  | _ :: xs, 0, q => q :: xs
  | x :: xs, i + 1, q => x :: listSet xs i q

lemma length_listSet {α : Type*} (F : List α) (i : ℕ) (q : α) :
    (listSet F i q).length = F.length := by
  induction F generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [listSet, ih]

lemma listMaxDeg_listSet_le {R : Type*} [CommRing R] (F : List (Polynomial R)) (i : ℕ) (q : Polynomial R)
    (hle : ∀ p, F[i]? = some p → q.natDegree ≤ p.natDegree) :
    listMaxDeg (listSet F i q) ≤ listMaxDeg F := by
  induction F generalizing i with
  | nil => simp [listSet, listMaxDeg]
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [listSet, listMaxDeg]
          exact max_le_max_right _ (hle x rfl)
      | succ i =>
          simp only [listSet, listMaxDeg]
          exact max_le_max_left _ (ih i hle)

lemma countDegEq_listSet_le {R : Type*} [CommRing R] (D : ℕ) (F : List (Polynomial R)) (i : ℕ)
    (q : Polynomial R) (hD : listMaxDeg F ≤ D)
    (hle : ∀ p, F[i]? = some p → q.natDegree < p.natDegree) :
    countDegEq D (listSet F i q) ≤ countDegEq D F := by
  induction F generalizing i with
  | nil => simp [listSet, countDegEq]
  | cons x xs ih =>
      simp only [listMaxDeg, max_le_iff] at hD
      cases i with
      | zero =>
          simp only [listSet, countDegEq]
          have hlt := hle x rfl
          split_ifs <;> omega
      | succ i =>
          simp only [listSet, countDegEq]
          have := ih i hD.2 hle
          omega

lemma countDegEq_listSet_lt {R : Type*} [CommRing R] (D : ℕ) (F : List (Polynomial R)) (i : ℕ)
    (p q : Polynomial R) (hget : F[i]? = some p) (hpD : p.natDegree = D) (hlt : q.natDegree < D) :
    countDegEq D (listSet F i q) < countDegEq D F := by
  induction F generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp only [listSet, countDegEq, hpD, ↓reduceIte, if_neg (ne_of_lt hlt)]
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [listSet, countDegEq]
          have := ih i hget
          omega

lemma sumDeg_listSet_lt {R : Type*} [CommRing R] (F : List (Polynomial R)) (i : ℕ)
    (p q : Polynomial R) (hget : F[i]? = some p) (hlt : q.natDegree < p.natDegree) :
    sumDeg (listSet F i q) < sumDeg F := by
  induction F generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp only [listSet, sumDeg]; omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [listSet, sumDeg]
          have := ih i hget
          omega

lemma map_eraseLead_eq_of_lc_zero {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (p : Polynomial R) (h0 : φ p.leadingCoeff = 0) :
    p.eraseLead.map φ = p.map φ := by
  apply Polynomial.ext; intro k
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  by_cases hk : k = p.natDegree
  · subst hk
    simp [Polynomial.eraseLead_coeff, h0]
  · rw [Polynomial.eraseLead_coeff_of_ne k hk]

lemma signVec_listSet_eraseLead {M K : Type*} [CommRing M] [Field K] [LinearOrder K] [Algebra M K]
    (y : Fin n → K) (F : List (Polynomial (MvPolynomial (Fin n) M))) (i : ℕ)
    (p : Polynomial (MvPolynomial (Fin n) M))
    (hget : F[i]? = some p) (h0 : MvPolynomial.aeval y p.leadingCoeff = 0) (x : K) :
    signVec y (listSet F i p.eraseLead) x = signVec y F x := by
  induction F generalizing i with
  | nil => simp at hget
  | cons q qs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp only [listSet, signVec, List.map_cons]
          congr 1
          rw [map_eraseLead_eq_of_lc_zero (MvPolynomial.aeval y).toRingHom q h0]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [listSet, signVec, List.map_cons]
          congr 1
          exact ih i hget

lemma list_split_at_getElem {α : Type*} (F : List α) (i : ℕ) (p : α) (hget : F[i]? = some p) :
    ∃ L R : List α, F = L ++ p :: R ∧ L.length = i := by
  induction F generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact ⟨[], xs, rfl, rfl⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨L, R, hLR, hlen⟩ := ih i hget
          exact ⟨x :: L, R, by simp [hLR], by simp [hlen]⟩

lemma exists_mem_maxDeg {R : Type*} [CommRing R] (F : List (Polynomial R)) (hD : 0 < listMaxDeg F) :
    ∃ i : ℕ, ∃ p : Polynomial R, F[i]? = some p ∧ p.natDegree = listMaxDeg F := by
  induction F with
  | nil => simp [listMaxDeg] at hD
  | cons q qs ih =>
      simp only [listMaxDeg] at hD ⊢
      by_cases hge : listMaxDeg qs ≤ q.natDegree
      · exact ⟨0, q, rfl, (max_eq_left hge).symm⟩
      · have hlt : q.natDegree < listMaxDeg qs := lt_of_not_ge hge
        obtain ⟨i, p, hget, hp⟩ := ih (by omega)
        exact ⟨i + 1, p, hget, hp.trans (max_eq_right (le_of_lt hlt)).symm⟩

/-- Helper for `cohen_hormander_1d`: compute `sign(p)` from a `Q`-sign vector `v` whenever
some entry `k < m` has `v[k] = 0` and `lcSigns[k] ≠ 0`. -/
private def derivePGo (m : ℕ) (lcSigns : List SignType) (premExps : List ℕ) (v : List SignType) :
    ℕ → Option SignType
  | 0 => none
  | k + 1 =>
      if v.getD k 1 = 0 ∧ lcSigns.getD k 0 ≠ 0 then
        some (v.getD (m + k) 0 * (lcSigns.getD k 0) ^ (premExps.getD k 0))
      else derivePGo m lcSigns premExps v k

/-- Helper for `cohen_hormander_1d`: drop all cell points where `derivePGo` returns `none`. -/
private def dropUnusedGo (m : ℕ) (lcSigns : List SignType) (premExps : List ℕ) :
    List (List SignType × List SignType) → List ((SignType × List SignType) × List SignType)
  | [] => []
  | (pv, iv') :: cs =>
      match derivePGo m lcSigns premExps pv m with
      | some sp => ((sp, pv.take m), iv'.take m) :: dropUnusedGo m lcSigns premExps cs
      | none => dropUnusedGo m lcSigns premExps cs

/-- Helper for `mw_rcf_sign_ec`: evaluating `finSuccEquiv` at `(x, y)` matches `aeval (Fin.cons x y)`. -/
private lemma eval_finSuccEquiv_cons {M K : Type*} [CommRing M] [Field K] [Algebra M K]
    {n : ℕ} (x : K) (y : Fin n → K) (q : MvPolynomial (Fin (n + 1)) M) :
    ((MvPolynomial.finSuccEquiv M n q).map (MvPolynomial.aeval y).toRingHom).eval x =
      MvPolynomial.aeval (Fin.cons x y) q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      simp [Polynomial.eval_C]
  | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | mul_X q₁ i ih₁ =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, ih₁]
      congr 1
      cases i using Fin.cases with
      | zero =>
          rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
            MvPolynomial.aeval_X, Fin.cons_zero]
      | succ j =>
          rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
            MvPolynomial.aeval_X, Fin.cons_succ]
          simp [MvPolynomial.aeval_X]

private lemma signType_mul_ne_zero {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a <;> cases b <;> simp_all

/-- Top-level helper for the insertion step of `cohen_hormander_1d`:
given a valid sign table `TQ` for `Q = p' :: F' ++ [prem p p'] ++ F'.map (prem p)` over `K ⊨ mwAxioms`,
inserting `p` and reordering yields a valid sign table `T_final` for `F = L ++ p :: R`. -/
private lemma cohen_hormander_ins_valid {M K : Type*} [ringUnaryLang.Structure M]
    [ringUnaryLang.Structure K] (hM : ModelsMW M) (hK : ModelsMW K) (n D : ℕ)
    (L R : List (letI := mwField hM; Polynomial (MvPolynomial (Fin n) M)))
    (p : letI := mwField hM; Polynomial (MvPolynomial (Fin n) M))
    (a' : Fin n → M) (y : Fin n → K)
    (TQ : KTab (List SignType) (List SignType)) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hK; letI := mwLinearOrder hK
    ∀ [Algebra M K],
    let F := L ++ p :: R
    let F' := L ++ R
    let Q := p.derivative :: (F' ++ (pseudoRem p p.derivative :: F'.map (pseudoRem p)))
    let m := 1 + F'.length
    let lcSigns := SignType.sign (MvPolynomial.aeval a' p.leadingCoeff) ::
      F'.map (fun q => SignType.sign (MvPolynomial.aeval a' q.leadingCoeff))
    let premExps := pseudoRemExp p p.derivative :: F'.map (fun q => pseudoRemExp p q)
    let sTop := SignType.sign (MvPolynomial.aeval a' p.leadingCoeff)
    let sBot := sTop * (-1 : SignType) ^ D
    let dSign : List SignType → SignType := fun v => v.getD 0 0
    let reorder : SignType × List SignType → List SignType := fun ⟨sp, v⟩ =>
      let rest := v.tail
      rest.take L.length ++ sp :: rest.drop L.length
    let T_final : KTab (List SignType) (List SignType) :=
      ⟨reorder (sBot, TQ.first.take m),
        kMapCells reorder reorder (kInsCells dSign sTop sBot (TQ.first.take m)
          (dropUnusedGo m lcSigns premExps TQ.cells))⟩
    p.natDegree = D → 0 < D →
    (∀ q ∈ F, q.natDegree > 0 → MvPolynomial.aeval a' q.leadingCoeff ≠ 0) →
    (∀ q ∈ F, SignType.sign (MvPolynomial.aeval y q.leadingCoeff) =
      SignType.sign (MvPolynomial.aeval a' q.leadingCoeff)) →
    KValid (signVec y Q) (signVec y Q) TQ →
    KValid (signVec y F) (signVec y F) T_final := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hK; letI := mwLinearOrder hK
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hK
  intro instAlg F F' Q m lcSigns premExps sTop sBot dSign reorder T_final
    hp_deg hD_pos hlc_ne_a hylc hTQK
  have hp_mem : p ∈ F := List.mem_append_right _ List.mem_cons_self
  have hp_pos : 0 < p.natDegree := by omega
  have hp_lc_a : MvPolynomial.aeval a' p.leadingCoeff ≠ 0 := hlc_ne_a p hp_mem hp_pos
  have hsTop_ne : sTop ≠ 0 := (sign_ne_zero_iff _).mpr hp_lc_a
  have hpow_ne : ∀ d : ℕ, ((-1 : SignType) ^ d) ≠ 0 := by
    intro d
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; exact signType_mul_ne_zero ih (by decide)
  have hsBot_ne : sBot ≠ 0 := signType_mul_ne_zero hsTop_ne (hpow_ne D)
  have hp'_lt : p.derivative.natDegree < D := by
    rw [← hp_deg]; exact Polynomial.natDegree_derivative_lt (ne_of_gt hp_pos)
  let pK : Polynomial K := p.map (MvPolynomial.aeval y).toRingHom
  have hpK_lc_ne : MvPolynomial.aeval y p.leadingCoeff ≠ 0 := by
    have h := hylc p hp_mem
    intro h0; rw [h0, sign_zero] at h
    exact (sign_ne_zero_iff _).mpr hp_lc_a h.symm
  have hpK_deg : pK.natDegree = D := by
    apply le_antisymm
    · exact le_trans Polynomial.natDegree_map_le (le_of_eq hp_deg)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, ← hp_deg]
      exact hpK_lc_ne
  have hpK_ne : pK ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hpK_deg; omega
  have hpK_lc : pK.leadingCoeff = MvPolynomial.aeval y p.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hpK_deg, ← hp_deg]
    exact Polynomial.coeff_map _ _
  have hpK_deriv : pK.derivative = p.derivative.map (MvPolynomial.aeval y).toRingHom :=
    Polynomial.derivative_map p (MvPolynomial.aeval y).toRingHom
  have hpK_deriv_ne : pK.derivative ≠ 0 := by
    intro h0
    have := Polynomial.derivative_eq_zero.mp h0
    omega
  have hp'_lc_sign : SignType.sign (MvPolynomial.aeval y p.derivative.leadingCoeff) =
      SignType.sign (MvPolynomial.aeval a' p.leadingCoeff) := by
    have hcoeff_top : p.derivative.coeff (D - 1) = (D : MvPolynomial (Fin n) M) * p.leadingCoeff := by
      rw [Polynomial.coeff_derivative, show D - 1 + 1 = D by omega, Polynomial.leadingCoeff, hp_deg]
      have hD1 : ((D - 1 : ℕ) : MvPolynomial (Fin n) M) + 1 = (D : MvPolynomial (Fin n) M) := by
        exact_mod_cast Nat.sub_add_cancel hD_pos
      rw [← hD1]; ring
    have hne' : MvPolynomial.aeval y (p.derivative.coeff (D - 1)) ≠ 0 := by
      rw [hcoeff_top, map_mul, map_natCast]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hpK_lc_ne
    have hne_p : p.derivative.coeff (D - 1) ≠ 0 := fun h0 => hne' (by rw [h0, map_zero])
    have hdeg' : p.derivative.natDegree = D - 1 :=
      le_antisymm (Nat.le_sub_one_of_lt hp'_lt) (Polynomial.le_natDegree_of_ne_zero hne_p)
    have hlc' : p.derivative.leadingCoeff = (D : MvPolynomial (Fin n) M) * p.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg', hcoeff_top]
    rw [hlc', map_mul, map_natCast, sign_mul,
      sign_pos (Nat.cast_pos.mpr hD_pos : (0 : K) < (D : K)), one_mul]
    exact hylc p hp_mem
  have htake_eq : ∀ x : K, (signVec y Q x).take m = signVec y (p.derivative :: F') x := fun x => by
    simp only [signVec, Q, List.map_cons, List.map_append, m]
    rw [Nat.add_comm 1 F'.length, List.take_succ_cons, List.take_left' (List.length_map _)]
  have hderive_ok : ∀ (x : K) (sp : SignType),
      derivePGo m lcSigns premExps (signVec y Q x) m = some sp → SignType.sign (pK.eval x) = sp := by
    intro x sp hder
    have hgo : ∀ k ≤ m, derivePGo m lcSigns premExps (signVec y Q x) k = some sp →
        SignType.sign (pK.eval x) = sp := by
      intro k hk h
      induction k with
      | zero => simp [derivePGo] at h
      | succ j ihj =>
          unfold derivePGo at h
          split_ifs at h with hcond
          · injection h with hsp; subst hsp
            rcases hcond with ⟨hv0, hlc0⟩
            cases j with
            | zero =>
                have hp'0 : (p.derivative.map (MvPolynomial.aeval y).toRingHom).eval x = 0 := by
                  have h0 : SignType.sign ((p.derivative.map (MvPolynomial.aeval y).toRingHom).eval x) = 0 := by
                    simpa [signVec, Q] using hv0
                  by_contra hne; exact (sign_ne_zero_iff _).mpr hne h0
                have hlc_p'_ne : MvPolynomial.aeval y p.derivative.leadingCoeff ≠ 0 := by
                  intro h0; rw [h0, sign_zero] at hp'_lc_sign
                  exact (sign_ne_zero_iff _).mpr hp_lc_a hp'_lc_sign.symm
                have hprem := pseudoRem_sign_at_root (MvPolynomial.aeval y).toRingHom
                  p p.derivative x hlc_p'_ne hp'0
                simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hprem
                rw [hp'_lc_sign] at hprem
                have hget_m : (signVec y Q x).getD m 0 =
                    SignType.sign (((pseudoRem p p.derivative).map (MvPolynomial.aeval y).toRingHom).eval x) := by
                  simp only [signVec, Q, List.map_cons, List.map_append, List.getD_eq_getElem?_getD]
                  change ((SignType.sign ((p.derivative.map (MvPolynomial.aeval y).toRingHom).eval x) ::
                      F'.map (fun r => SignType.sign ((r.map (MvPolynomial.aeval y).toRingHom).eval x))) ++
                      (SignType.sign (((pseudoRem p p.derivative).map (MvPolynomial.aeval y).toRingHom).eval x) ::
                      (F'.map (pseudoRem p)).map (fun r => SignType.sign ((r.map (MvPolynomial.aeval y).toRingHom).eval x))))[m]?.getD 0 = _
                  rw [List.getElem?_append_right (by simp [m])]
                  have hsub : m - (F'.length + 1) = 0 := by dsimp [m]; omega
                  simp [hsub]
                rw [show m + 0 = m from Nat.add_zero m, hget_m]
                change SignType.sign (pK.eval x) = _
                simpa [pK, lcSigns, premExps] using hprem
            | succ j' =>
                have hj'_lt : j' < F'.length := by dsimp [m] at hk; omega
                let q := F'[j']
                have hqF : q ∈ F := by
                  have hqF' : q ∈ L ++ R := List.getElem_mem hj'_lt
                  rcases List.mem_append.mp hqF' with hL | hR
                  · exact List.mem_append_left _ hL
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
                have hq0 : (q.map (MvPolynomial.aeval y).toRingHom).eval x = 0 := by
                  have h0 : SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval x) = 0 := by
                    have hget : (signVec y Q x).getD (j' + 1) 1 =
                        SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval x) := by
                      simp only [signVec, Q, List.map_cons, List.map_append,
                        List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
                      rw [List.getElem?_append_left (by simp [hj'_lt]), List.getElem?_map,
                        List.getElem?_eq_getElem hj'_lt]
                      rfl
                    rwa [hget] at hv0
                  by_contra hne; exact (sign_ne_zero_iff _).mpr hne h0
                have hlc_q_ne : MvPolynomial.aeval y q.leadingCoeff ≠ 0 := by
                  have hget_lc : lcSigns.getD (j' + 1) 0 =
                      SignType.sign (MvPolynomial.aeval a' q.leadingCoeff) := by
                    simp only [lcSigns, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                      List.getElem?_map, List.getElem?_eq_getElem hj'_lt]
                    rfl
                  rw [hget_lc] at hlc0
                  intro h0
                  have h := hylc q hqF
                  rw [h0, sign_zero] at h
                  exact hlc0 h.symm
                have hprem := pseudoRem_sign_at_root (MvPolynomial.aeval y).toRingHom
                  p q x hlc_q_ne hq0
                simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hprem
                rw [hylc q hqF] at hprem
                have hget_m : (signVec y Q x).getD (m + (j' + 1)) 0 =
                    SignType.sign (((pseudoRem p q).map (MvPolynomial.aeval y).toRingHom).eval x) := by
                  simp only [signVec, Q, List.map_cons, List.map_append, List.getD_eq_getElem?_getD]
                  change ((SignType.sign ((p.derivative.map (MvPolynomial.aeval y).toRingHom).eval x) ::
                      F'.map (fun r => SignType.sign ((r.map (MvPolynomial.aeval y).toRingHom).eval x))) ++
                      (SignType.sign (((pseudoRem p p.derivative).map (MvPolynomial.aeval y).toRingHom).eval x) ::
                      (F'.map (pseudoRem p)).map (fun r => SignType.sign ((r.map (MvPolynomial.aeval y).toRingHom).eval x))))[m + (j' + 1)]?.getD 0 = _
                  rw [List.getElem?_append_right (by simp [m]; omega)]
                  have hsub : m + (j' + 1) - (F'.length + 1) = j' + 1 := by dsimp [m]; omega
                  simp only [List.length_cons, List.length_map, hsub, List.getElem?_cons_succ,
                    List.getElem?_map, List.getElem?_eq_getElem hj'_lt]
                  rfl
                have hget_lc : lcSigns.getD (j' + 1) 0 =
                    SignType.sign (MvPolynomial.aeval a' q.leadingCoeff) := by
                  simp only [lcSigns, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                    List.getElem?_map, List.getElem?_eq_getElem hj'_lt]
                  rfl
                have hget_exp : premExps.getD (j' + 1) 0 = pseudoRemExp p q := by
                  simp only [premExps, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                    List.getElem?_map, List.getElem?_eq_getElem hj'_lt]
                  rfl
                rw [hget_m, hget_lc, hget_exp]
                exact hprem
          · exact ihj (by omega) h
    exact hgo m (le_refl m) hder
  have hnone_const : ∀ a : K, derivePGo m lcSigns premExps (signVec y Q a) m = none →
      ∀ q ∈ p.derivative :: F',
        (q.map (MvPolynomial.aeval y).toRingHom).eval a ≠ 0 ∨
          q.map (MvPolynomial.aeval y).toRingHom = 0 := by
    intro a hnone q hq
    have hgo_none : ∀ k ≤ m, derivePGo m lcSigns premExps (signVec y Q a) k = none →
        ∀ j < k, ¬((signVec y Q a).getD j 1 = 0 ∧ lcSigns.getD j 0 ≠ 0) := by
      intro k hk h j hj
      induction k with
      | zero => omega
      | succ r ihr =>
          unfold derivePGo at h
          by_cases hcond : (signVec y Q a).getD r 1 = 0 ∧ lcSigns.getD r 0 ≠ 0
          · rw [if_pos hcond] at h; exact absurd h (Option.some_ne_none _)
          · rw [if_neg hcond] at h
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact ihr (by omega) h hlt
            · exact hcond
    have hall := hgo_none m (le_refl m) hnone
    rcases List.mem_cons.mp hq with rfl | hqF'
    · left
      intro h0
      apply hall 0 (by dsimp [m]; omega)
      refine ⟨by simpa [signVec, Q] using h0, ?_⟩
      change sTop ≠ 0; exact hsTop_ne
    · obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hqF'
      by_cases hlc0 : MvPolynomial.aeval a' F'[j'].leadingCoeff = 0
      · right
        have hqF : F'[j'] ∈ F := by
          rcases List.mem_append.mp (List.getElem_mem hj') with hL | hR
          · exact List.mem_append_left _ hL
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
        have hdeg0 : F'[j'].natDegree = 0 := by
          by_contra hpos
          exact hlc_ne_a F'[j'] hqF (Nat.pos_of_ne_zero hpos) hlc0
        have hylc0 : MvPolynomial.aeval y F'[j'].leadingCoeff = 0 := by
          have h := hylc F'[j'] hqF
          rw [hlc0, sign_zero] at h
          by_contra hne; exact (sign_ne_zero_iff _).mpr hne h
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.map_C]
        have hc0 : F'[j'].coeff 0 = F'[j'].leadingCoeff := by
          rw [Polynomial.leadingCoeff, hdeg0]
        rw [hc0]; change Polynomial.C (MvPolynomial.aeval y F'[j'].leadingCoeff) = 0
        rw [hylc0, map_zero]
      · left
        intro h0
        apply hall (j' + 1) (by dsimp [m]; omega)
        refine ⟨?_, ?_⟩
        · have hget : (signVec y Q a).getD (j' + 1) 1 =
              SignType.sign ((F'[j'].map (MvPolynomial.aeval y).toRingHom).eval a) := by
            simp only [signVec, Q, List.map_cons, List.map_append,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by simp [hj']), List.getElem?_map,
              List.getElem?_eq_getElem hj']
            rfl
          rw [hget, h0, sign_zero]
        · have hget_lc : lcSigns.getD (j' + 1) 0 =
              SignType.sign (MvPolynomial.aeval a' F'[j'].leadingCoeff) := by
            simp only [lcSigns, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
              List.getElem?_map, List.getElem?_eq_getElem hj']
            rfl
          rw [hget_lc]
          exact (sign_ne_zero_iff _).mpr hlc0
  have hdrop : ∀ (cs : List (List SignType × List SignType)) (lo : WithBot K) (iv : List SignType),
      KValidFrom (signVec y Q) (signVec y Q) lo iv cs →
      KValidForIns hK pK (signVec y (p.derivative :: F')) dSign lo (iv.take m)
        (dropUnusedGo m lcSigns premExps cs) := by
    intro cs
    induction cs with
    | nil =>
        intro lo iv hval
        have hd_ne : dSign (iv.take m) ≠ 0 := by
          obtain ⟨B, hB⟩ := poly_sign_atTop pK.derivative hpK_deriv_ne
          have hex_z : ∃ z : K, lo < (z : WithBot K) ∧ B < z := by
            cases lo with
            | bot => exact ⟨B + 1, WithBot.bot_lt_coe _, by linarith⟩
            | coe b => exact ⟨max b B + 1, WithBot.coe_lt_coe.mpr (by linarith [le_max_left b B]),
                by linarith [le_max_right b B]⟩
          obtain ⟨z, hloz, hBz⟩ := hex_z
          have hvz := hval z hloz
          have h0 : dSign (iv.take m) = SignType.sign (pK.derivative.eval z) := by
            rw [← hvz, htake_eq z, hpK_deriv]; simp [dSign, signVec]
          rw [h0, hB z hBz]
          exact (sign_ne_zero_iff _).mpr (Polynomial.leadingCoeff_ne_zero.mpr hpK_deriv_ne)
        unfold KValidForIns; dsimp only [dropUnusedGo]
        refine ⟨hd_ne, fun x hx => ?_, fun x hx => ?_⟩
        · rw [← hval x hx, htake_eq x]
        · have := hval x hx; rw [← this, htake_eq x, hpK_deriv]; simp [dSign, signVec]
    | cons c cs ih =>
        rcases c with ⟨pv, iv'⟩
        intro lo iv ⟨a, hloa, h1, h2, h3⟩
        have hd_ne : dSign (iv.take m) ≠ 0 := by
          have hex_pts : ∃ x : K, lo < (x : WithBot K) ∧ x < a ∧ pK.derivative.eval x ≠ 0 := by
            have hex_b : ∃ b : K, lo < (b : WithBot K) ∧ b < a := by
              cases lo with
              | bot => exact ⟨a - 1, WithBot.bot_lt_coe _, by linarith⟩
              | coe b0 =>
                  have hb0 : b0 < a := WithBot.coe_lt_coe.mp hloa
                  exact ⟨(b0 + a) / 2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
            obtain ⟨b, hlob, hba⟩ := hex_b
            by_contra hall
            push Not at hall
            let d' := pK.derivative.natDegree
            let f : Fin (d' + 1) → K := fun k =>
              b + ((k.1 + 1 : ℕ) : K) * (a - b) / ((d' + 2 : ℕ) : K)
            have hf_inj : Function.Injective f := by
              intro i j hij
              dsimp [f] at hij
              have hden : ((d' + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hba)
              have h1' : ((i.1 + 1 : ℕ) : K) = ((j.1 + 1 : ℕ) : K) := by
                have : ((i.1 + 1 : ℕ) : K) * (a - b) / ((d' + 2 : ℕ) : K) =
                    ((j.1 + 1 : ℕ) : K) * (a - b) / ((d' + 2 : ℕ) : K) := by linarith
                have : ((i.1 + 1 : ℕ) : K) * (a - b) = ((j.1 + 1 : ℕ) : K) * (a - b) :=
                  (div_left_inj' hden).mp this
                exact mul_right_cancel₀ hab_ne this
              have h2' : i.1 + 1 = j.1 + 1 := Nat.cast_injective h1'
              exact Fin.ext (by omega)
            have hf_root : ∀ k : Fin (d' + 1), f k ∈ pK.derivative.roots := fun k => by
              rw [Polynomial.mem_roots hpK_deriv_ne, Polynomial.IsRoot]
              have hpos : (0 : K) < ((d' + 2 : ℕ) : K) := Nat.cast_pos.mpr (by omega)
              have hk1 : (0 : K) < ((k.1 + 1 : ℕ) : K) := Nat.cast_pos.mpr (by omega)
              have hk2 : ((k.1 + 1 : ℕ) : K) < ((d' + 2 : ℕ) : K) := by
                exact_mod_cast (show k.1 + 1 < d' + 2 by omega)
              have hfb : b < f k := by
                dsimp [f]
                have : 0 < ((k.1 + 1 : ℕ) : K) * (a - b) / ((d' + 2 : ℕ) : K) :=
                  div_pos (mul_pos hk1 (sub_pos.mpr hba)) hpos
                linarith
              have hfa : f k < a := by
                dsimp [f]
                have : ((k.1 + 1 : ℕ) : K) * (a - b) / ((d' + 2 : ℕ) : K) < a - b := by
                  rw [div_lt_iff₀ hpos]
                  nlinarith [sub_pos.mpr hba]
                linarith
              exact hall (f k) (lt_trans hlob (WithBot.coe_lt_coe.mpr hfb)) hfa
            have hcard : (Finset.univ.image f).card ≤ pK.derivative.roots.toFinset.card :=
              Finset.card_le_card fun z hz => by
                obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
                exact Multiset.mem_toFinset.mpr (hf_root k)
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
            have hle_roots := le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' pK.derivative)
            omega
          obtain ⟨z, hloz, hza, hz_ne⟩ := hex_pts
          have hvz := h1 z hloz hza
          have h0 : dSign (iv.take m) = SignType.sign (pK.derivative.eval z) := by
            rw [← hvz, htake_eq z, hpK_deriv]; simp [dSign, signVec]
          rw [h0]; exact (sign_ne_zero_iff _).mpr hz_ne
        unfold dropUnusedGo
        cases hder : derivePGo m lcSigns premExps pv m with
        | some sp =>
            unfold KValidForIns
            refine ⟨hd_ne, a, hloa, ?_, ?_, ?_, ?_, ih (a : WithBot K) iv' h3⟩
            · intro x hx hxa; rw [← h1 x hx hxa, htake_eq x]
            · intro x hx hxa
              have := h1 x hx hxa; rw [← this, htake_eq x, hpK_deriv]; simp [dSign, signVec]
            · rw [← h2] at hder; exact hderive_ok a sp hder
            · rw [← h2, htake_eq a]
        | none =>
            rw [← h2] at hder
            have hconst_a := hnone_const a hder
            have htake_eq_iv : iv.take m = pv.take m ∧ iv'.take m = pv.take m := by
              have hlocal : ∀ q ∈ p.derivative :: F',
                  ∃ δ : K, 0 < δ ∧ ∀ x : K, |x - a| < δ →
                    SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval x) =
                    SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval a) := by
                intro q hq
                rcases hconst_a q hq with hne | h0
                · let qK := q.map (MvPolynomial.aeval y).toRingHom
                  obtain ⟨L0, _, hLip⟩ := ev1_lipschitz hK (polyToMv1 qK) (a - 1) (a + 1) (by linarith)
                  let L1 := L0 + 1
                  have hL1 : 0 < L1 := by dsimp [L1]; linarith
                  let δ := min (2⁻¹ : K) (|qK.eval a| / (2 * L1))
                  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by linarith))
                  refine ⟨δ, hδ, fun x hx => ?_⟩
                  have hx_half : |x - a| ≤ 2⁻¹ := le_trans (le_of_lt hx) (min_le_left _ _)
                  have hx_ab := abs_le.mp hx_half
                  have hdiff0 := hLip a x (by linarith) (by linarith) (by linarith) (by linarith) hx_half
                  rw [ev1_polyToMv1, ev1_polyToMv1] at hdiff0
                  have hdiff : |qK.eval x - qK.eval a| ≤ L1 * |x - a| := by
                    dsimp [L1]; nlinarith [abs_nonneg (x - a)]
                  have hlt : |x - a| < |qK.eval a| / (2 * L1) :=
                    lt_of_lt_of_le hx (min_le_right _ _)
                  have hsmall : |qK.eval x - qK.eval a| < |qK.eval a| / 2 := by
                    calc |qK.eval x - qK.eval a| ≤ L1 * |x - a| := hdiff
                      _ < L1 * (|qK.eval a| / (2 * L1)) := mul_lt_mul_of_pos_left hlt hL1
                      _ = |qK.eval a| / 2 := by field_simp
                  rcases lt_or_gt_of_ne hne with hneg | hpos
                  · rw [abs_of_neg hneg] at hsmall
                    have : qK.eval x < 0 := by linarith [(abs_lt.mp hsmall).2]
                    rw [sign_neg this, sign_neg hneg]
                  · rw [abs_of_pos hpos] at hsmall
                    have : 0 < qK.eval x := by linarith [(abs_lt.mp hsmall).1]
                    rw [sign_pos this, sign_pos hpos]
                · exact ⟨1, zero_lt_one, fun x _ => by rw [h0]; simp⟩
              have hmin_list : ∀ ls : List (Polynomial (MvPolynomial (Fin n) M)),
                  (∀ q ∈ ls, ∃ δ : K, 0 < δ ∧ ∀ x : K, |x - a| < δ →
                    SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval x) =
                    SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval a)) →
                  ∃ δ : K, 0 < δ ∧ ∀ q ∈ ls, ∀ x : K, |x - a| < δ →
                    SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval x) =
                    SignType.sign ((q.map (MvPolynomial.aeval y).toRingHom).eval a) := by
                intro ls hls
                induction ls with
                | nil => exact ⟨1, zero_lt_one, fun _ h => by cases h⟩
                | cons q qs ihls =>
                    obtain ⟨δ1, hδ1, h1'⟩ := hls q List.mem_cons_self
                    obtain ⟨δ2, hδ2, h2'⟩ := ihls fun r hr => hls r (List.mem_cons_of_mem _ hr)
                    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr x hx => ?_⟩
                    rcases List.mem_cons.mp hr with rfl | hr'
                    · exact h1' x (lt_of_lt_of_le hx (min_le_left _ _))
                    · exact h2' r hr' x (lt_of_lt_of_le hx (min_le_right _ _))
              obtain ⟨δ, hδ, hδ_ok⟩ := hmin_list (p.derivative :: F') hlocal
              have hex_xL : ∃ xL : K, lo < (xL : WithBot K) ∧ xL < a ∧ |xL - a| < δ := by
                cases lo with
                | bot =>
                    refine ⟨a - δ / 2, WithBot.bot_lt_coe _, by linarith, ?_⟩
                    rw [show a - δ / 2 - a = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
                    linarith
                | coe b =>
                    have hba : b < a := WithBot.coe_lt_coe.mp hloa
                    let ε := min (a - b) δ / 2
                    have hε : 0 < ε := by dsimp [ε]; exact div_pos (lt_min (sub_pos.mpr hba) hδ) (by norm_num)
                    refine ⟨a - ε, WithBot.coe_lt_coe.mpr ?_, by linarith, ?_⟩
                    · dsimp [ε]; linarith [min_le_left (a - b) δ]
                    · rw [show a - ε - a = -ε by ring, abs_neg, abs_of_pos hε]
                      dsimp [ε]; linarith [min_le_right (a - b) δ]
              obtain ⟨xL, hloxL, hxLa, hxLδ⟩ := hex_xL
              have hiv_eq : iv.take m = pv.take m := by
                rw [← h1 xL hloxL hxLa, ← h2, htake_eq xL, htake_eq a]
                exact List.map_congr_left fun q hq => hδ_ok q hq xL hxLδ
              have hex_xR : ∃ xR : K, a < xR ∧ |xR - a| < δ ∧ signVec y Q xR = iv' := by
                cases cs with
                | nil =>
                    refine ⟨a + δ / 2, by linarith, ?_, h3 (a + δ / 2) (WithBot.coe_lt_coe.mpr (by linarith))⟩
                    rw [show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (by linarith)]; linarith
                | cons d ds =>
                    obtain ⟨b, hab, hb1, _⟩ := h3
                    have hab' : a < b := WithBot.coe_lt_coe.mp hab
                    let ε := min (b - a) δ / 2
                    have hε : 0 < ε := by dsimp [ε]; exact div_pos (lt_min (sub_pos.mpr hab') hδ) (by norm_num)
                    refine ⟨a + ε, by linarith, ?_, hb1 (a + ε) (WithBot.coe_lt_coe.mpr (by linarith)) ?_⟩
                    · rw [show a + ε - a = ε by ring, abs_of_pos hε]
                      dsimp [ε]; linarith [min_le_right (b - a) δ]
                    · dsimp [ε]; linarith [min_le_left (b - a) δ]
              obtain ⟨xR, haxR, hxRδ, hxRiv'⟩ := hex_xR
              have hiv'_eq : iv'.take m = pv.take m := by
                rw [← hxRiv', ← h2, htake_eq xR, htake_eq a]
                exact List.map_congr_left fun q hq => hδ_ok q hq xR hxRδ
              exact ⟨hiv_eq, hiv'_eq⟩
            have hih := ih (a : WithBot K) iv' h3
            rw [htake_eq_iv.2, ← htake_eq_iv.1] at hih
            cases hcs' : dropUnusedGo m lcSigns premExps cs with
            | nil =>
                rw [hcs'] at hih
                unfold KValidForIns at hih ⊢
                refine ⟨hd_ne, fun x hx => ?_, fun x hx => ?_⟩
                · rcases lt_trichotomy x a with hlt | rfl | hgt
                  · rw [← h1 x hx hlt, htake_eq x]
                  · rw [← htake_eq x, h2, htake_eq_iv.1]
                  · exact hih.2.1 x (WithBot.coe_lt_coe.mpr hgt)
                · rcases lt_trichotomy x a with hlt | rfl | hgt
                  · have := h1 x hx hlt; rw [← this, htake_eq x, hpK_deriv]; simp [dSign, signVec]
                  · rw [htake_eq_iv.1, ← h2, htake_eq x, hpK_deriv]; simp [dSign, signVec]
                  · exact hih.2.2 x (WithBot.coe_lt_coe.mpr hgt)
            | cons e es =>
                rw [hcs'] at hih
                unfold KValidForIns at hih ⊢
                obtain ⟨_, b, hab, hb1, hb2, hpb, hob, hbrest⟩ := hih
                refine ⟨hd_ne, b, lt_trans hloa hab, ?_, ?_, hpb, hob, hbrest⟩
                · intro x hx hxb
                  rcases lt_trichotomy x a with hlt | rfl | hgt
                  · rw [← h1 x hx hlt, htake_eq x]
                  · rw [← htake_eq x, h2, htake_eq_iv.1]
                  · exact hb1 x (WithBot.coe_lt_coe.mpr hgt) hxb
                · intro x hx hxb
                  rcases lt_trichotomy x a with hlt | rfl | hgt
                  · have := h1 x hx hlt; rw [← this, htake_eq x, hpK_deriv]; simp [dSign, signVec]
                  · rw [htake_eq_iv.1, ← h2, htake_eq x, hpK_deriv]; simp [dSign, signVec]
                  · exact hb2 x (WithBot.coe_lt_coe.mpr hgt) hxb
  have hTopK : ∃ B : K, ∀ x : K, B < x → SignType.sign (pK.eval x) = sTop := by
    obtain ⟨B, hB⟩ := poly_sign_atTop pK hpK_ne
    refine ⟨B, fun x hx => (hB x hx).trans ?_⟩
    rw [hpK_lc]; exact hylc p hp_mem
  have hBotK : ∃ B : K, (⊥ : WithBot K) < (B : WithBot K) ∧
      ∀ x : K, (⊥ : WithBot K) < (x : WithBot K) → x < B → SignType.sign (pK.eval x) = sBot := by
    obtain ⟨B, hB⟩ := poly_sign_atBot pK hpK_ne
    refine ⟨B, WithBot.bot_lt_coe B, fun x _ hx => (hB x hx).trans ?_⟩
    rw [hpK_lc, hpK_deg, hylc p hp_mem]
  have hins := KValidForIns.ins hK pK hpK_ne (signVec y (p.derivative :: F'))
    dSign sTop hsTop_ne hTopK (dropUnusedGo m lcSigns premExps TQ.cells) ⊥ sBot (TQ.first.take m)
    hsBot_ne hBotK (hdrop TQ.cells ⊥ TQ.first hTQK)
  have hreorder : ∀ x : K,
      reorder (SignType.sign (pK.eval x), signVec y (p.derivative :: F') x) = signVec y F x := by
    intro x
    dsimp only [reorder, signVec, F, F']
    rw [List.map_cons, List.tail_cons, List.map_append, List.map_append, List.map_cons,
      List.take_left' (List.length_map _), List.drop_left' (List.length_map _)]
  exact KValidFrom.map hreorder hreorder hins

/-- **Semantic 1D Cohen–Hörmander Theorem over `ModelsMW`**:
For any `M ↪ N` models of `mwAxioms` and any list `F` of univariate polynomials over
`MvPolynomial (Fin n) M`, there is a finite list `H : List (MvPolynomial (Fin n) M)` such that
whenever `a' : Fin n → M` and `b' : Fin n → N` have the exact same signs on `H`, there is a
**common** `KTab (List SignType) (List SignType)` that is valid for `signVec a' F` in `M` AND
valid for `signVec b' F` in `N`! -/
theorem cohen_hormander_1d {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) (n : ℕ) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    letI : Algebra M N := (embRingHom hM hN ι).toAlgebra
    ∀ (D C S : ℕ) (F : List (Polynomial (MvPolynomial (Fin n) M))),
      listMaxDeg F ≤ D → countDegEq D F ≤ C → sumDeg F ≤ S →
      ∃ H : List (MvPolynomial (Fin n) M),
        ∀ (a' : Fin n → M) (b' : Fin n → N),
          (∀ h ∈ H, SignType.sign (MvPolynomial.aeval a' h) = SignType.sign (MvPolynomial.aeval b' h)) →
          ∃ T : KTab (List SignType) (List SignType),
            KValid (signVec a' F) (signVec a' F) T ∧
            KValid (signVec b' F) (signVec b' F) T := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  letI : Algebra M N := (embRingHom hM hN ι).toAlgebra
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ihD =>
      intro C
      induction C using Nat.strong_induction_on with
      | ind C ihC =>
          intro S
          induction S using Nat.strong_induction_on with
          | ind S ihS =>
              intro F hD hC hS
              by_cases hD0 : listMaxDeg F = 0
              · -- Base case: all polynomials in `F` have `natDegree = 0` (constant in `X_0`)!
                refine ⟨F.map (fun p => p.coeff 0), fun a' b' hH => ?_⟩
                let v : List SignType := F.map (fun p => SignType.sign (MvPolynomial.aeval a' (p.coeff 0)))
                have hv_eq : F.map (fun p => SignType.sign (MvPolynomial.aeval b' (p.coeff 0))) = v := by
                  dsimp only [v]
                  refine List.map_congr_left fun p hp => ?_
                  exact (hH (p.coeff 0) (List.mem_map.mpr ⟨p, hp, rfl⟩)).symm
                refine ⟨⟨v, []⟩, ?_, ?_⟩
                · intro x _
                  dsimp only [signVec, v]
                  refine List.map_congr_left fun p hp => ?_
                  have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (hD0 ▸ le_listMaxDeg hp)
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.map_C, Polynomial.eval_C]
                  simp
                · intro x _
                  rw [← hv_eq]
                  dsimp only [signVec]
                  refine List.map_congr_left fun p hp => ?_
                  have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (hD0 ▸ le_listMaxDeg hp)
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.map_C, Polynomial.eval_C]
                  simp
              · -- Inductive step: `listMaxDeg F > 0`!
                have hD_pos : 0 < listMaxDeg F := Nat.pos_of_ne_zero hD0
                -- If `listMaxDeg F < D`, drop directly to `ihD`!
                by_cases hDlt : listMaxDeg F < D
                · exact ihD (listMaxDeg F) hDlt (countDegEq (listMaxDeg F) F) (sumDeg F) F
                    (le_refl _) (le_refl _) (le_refl _)
                · have hDeq : listMaxDeg F = D := le_antisymm hD (not_lt.mp hDlt)
                  -- Step A: For every index `i` with `F[i]? = some q` and `q.natDegree > 0`,
                  -- get `H_erase i` for `listSet F i q.eraseLead`!
                  have hex_erase : ∀ i : Fin F.length,
                      ∃ Hi : List (MvPolynomial (Fin n) M),
                        (F[i.1].natDegree > 0 →
                          ∀ (a' : Fin n → M) (b' : Fin n → N),
                            (∀ h ∈ Hi, SignType.sign (MvPolynomial.aeval a' h) =
                              SignType.sign (MvPolynomial.aeval b' h)) →
                            ∃ T : KTab (List SignType) (List SignType),
                              KValid (signVec a' (listSet F i.1 F[i.1].eraseLead))
                                (signVec a' (listSet F i.1 F[i.1].eraseLead)) T ∧
                              KValid (signVec b' (listSet F i.1 F[i.1].eraseLead))
                                (signVec b' (listSet F i.1 F[i.1].eraseLead)) T) := by
                    intro i
                    by_cases hpos : F[i.1].natDegree > 0
                    · have hget : F[i.1]? = some F[i.1] := List.getElem?_eq_getElem i.2
                      have herase_lt : F[i.1].eraseLead.natDegree < F[i.1].natDegree := by
                        by_cases h0 : F[i.1].eraseLead = 0
                        · rw [h0, Polynomial.natDegree_zero]; exact hpos
                        · by_contra hge
                          push Not at hge
                          have hne := Polynomial.leadingCoeff_ne_zero.mpr h0
                          rcases eq_or_lt_of_le hge with heq | hgt
                          · rw [Polynomial.leadingCoeff, ← heq] at hne
                            simp [Polynomial.eraseLead_coeff] at hne
                          · have h1 : F[i.1].eraseLead.coeff F[i.1].eraseLead.natDegree =
                                F[i.1].coeff F[i.1].eraseLead.natDegree :=
                              Polynomial.eraseLead_coeff_of_ne _ (ne_of_gt hgt)
                            rw [Polynomial.leadingCoeff, h1,
                              Polynomial.coeff_eq_zero_of_natDegree_lt hgt] at hne
                            exact hne rfl
                      have hD' : listMaxDeg (listSet F i.1 F[i.1].eraseLead) ≤ D :=
                        le_trans (listMaxDeg_listSet_le F i.1 _ fun p hp => by
                          rw [hget] at hp; injection hp with hp'; subst hp'; exact le_of_lt herase_lt) hD
                      have hC' : countDegEq D (listSet F i.1 F[i.1].eraseLead) ≤ C :=
                        le_trans (countDegEq_listSet_le D F i.1 _ hD fun p hp => by
                          rw [hget] at hp; injection hp with hp'; subst hp'; exact herase_lt) hC
                      have hS' : sumDeg (listSet F i.1 F[i.1].eraseLead) < S :=
                        lt_of_lt_of_le (sumDeg_listSet_lt F i.1 F[i.1] F[i.1].eraseLead hget herase_lt) hS
                      obtain ⟨Hi, hHi⟩ := ihS (sumDeg (listSet F i.1 F[i.1].eraseLead)) hS'
                        (listSet F i.1 F[i.1].eraseLead) hD' hC' (le_refl _)
                      exact ⟨Hi, fun _ => hHi⟩
                    · exact ⟨[], fun h => absurd h hpos⟩
                  choose Herase hHerase using hex_erase
                  -- Step B: Pick an element `p ∈ F` with `p.natDegree = D ≥ 1`!
                  obtain ⟨i₀, p, hi₀_get, hp_deg⟩ := exists_mem_maxDeg F hD_pos
                  rw [hDeq] at hp_deg
                  obtain ⟨L, R, hFLR, hLlen⟩ := list_split_at_getElem F i₀ p hi₀_get
                  let F' : List (Polynomial (MvPolynomial (Fin n) M)) := L ++ R
                  -- Form `Q := p.derivative :: F' ++ [pseudoRem p p.derivative] ++ F'.map (pseudoRem p)`!
                  let Q : List (Polynomial (MvPolynomial (Fin n) M)) :=
                    p.derivative :: (F' ++ (pseudoRem p p.derivative :: F'.map (pseudoRem p)))
                  have hp_pos : 0 < p.natDegree := by omega
                  have hp'_lt : p.derivative.natDegree < D := by
                    rw [← hp_deg]; exact Polynomial.natDegree_derivative_lt (ne_of_gt hp_pos)
                  have hprem_p'_lt : (pseudoRem p p.derivative).natDegree < D := by
                    rcases pseudoRem_deg_lt p p.derivative with h0 | hlt
                    · rw [h0, Polynomial.natDegree_zero]; omega
                    · exact lt_trans hlt hp'_lt
                  have hprem_F'_lt : ∀ r ∈ F'.map (pseudoRem p), r.natDegree < D := by
                    intro r hr
                    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
                    have hq_le : q.natDegree ≤ D := by
                      have hqF : q ∈ F := by
                        rw [hFLR]
                        rcases List.mem_append.mp hq with hL | hR
                        · exact List.mem_append_left _ hL
                        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
                      exact hDeq ▸ le_listMaxDeg hqF
                    rcases pseudoRem_deg_lt p q with h0 | hlt
                    · rw [h0, Polynomial.natDegree_zero]; omega
                    · exact lt_of_lt_of_le hlt hq_le
                  have hQ_maxDeg : listMaxDeg Q ≤ D := by
                    rw [listMaxDeg_le_iff]
                    intro r hr
                    simp only [Q, List.mem_cons, List.mem_append] at hr
                    rcases hr with rfl | hF' | rfl | hmap
                    · exact le_of_lt hp'_lt
                    · have hrF : r ∈ F := by
                        rw [hFLR]
                        rcases List.mem_append.mp hF' with hL | hR
                        · exact List.mem_append_left _ hL
                        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
                      exact hDeq ▸ le_listMaxDeg hrF
                    · exact le_of_lt hprem_p'_lt
                    · exact le_of_lt (hprem_F'_lt r hmap)
                  have hQ_count : countDegEq D Q < C := by
                    have hF_count : countDegEq D F = countDegEq D F' + 1 := by
                      rw [hFLR, countDegEq_append, countDegEq, if_pos hp_deg, countDegEq_append]
                      omega
                    have hQ_eq : countDegEq D Q = countDegEq D F' := by
                      simp only [Q, countDegEq, countDegEq_append, if_neg (ne_of_lt hp'_lt),
                        if_neg (ne_of_lt hprem_p'_lt), zero_add,
                        countDegEq_zero_of_lt hprem_F'_lt, add_zero]
                    omega
                  obtain ⟨HQ, hHQ⟩ := ihC (countDegEq D Q) hQ_count (sumDeg Q) Q hQ_maxDeg (le_refl _) (le_refl _)
                  -- Combine all test polynomials into `H`!
                  let H : List (MvPolynomial (Fin n) M) :=
                    F.map Polynomial.leadingCoeff ++
                    (List.finRange F.length).flatMap Herase ++
                    HQ
                  refine ⟨H, fun a' b' hH => ?_⟩
                  have hH_lc : ∀ q ∈ F, SignType.sign (MvPolynomial.aeval a' q.leadingCoeff) =
                      SignType.sign (MvPolynomial.aeval b' q.leadingCoeff) := fun q hq =>
                    hH _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
                  have hH_erase : ∀ i : Fin F.length, ∀ h ∈ Herase i,
                      SignType.sign (MvPolynomial.aeval a' h) = SignType.sign (MvPolynomial.aeval b' h) :=
                    fun i h hh => hH h (List.mem_append_left _ (List.mem_append_right _
                      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hh⟩)))
                  have hH_Q : ∀ h ∈ HQ,
                      SignType.sign (MvPolynomial.aeval a' h) = SignType.sign (MvPolynomial.aeval b' h) :=
                    fun h hh => hH h (List.mem_append_right _ hh)
                  -- Case 1: Some `q ∈ F` with `q.natDegree > 0` has `aeval a' q.leadingCoeff = 0`!
                  by_cases hzero : ∃ i : Fin F.length, F[i.1].natDegree > 0 ∧
                      MvPolynomial.aeval a' F[i.1].leadingCoeff = 0
                  · obtain ⟨i, hpos, ha0⟩ := hzero
                    have hb0 : MvPolynomial.aeval b' F[i.1].leadingCoeff = 0 := by
                      have h := hH_lc F[i.1] (List.getElem_mem i.2)
                      rw [ha0, sign_zero] at h
                      by_contra hne
                      exact (sign_ne_zero_iff _).mpr hne h.symm
                    obtain ⟨T, hTM, hTN⟩ := hHerase i hpos a' b' (hH_erase i)
                    have hget : F[i.1]? = some F[i.1] := List.getElem?_eq_getElem i.2
                    have hM_eq : signVec a' (listSet F i.1 F[i.1].eraseLead) = signVec a' F :=
                      funext fun x => signVec_listSet_eraseLead a' F i.1 F[i.1] hget ha0 x
                    have hN_eq : signVec b' (listSet F i.1 F[i.1].eraseLead) = signVec b' F :=
                      funext fun x => signVec_listSet_eraseLead b' F i.1 F[i.1] hget hb0 x
                    rw [hM_eq] at hTM; rw [hN_eq] at hTN
                    exact ⟨T, hTM, hTN⟩
                  · -- Case 2: EVERY `q ∈ F` with `q.natDegree > 0` has `aeval a' q.leadingCoeff ≠ 0`
                    -- (and same nonzero sign in `N`)!
                    push Not at hzero
                    have hlc_ne_a : ∀ q ∈ F, q.natDegree > 0 → MvPolynomial.aeval a' q.leadingCoeff ≠ 0 := by
                      intro q hq hpos
                      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
                      exact hzero ⟨i, hi⟩ hpos
                    have hlc_ne_b : ∀ q ∈ F, q.natDegree > 0 → MvPolynomial.aeval b' q.leadingCoeff ≠ 0 := by
                      intro q hq hpos h0
                      have h := hH_lc q hq
                      rw [h0, sign_zero] at h
                      exact (sign_ne_zero_iff _).mpr (hlc_ne_a q hq hpos) h
                    have hp_mem : p ∈ F := by rw [hFLR]; exact List.mem_append_right _ List.mem_cons_self
                    have hp_lc_a : MvPolynomial.aeval a' p.leadingCoeff ≠ 0 := hlc_ne_a p hp_mem hp_pos
                    have hp_lc_b : MvPolynomial.aeval b' p.leadingCoeff ≠ 0 := hlc_ne_b p hp_mem hp_pos
                    -- Get common sign table `TQ` for `Q` in `M` and `N`!
                    obtain ⟨TQ, hTQM, hTQN⟩ := hHQ a' b' hH_Q
                    have hT_M := cohen_hormander_ins_valid hM hM n D L R p a' a' TQ
                      hp_deg (by omega)
                      (fun q hq hpos => hlc_ne_a q (hFLR ▸ hq) hpos)
                      (fun _ _ => rfl) hTQM
                    have hT_N := cohen_hormander_ins_valid hM hN n D L R p a' b' TQ
                      hp_deg (by omega)
                      (fun q hq hpos => hlc_ne_a q (hFLR ▸ hq) hpos)
                      (fun q hq => (hH_lc q (hFLR ▸ hq)).symm) hTQN
                    rw [← hFLR] at hT_M hT_N
                    exact ⟨_, hT_M, hT_N⟩

/-- **Real Closed Field Existential Completeness (`mw_rcf_sign_ec`)**:
For any embedding `ι : M ↪[ringUnaryLang] N` of models of `mwAxioms`, any `n : ℕ`, any finite list
`F : List (MvPolynomial (Fin n) M)`, and any `b : Fin n → N`, there exists `a : Fin n → M`
realizing the exact same sign vector on `F`! -/
theorem mw_rcf_sign_ec {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    letI : Algebra M N := (embRingHom hM hN ι).toAlgebra
    ∀ (n : ℕ) (F : List (MvPolynomial (Fin n) M)) (b : Fin n → N),
      ∃ a : Fin n → M, ∀ p ∈ F,
        SignType.sign (MvPolynomial.aeval a p) = SignType.sign (MvPolynomial.aeval b p) := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM; haveI := mwIsStrictOrderedRing hN
  letI : Algebra M N := (embRingHom hM hN ι).toAlgebra
  intro n
  induction n with
  | zero =>
      intro F b
      refine ⟨Fin.elim0, fun p _ => ?_⟩
      -- Every `MvPolynomial (Fin 0) M` is a constant `C c`!
      have hp : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
        apply MvPolynomial.ext; intro α
        have hα : α = 0 := by ext i; exact Fin.elim0 i
        subst hα; simp [MvPolynomial.coeff_zero_C, MvPolynomial.constantCoeff_eq]
      rw [hp, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change SignType.sign (MvPolynomial.constantCoeff p) = SignType.sign (ι (MvPolynomial.constantCoeff p))
      let c := MvPolynomial.constantCoeff p
      rcases lt_trichotomy c 0 with hlt | heq | hgt
      · have hlt' : ι c < 0 := by
          have := emb_lt hM hN ι hlt
          rwa [emb_zero hM hN ι] at this
        rw [sign_neg hlt, sign_neg hlt']
      · change SignType.sign c = SignType.sign (ι c)
        rw [heq, emb_zero hM hN ι, sign_zero, sign_zero]
      · have hgt' : 0 < ι c := by
          have := emb_lt hM hN ι hgt
          rwa [emb_zero hM hN ι] at this
        rw [sign_pos hgt, sign_pos hgt']
  | succ n ih =>
      intro F b
      let b0 : N := b 0
      let b' : Fin n → N := fun i => b i.succ
      let Fpoly : List (Polynomial (MvPolynomial (Fin n) M)) :=
        F.map (MvPolynomial.finSuccEquiv M n)
      obtain ⟨H, hH⟩ := cohen_hormander_1d hM hN ι n (listMaxDeg Fpoly)
        (countDegEq (listMaxDeg Fpoly) Fpoly) (sumDeg Fpoly) Fpoly (le_refl _) (le_refl _) (le_refl _)
      obtain ⟨a', ha'⟩ := ih H b'
      obtain ⟨T, hTM, hTN⟩ := hH a' b' ha'
      have hmem : signVec b' Fpoly b0 ∈ T.vals := KValid.mem_vals hTN b0
      obtain ⟨a0, ha0⟩ := KValid.exists_of_mem_vals hTM hmem
      refine ⟨Fin.cons a0 a', fun p hp => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      have hidx_eq := congr_arg (fun ls => ls.getD idx 0) ha0
      have hget_a : (signVec a' Fpoly a0).getD idx 0 = SignType.sign (MvPolynomial.aeval (Fin.cons a0 a') F[idx]) := by
        simp only [signVec, Fpoly, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some, Function.comp_apply]
        rw [eval_finSuccEquiv_cons a0 a' F[idx] ]
      have hget_b : (signVec b' Fpoly b0).getD idx 0 = SignType.sign (MvPolynomial.aeval b F[idx]) := by
        simp only [signVec, Fpoly, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some, Function.comp_apply]
        have hb_eq : Fin.cons b0 b' = b := Fin.cons_self_tail b
        rw [eval_finSuccEquiv_cons b0 b' F[idx], hb_eq]
      rw [← hget_a, ← hget_b]
      exact hidx_eq

/-- **Corollary (`mw_rcf_polySysEC`)**: Every purely polynomial system over `M ⊨ mwAxioms`
with a solution in `N ⊨ mwAxioms` has a solution in `M`! -/
theorem mw_rcf_polySysEC {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
    (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N) {n m : ℕ} :
    letI := mwField hM; letI := mwField hN
    letI : Algebra M N := (embRingHom hM hN ι).toAlgebra
    ∀ (P : Fin m → MvPolynomial (Fin n) M) (b : Fin n → N),
      (∀ k : Fin m, MvPolynomial.aeval b (P k) = 0) →
      ∃ a : Fin n → M, ∀ k : Fin m, MvPolynomial.aeval a (P k) = 0 := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  letI : Algebra M N := (embRingHom hM hN ι).toAlgebra
  intro P b hb
  obtain ⟨a, ha⟩ := mw_rcf_sign_ec hM hN ι n (List.ofFn P) b
  refine ⟨a, fun k => ?_⟩
  have hk := ha (P k) (List.mem_ofFn.mpr ⟨k, rfl⟩)
  rw [hb k, sign_zero] at hk
  by_contra hne
  exact (sign_ne_zero_iff _).mpr hne hk

end RCFExistentialComplete

end FODecide.RealExp
