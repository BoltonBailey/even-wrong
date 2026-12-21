module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Computable Rational Interval Arithmetic & Newton–Kantorovich Box Certificates

This module provides the numerical engine for the Macintyre–Wilkie decision procedure:
1. Computable rational interval arithmetic (`QInterval`) including `exp` via range reduction
   and Taylor series with Lagrange remainder.
2. Computable multivariate exponential polynomials `ExpPoly` (`P(x₁,…,xₙ, e^{x₁},…,e^{xₙ})`)
   with formal exponential partial derivatives `dExp`.
3. Computable Newton–Kantorovich box certificate checker `checkKantorovichBox` with:
   - Unconditional soundness (`checkKantorovichBox_sound`) via Banach's fixed point theorem
     (`ContractingWith.exists_fixedPoint'`).
   - Completeness (`checkKantorovichBox_complete`) for any nonsingular real zero satisfying
     strict polynomial-exponential inequalities.
4. Computable Cantor encoding/decoding for `ExpPoly` and `KantorovichCert`.
-/

namespace FODecide.RealExp

/-! ## Section 1: Computable Rational Interval Arithmetic -/

/-- A closed rational interval `[lo, hi]`. -/
@[ext]
structure QInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QInterval

/-- Membership of a real number in a rational interval. -/
def mem (I : QInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Both endpoints of `I` lie within `ε` of `x`. -/
def within (I : QInterval) (x ε : ℝ) : Prop :=
  |(I.lo : ℝ) - x| ≤ ε ∧ |(I.hi : ℝ) - x| ≤ ε

def point (q : ℚ) : QInterval := ⟨q, q⟩
def ofInt (z : ℤ) : QInterval := ⟨z, z⟩

def add (I J : QInterval) : QInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : QInterval) : QInterval := ⟨-I.hi, -I.lo⟩
def sub (I J : QInterval) : QInterval := I.add J.neg

def mul (I J : QInterval) : QInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def sum : List QInterval → QInterval
  | [] => point 0
  | I :: Is => I.add (sum Is)

def absMax (I : QInterval) : ℚ := max |I.lo| |I.hi|

/-- Repeat squaring `I ↦ I * I` `s` times. -/
def sqPow (I : QInterval) : ℕ → QInterval
  | 0 => I
  | s + 1 => let J := sqPow I s; J.mul J

/-- Exact Taylor partial sum `∑_{k=0}^{K-1} q^k / k!`. -/
def expTaylorSum (q : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => expTaylorSum q k + q ^ k / (Nat.factorial k : ℚ)

/-- Taylor error bound `(K + 1) / (K! * K)` for `|q| ≤ 1`, `K ≥ 1`. -/
def expTaylorErr (K : ℕ) : ℚ :=
  ((K + 1 : ℕ) : ℚ) / ((Nat.factorial K : ℚ) * (K : ℚ))

/-- Enclosure of `exp q` for `|q| ≤ 1` using `K ≥ 1` Taylor terms. -/
def expUnit (q : ℚ) (K : ℕ) : QInterval :=
  let K' := max K 1
  let s := expTaylorSum q K'
  let e := expTaylorErr K'
  ⟨s - e, s + e⟩

/-- Number of halvings `s` such that `|q| / 2^s ≤ 1`. -/
def expScale (q : ℚ) : ℕ :=
  Nat.log2 (q.num.natAbs / q.den) + 1

/-- Enclosure of `exp q` for any rational `q : ℚ` with Taylor order `K`. -/
def expPoint (q : ℚ) (K : ℕ) : QInterval :=
  let s := expScale q
  let u := q / ((2 : ℚ) ^ s)
  sqPow (expUnit u K) s

/-- Combine lower bound of `a` with upper bound of `b`. -/
def expFrom (a b : QInterval) : QInterval := ⟨a.lo, b.hi⟩

/-- Enclosure of `exp` on an interval `I`. -/
def exp (I : QInterval) (K : ℕ) : QInterval :=
  expFrom (expPoint I.lo K) (expPoint I.hi K)

/-! ### Inclusion soundness lemmas -/

lemma mem_point (q : ℚ) : (point q).mem (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma mem_ofInt (z : ℤ) : (ofInt z).mem (z : ℝ) := by
  simp [mem, ofInt]

lemma mem_add {I J : QInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  refine ⟨?_, ?_⟩
  · push_cast [add]; linarith [hx.1, hy.1]
  · push_cast [add]; linarith [hx.2, hy.2]

lemma mem_neg {I : QInterval} {x : ℝ} (hx : I.mem x) :
    I.neg.mem (-x) := by
  refine ⟨?_, ?_⟩
  · push_cast [neg]; linarith [hx.2]
  · push_cast [neg]; linarith [hx.1]

lemma mem_sub {I J : QInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

private lemma mul_between_corners {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlo : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases ha0 : 0 ≤ a
      · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha0
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)
        exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans h2 h1)
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases hb0 : 0 ≤ b
      · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb0
        exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb0)
        exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans h2 h1)
  have hhi : x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    by_cases hy0 : 0 ≤ y
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases hb0 : 0 ≤ b
      · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb0
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb0)
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ a
      · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha0
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
      · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))
  exact ⟨hlo, hhi⟩

lemma mem_mul {I J : QInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  have h := mul_between_corners hx.1 hx.2 hy.1 hy.2
  simp only [mem, mul]
  exact ⟨by push_cast; exact h.1, by push_cast; exact h.2⟩

lemma abs_le_absMax {I : QInterval} {x : ℝ} (hx : I.mem x) :
    |x| ≤ (I.absMax : ℝ) := by
  simp only [absMax, Rat.cast_max, Rat.cast_abs]
  rw [abs_le]
  constructor
  · have : -|(I.lo : ℝ)| ≤ (I.lo : ℝ) := neg_abs_le _
    linarith [hx.1, le_max_left |(I.lo : ℝ)| |(I.hi : ℝ)|]
  · have : (I.hi : ℝ) ≤ |(I.hi : ℝ)| := le_abs_self _
    linarith [hx.2, le_max_right |(I.lo : ℝ)| |(I.hi : ℝ)|]

lemma mem_sqPow {I : QInterval} {x : ℝ} (hx : I.mem x) :
    ∀ s : ℕ, (I.sqPow s).mem (x ^ (2 ^ s))
  | 0 => by simpa [sqPow] using hx
  | s + 1 => by
      have ih := mem_sqPow hx s
      have hmul := mem_mul ih ih
      have hpow : x ^ (2 ^ (s + 1)) = x ^ (2 ^ s) * x ^ (2 ^ s) := by
        rw [pow_succ, mul_two, pow_add]
      rw [hpow]
      exact hmul

lemma expTaylorSum_cast (q : ℚ) :
    ∀ k : ℕ, ((expTaylorSum q k : ℚ) : ℝ) =
      ∑ m ∈ Finset.range k, (q : ℝ) ^ m / (Nat.factorial m : ℝ)
  | 0 => by simp [expTaylorSum]
  | k + 1 => by
      simp only [expTaylorSum, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        Finset.sum_range_succ, expTaylorSum_cast q k]

lemma expUnit_mem {q : ℚ} (hq : |(q : ℝ)| ≤ 1) (K : ℕ) :
    (expUnit q K).mem (Real.exp (q : ℝ)) := by
  set K' := max K 1
  have hK' : 0 < K' := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hb := Real.exp_bound hq hK'
  have hpow : |(q : ℝ)| ^ K' ≤ 1 := pow_le_one₀ (abs_nonneg _) hq
  have herr_nn : 0 ≤ ((K'.succ : ℝ) / ((Nat.factorial K' : ℝ) * (K' : ℝ))) := by positivity
  have hb2 : |Real.exp (q : ℝ) - ∑ m ∈ Finset.range K', (q : ℝ) ^ m / (Nat.factorial m : ℝ)| ≤
      (K'.succ : ℝ) / ((Nat.factorial K' : ℝ) * (K' : ℝ)) := by
    calc _ ≤ |(q : ℝ)| ^ K' * ((K'.succ : ℝ) / ((Nat.factorial K' : ℝ) * (K' : ℝ))) := hb
      _ ≤ 1 * ((K'.succ : ℝ) / ((Nat.factorial K' : ℝ) * (K' : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow herr_nn
      _ = _ := one_mul _
  rw [← expTaylorSum_cast q K', abs_sub_le_iff] at hb2
  have herr_eq : ((expTaylorErr K' : ℚ) : ℝ) =
      (K'.succ : ℝ) / ((Nat.factorial K' : ℝ) * (K' : ℝ)) := by
    simp [expTaylorErr, Nat.succ_eq_add_one]
  refine ⟨?_, ?_⟩
  · simp only [expUnit, Rat.cast_sub, herr_eq]; linarith [hb2.2]
  · simp only [expUnit, Rat.cast_add, herr_eq]; linarith [hb2.1]

lemma abs_div_two_pow_expScale_le_one (q : ℚ) :
    |((q / ((2 : ℚ) ^ expScale q) : ℚ) : ℝ)| ≤ 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ expScale q := by positivity
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos hpow_pos,
    div_le_one hpow_pos]
  have hlt : q.num.natAbs / q.den < 2 ^ expScale q := by
    unfold expScale
    by_cases h0 : q.num.natAbs / q.den = 0
    · rw [h0]; positivity
    · exact Nat.lt_log2_self
  have hle_nat : q.num.natAbs / q.den + 1 ≤ 2 ^ expScale q := hlt
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hq_abs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hq_abs, div_le_iff₀ hden_pos]
  have hdiv : q.num.natAbs < (q.num.natAbs / q.den + 1) * q.den := by
    have := Nat.div_add_mod q.num.natAbs q.den
    have hmod := Nat.mod_lt q.num.natAbs q.pos
    nlinarith
  have hcast : (q.num.natAbs : ℝ) ≤ ((q.num.natAbs / q.den + 1 : ℕ) : ℝ) * (q.den : ℝ) := by
    exact_mod_cast le_of_lt hdiv
  have hcast2 : ((q.num.natAbs / q.den + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ expScale q := by
    exact_mod_cast hle_nat
  nlinarith

lemma expPoint_mem (q : ℚ) (K : ℕ) :
    (expPoint q K).mem (Real.exp (q : ℝ)) := by
  unfold expPoint
  set s := expScale q
  set u : ℚ := q / ((2 : ℚ) ^ s)
  have hu : |(u : ℝ)| ≤ 1 := abs_div_two_pow_expScale_le_one q
  have hunit := expUnit_mem hu K
  have hsq := mem_sqPow hunit s
  have hexp : (Real.exp (u : ℝ)) ^ (2 ^ s) = Real.exp (q : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [u, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ (q : ℝ) (by positivity)
  rw [← hexp]
  exact hsq

lemma expFrom_mem {a b : QInterval} {x y z : ℝ}
    (ha : a.mem x) (hb : b.mem y) (hxz : x ≤ z) (hzy : z ≤ y) :
    (expFrom a b).mem z :=
  ⟨le_trans ha.1 hxz, le_trans hzy hb.2⟩

lemma exp_mem {I : QInterval} {x : ℝ} (hx : I.mem x) (K : ℕ) :
    (I.exp K).mem (Real.exp x) :=
  expFrom_mem (expPoint_mem I.lo K) (expPoint_mem I.hi K)
    (Real.exp_le_exp.mpr hx.1) (Real.exp_le_exp.mpr hx.2)

/-! ### Convergence / `within` lemmas for completeness -/

lemma within_mono {I : QInterval} {x ε₁ ε₂ : ℝ} (h : I.within x ε₁) (hle : ε₁ ≤ ε₂) :
    I.within x ε₂ :=
  ⟨le_trans h.1 hle, le_trans h.2 hle⟩

lemma within_absMax_le {I : QInterval} {x ε : ℝ} (h : I.within x ε) :
    (I.absMax : ℝ) ≤ |x| + ε := by
  simp only [absMax, Rat.cast_max, Rat.cast_abs]
  refine max_le ?_ ?_
  · have := abs_sub_abs_le_abs_sub (I.lo : ℝ) x; linarith [h.1]
  · have := abs_sub_abs_le_abs_sub (I.hi : ℝ) x; linarith [h.2]

lemma within_lo_ge {I : QInterval} {x ε : ℝ} (h : I.within x ε) :
    x - ε ≤ (I.lo : ℝ) := by
  have := (abs_sub_le_iff.mp h.1).2; linarith

lemma within_point {q : ℚ} {x ε : ℝ} (h : |(q : ℝ) - x| ≤ ε) :
    (point q).within x ε := ⟨h, h⟩

lemma within_ofInt (z : ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    (ofInt z).within (z : ℝ) ε := by
  refine ⟨by simp [ofInt, hε], by simp [ofInt, hε]⟩

lemma within_add {I J : QInterval} {x y ε₁ ε₂ : ℝ}
    (hI : I.within x ε₁) (hJ : J.within y ε₂) :
    (I.add J).within (x + y) (ε₁ + ε₂) := by
  refine ⟨?_, ?_⟩
  · simp only [add, Rat.cast_add]
    have heq : (I.lo : ℝ) + (J.lo : ℝ) - (x + y) = ((I.lo : ℝ) - x) + ((J.lo : ℝ) - y) := by ring
    rw [heq]; linarith [abs_add_le ((I.lo : ℝ) - x) ((J.lo : ℝ) - y), hI.1, hJ.1]
  · simp only [add, Rat.cast_add]
    have heq : (I.hi : ℝ) + (J.hi : ℝ) - (x + y) = ((I.hi : ℝ) - x) + ((J.hi : ℝ) - y) := by ring
    rw [heq]; linarith [abs_add_le ((I.hi : ℝ) - x) ((J.hi : ℝ) - y), hI.2, hJ.2]

lemma within_neg {I : QInterval} {x ε : ℝ} (hI : I.within x ε) :
    I.neg.within (-x) ε := by
  refine ⟨?_, ?_⟩
  · simp only [neg, Rat.cast_neg]
    have heq : -(I.hi : ℝ) - -x = -((I.hi : ℝ) - x) := by ring
    rw [heq, abs_neg]; exact hI.2
  · simp only [neg, Rat.cast_neg]
    have heq : -(I.lo : ℝ) - -x = -((I.lo : ℝ) - x) := by ring
    rw [heq, abs_neg]; exact hI.1

lemma within_sub {I J : QInterval} {x y ε₁ ε₂ : ℝ}
    (hI : I.within x ε₁) (hJ : J.within y ε₂) :
    (I.sub J).within (x - y) (ε₁ + ε₂) := by
  rw [sub_eq_add_neg]; exact within_add hI (within_neg hJ)

private lemma abs_mul_sub_mul_le {a b x y ε₁ ε₂ : ℝ}
    (ha : |a - x| ≤ ε₁) (hb : |b - y| ≤ ε₂) :
    |a * b - x * y| ≤ |x| * ε₂ + |y| * ε₁ + ε₁ * ε₂ := by
  have heq : a * b - x * y = x * (b - y) + y * (a - x) + (a - x) * (b - y) := by ring
  rw [heq]
  calc |x * (b - y) + y * (a - x) + (a - x) * (b - y)|
      ≤ |x * (b - y) + y * (a - x)| + |(a - x) * (b - y)| := abs_add_le _ _
    _ ≤ |x * (b - y)| + |y * (a - x)| + |(a - x) * (b - y)| := by
        linarith [abs_add_le (x * (b - y)) (y * (a - x))]
    _ = |x| * |b - y| + |y| * |a - x| + |a - x| * |b - y| := by simp [abs_mul]
    _ ≤ |x| * ε₂ + |y| * ε₁ + ε₁ * ε₂ := by
        have h1 : |x| * |b - y| ≤ |x| * ε₂ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        have h2 : |y| * |a - x| ≤ |y| * ε₁ := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
        have h3 : |a - x| * |b - y| ≤ ε₁ * ε₂ :=
          mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)
        linarith

private lemma abs_min_sub_le {a b c d z E : ℝ}
    (h1 : |a - z| ≤ E) (h2 : |b - z| ≤ E) (h3 : |c - z| ≤ E) (h4 : |d - z| ≤ E) :
    |min (min a b) (min c d) - z| ≤ E := by
  rw [abs_sub_le_iff] at h1 h2 h3 h4 ⊢
  constructor
  · have : min (min a b) (min c d) ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [h1.1]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    simp only [le_min_iff]
    exact ⟨⟨by linarith [h1.2], by linarith [h2.2]⟩, ⟨by linarith [h3.2], by linarith [h4.2]⟩⟩

private lemma abs_max_sub_le {a b c d z E : ℝ}
    (h1 : |a - z| ≤ E) (h2 : |b - z| ≤ E) (h3 : |c - z| ≤ E) (h4 : |d - z| ≤ E) :
    |max (max a b) (max c d) - z| ≤ E := by
  rw [abs_sub_le_iff] at h1 h2 h3 h4 ⊢
  constructor
  · rw [sub_le_iff_le_add]
    simp only [max_le_iff]
    exact ⟨⟨by linarith [h1.1], by linarith [h2.1]⟩, ⟨by linarith [h3.1], by linarith [h4.1]⟩⟩
  · have : a ≤ max (max a b) (max c d) := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith [h1.2]

lemma within_mul {I J : QInterval} {x y ε₁ ε₂ : ℝ}
    (hI : I.within x ε₁) (hJ : J.within y ε₂) :
    (I.mul J).within (x * y) (|x| * ε₂ + |y| * ε₁ + ε₁ * ε₂) := by
  have h1 := abs_mul_sub_mul_le hI.1 hJ.1
  have h2 := abs_mul_sub_mul_le hI.1 hJ.2
  have h3 := abs_mul_sub_mul_le hI.2 hJ.1
  have h4 := abs_mul_sub_mul_le hI.2 hJ.2
  refine ⟨?_, ?_⟩
  · simp only [mul, Rat.cast_min, Rat.cast_mul]; exact abs_min_sub_le h1 h2 h3 h4
  · simp only [mul, Rat.cast_max, Rat.cast_mul]; exact abs_max_sub_le h1 h2 h3 h4

lemma within_sqPow_exists (s : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ η > 0, ∃ δ > 0, ∀ (I : QInterval) (y : ℝ),
      |y| ≤ M → I.within y δ → (I.sqPow s).within (y ^ (2 ^ s)) η := by
  induction s with
  | zero =>
      intro η hη
      exact ⟨η, hη, fun I y _ hI => by simpa [sqPow] using hI⟩
  | succ s ih =>
      intro η hη
      set Ms := M ^ (2 ^ s)
      have hMs : 0 ≤ Ms := pow_nonneg hM _
      set ε := min 1 (η / (2 * Ms + 1))
      have hε : 0 < ε := lt_min one_pos (div_pos hη (by linarith))
      obtain ⟨δ, hδ, hIH⟩ := ih ε hε
      refine ⟨δ, hδ, fun I y hy hI => ?_⟩
      have hJ := hIH I y hy hI
      have hmul := within_mul hJ hJ
      have hpow : y ^ (2 ^ (s + 1)) = y ^ (2 ^ s) * y ^ (2 ^ s) := by
        rw [pow_succ, mul_two, pow_add]
      rw [hpow]
      refine within_mono hmul ?_
      have hy_pow : |y ^ (2 ^ s)| ≤ Ms := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy _
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ η / (2 * Ms + 1) := min_le_right _ _
      have hmul_le : (2 * Ms + 1) * ε ≤ η := by
        have hpos : 0 < 2 * Ms + 1 := by linarith
        calc (2 * Ms + 1) * ε ≤ (2 * Ms + 1) * (η / (2 * Ms + 1)) :=
              mul_le_mul_of_nonneg_left hε2 (le_of_lt hpos)
          _ = η := mul_div_cancel₀ η (ne_of_gt hpos)
      have hsq : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 (le_of_lt hε)
      nlinarith

lemma within_sqPow_le_exists (S : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ η > 0, ∃ δ > 0, ∀ s ≤ S, ∀ (I : QInterval) (y : ℝ),
      |y| ≤ M → I.within y δ → (I.sqPow s).within (y ^ (2 ^ s)) η := by
  induction S with
  | zero =>
      intro η hη
      obtain ⟨δ, hδ, h⟩ := within_sqPow_exists 0 M hM η hη
      exact ⟨δ, hδ, fun s hs => by obtain rfl : s = 0 := Nat.le_zero.mp hs; exact h⟩
  | succ S ih =>
      intro η hη
      obtain ⟨δ₁, hδ₁, h1⟩ := ih η hη
      obtain ⟨δ₂, hδ₂, h2⟩ := within_sqPow_exists (S + 1) M hM η hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs I y hy hI => ?_⟩
      rcases Nat.le_or_eq_of_le_succ hs with hle | rfl
      · exact h1 s hle I y hy (within_mono hI (min_le_left _ _))
      · exact h2 I y hy (within_mono hI (min_le_right _ _))

lemma expTaylorErr_le {K : ℕ} (hK : 1 ≤ K) :
    ((expTaylorErr K : ℚ) : ℝ) ≤ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hfac : (K : ℝ) ≤ (Nat.factorial K : ℝ) := by exact_mod_cast Nat.self_le_factorial K
  have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := lt_of_lt_of_le hKpos hfac
  simp only [expTaylorErr, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  rw [div_le_div_iff₀ (mul_pos hfac_pos hKpos) hKpos]
  have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast (by omega : K + 1 ≤ 2 * K)
  nlinarith

lemma within_expUnit {q : ℚ} (hq : |(q : ℝ)| ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    (expUnit q K).within (Real.exp (q : ℝ)) (4 / (K : ℝ)) := by
  have hmem := expUnit_mem hq K
  have hmem1 : ((expUnit q K).lo : ℝ) ≤ Real.exp (q : ℝ) := hmem.1
  have hmem2 : Real.exp (q : ℝ) ≤ ((expUnit q K).hi : ℝ) := hmem.2
  have hmax : max K 1 = K := max_eq_left hK
  have herr := expTaylorErr_le hK
  have hdiff : ((expUnit q K).hi : ℝ) - ((expUnit q K).lo : ℝ) = 2 * ((expTaylorErr K : ℚ) : ℝ) := by
    simp only [expUnit, hmax, Rat.cast_add, Rat.cast_sub]; ring
  have h4 : 2 * (2 / (K : ℝ)) = 4 / (K : ℝ) := by ring
  refine ⟨?_, ?_⟩
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [abs_sub_le_iff]; constructor <;> linarith

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hb : b = 0
    · omega
    · rw [Nat.le_log2 hb]
      exact le_trans (Nat.log2_self_le ha) h

lemma expScale_le_of_abs_le {q : ℚ} {B : ℝ} (hB : 0 ≤ B) (hq : |(q : ℝ)| ≤ B) :
    expScale q ≤ Nat.log2 (Nat.ceil B) + 1 := by
  unfold expScale
  apply Nat.add_le_add_right
  apply log2_mono
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hq_abs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
    congr 1; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hdiv_le : ((q.num.natAbs / q.den : ℕ) : ℝ) ≤ (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    exact_mod_cast Nat.div_mul_le_self q.num.natAbs q.den
  have hle_B : ((q.num.natAbs / q.den : ℕ) : ℝ) ≤ B := by linarith
  have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  exact_mod_cast le_trans hle_B hceil

lemma within_expPoint_unif (B : ℝ) (hB : 0 ≤ B) :
    ∀ η > 0, ∃ K₀ : ℕ, ∀ (q : ℚ) (K : ℕ),
      |(q : ℝ)| ≤ B → K₀ ≤ K → (expPoint q K).within (Real.exp (q : ℝ)) η := by
  intro η hη
  set S := Nat.log2 (Nat.ceil B) + 1
  obtain ⟨δ, hδ, hsq⟩ := within_sqPow_le_exists S (Real.exp 1) (le_of_lt (Real.exp_pos 1)) η hη
  refine ⟨max 1 (Nat.ceil (4 / δ) + 1), fun q K hq hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK2 : Nat.ceil (4 / δ) + 1 ≤ K := le_trans (le_max_right _ _) hK
  have h4K : 4 / (K : ℝ) ≤ δ := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    rw [div_le_iff₀ hKpos]
    have hc : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have hKge : (Nat.ceil (4 / δ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ K)
    have h4 : 4 / δ ≤ (K : ℝ) := le_trans hc hKge
    rw [div_le_iff₀ hδ] at h4
    linarith
  set s := expScale q
  set u : ℚ := q / ((2 : ℚ) ^ s)
  have hs : s ≤ S := expScale_le_of_abs_le hB hq
  have hu : |(u : ℝ)| ≤ 1 := abs_div_two_pow_expScale_le_one q
  have hunit : (expUnit u K).within (Real.exp (u : ℝ)) δ :=
    within_mono (within_expUnit hu hK1) h4K
  have hyM : |Real.exp (u : ℝ)| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hu)
  have hres := hsq s hs (expUnit u K) (Real.exp (u : ℝ)) hyM hunit
  have hexp : (Real.exp (u : ℝ)) ^ (2 ^ s) = Real.exp (q : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [u, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ (q : ℝ) (by positivity)
  rw [hexp] at hres
  exact hres

lemma expFrom_within {a b : QInterval} {y₁ y₂ x ε₁ ε₂ : ℝ}
    (ha : a.within y₁ ε₁) (hb : b.within y₂ ε₁)
    (h1 : |y₁ - x| ≤ ε₂) (h2 : |y₂ - x| ≤ ε₂) :
    (expFrom a b).within x (ε₁ + ε₂) := by
  simp only [within, expFrom]
  refine ⟨?_, ?_⟩
  · have htri := abs_add_le ((a.lo : ℝ) - y₁) (y₁ - x)
    have heq : (a.lo : ℝ) - x = ((a.lo : ℝ) - y₁) + (y₁ - x) := by ring
    rw [heq]; linarith [ha.1]
  · have htri := abs_add_le ((b.hi : ℝ) - y₂) (y₂ - x)
    have heq : (b.hi : ℝ) - x = ((b.hi : ℝ) - y₂) + (y₂ - x) := by ring
    rw [heq]; linarith [hb.2]

lemma within_exp_exists (x : ℝ) :
    ∀ η > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ (I : QInterval) (K : ℕ),
      I.within x δ → K₀ ≤ K → (I.exp K).within (Real.exp x) η := by
  intro η hη
  have hcont := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := x)) (η / 2) (half_pos hη)
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := hcont
  set δ := min 1 (δ₀ / 2)
  have hδ : 0 < δ := lt_min one_pos (half_pos hδ₀)
  obtain ⟨K₀, hK₀⟩ := within_expPoint_unif (|x| + 1) (by positivity) (η / 2) (half_pos hη)
  refine ⟨δ, hδ, K₀, fun I K hI hK => ?_⟩
  have hlo_lt : dist (I.lo : ℝ) x < δ₀ := by
    rw [Real.dist_eq]
    have : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)
    linarith [hI.1]
  have hhi_lt : dist (I.hi : ℝ) x < δ₀ := by
    rw [Real.dist_eq]
    have : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)
    linarith [hI.2]
  have hlo_abs : |(I.lo : ℝ)| ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub (I.lo : ℝ) x
    have : δ ≤ 1 := min_le_left _ _
    linarith [hI.1]
  have hhi_abs : |(I.hi : ℝ)| ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub (I.hi : ℝ) x
    have : δ ≤ 1 := min_le_left _ _
    linarith [hI.2]
  have hp_lo := hK₀ I.lo K hlo_abs hK
  have hp_hi := hK₀ I.hi K hhi_abs hK
  have he_lo : |Real.exp (I.lo : ℝ) - Real.exp x| ≤ η / 2 :=
    le_of_lt (by simpa [Real.dist_eq] using hδ₀_prop hlo_lt)
  have he_hi : |Real.exp (I.hi : ℝ) - Real.exp x| ≤ η / 2 :=
    le_of_lt (by simpa [Real.dist_eq] using hδ₀_prop hhi_lt)
  have hres := expFrom_within hp_lo hp_hi he_lo he_hi
  simpa [exp, add_halves] using hres

end QInterval

/-! ## Section 2: Computable Multivariate Exponential Polynomials -/

/-- Multivariate exponential polynomial `P(x₀, x₁, …, e^{x₀}, e^{x₁}, …) ∈ ℤ[X, Y]`. -/
inductive ExpPoly : Type
  | const (c : ℤ)
  | varX (i : ℕ)
  | varY (i : ℕ)
  | add (p q : ExpPoly)
  | mul (p q : ExpPoly)
  deriving DecidableEq, Repr

namespace ExpPoly

/-- Formal partial derivative with respect to `X_j`. -/
def dX (j : ℕ) : ExpPoly → ExpPoly
  | .const _ => .const 0
  | .varX i => if i == j then .const 1 else .const 0
  | .varY _ => .const 0
  | .add p q => .add (p.dX j) (q.dX j)
  | .mul p q => .add (.mul (p.dX j) q) (.mul p (q.dX j))

/-- Formal partial derivative with respect to `Y_j`. -/
def dY (j : ℕ) : ExpPoly → ExpPoly
  | .const _ => .const 0
  | .varX _ => .const 0
  | .varY i => if i == j then .const 1 else .const 0
  | .add p q => .add (p.dY j) (q.dY j)
  | .mul p q => .add (.mul (p.dY j) q) (.mul p (q.dY j))

/-- Formal exponential partial derivative `∂/∂x_j (P(x, e^x)) = (∂P/∂X_j + Y_j · ∂P/∂Y_j)(x, e^x)`. -/
def dExp (j : ℕ) (p : ExpPoly) : ExpPoly :=
  .add (p.dX j) (.mul (.varY j) (p.dY j))

/-- Real evaluation `P(x, e^x)`. -/
noncomputable def evalR (x : ℕ → ℝ) : ExpPoly → ℝ
  | .const c => (c : ℝ)
  | .varX i => x i
  | .varY i => Real.exp (x i)
  | .add p q => p.evalR x + q.evalR x
  | .mul p q => p.evalR x * q.evalR x

/-- Computable rational interval evaluation of `P(x, e^x)` on an interval box `bx`. -/
def evalI (K : ℕ) (bx : ℕ → QInterval) : ExpPoly → QInterval
  | .const c => QInterval.ofInt c
  | .varX i => bx i
  | .varY i => (bx i).exp K
  | .add p q => (p.evalI K bx).add (q.evalI K bx)
  | .mul p q => (p.evalI K bx).mul (q.evalI K bx)

lemma evalI_mem {K : ℕ} {bx : ℕ → QInterval} {x : ℕ → ℝ}
    (hbx : ∀ i, (bx i).mem (x i)) :
    ∀ p : ExpPoly, (p.evalI K bx).mem (p.evalR x)
  | .const c => QInterval.mem_ofInt c
  | .varX i => hbx i
  | .varY i => QInterval.exp_mem (hbx i) K
  | .add p q => QInterval.mem_add (evalI_mem hbx p) (evalI_mem hbx q)
  | .mul p q => QInterval.mem_mul (evalI_mem hbx p) (evalI_mem hbx q)

lemma evalI_within (p : ExpPoly) (x : ℕ → ℝ) :
    ∀ η > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ (bx : ℕ → QInterval) (K : ℕ),
      (∀ i, (bx i).within (x i) δ) → K₀ ≤ K → (p.evalI K bx).within (p.evalR x) η := by
  induction p with
  | const c =>
      intro η hη
      exact ⟨1, one_pos, 0, fun _ _ _ _ => QInterval.within_ofInt c (le_of_lt hη)⟩
  | varX i =>
      intro η hη
      exact ⟨η, hη, 0, fun bx _ hbx _ => hbx i⟩
  | varY i =>
      intro η hη
      obtain ⟨δ, hδ, K₀, hK₀⟩ := QInterval.within_exp_exists (x i) η hη
      exact ⟨δ, hδ, K₀, fun bx K hbx hK => hK₀ (bx i) K (hbx i) hK⟩
  | add p q ihp ihq =>
      intro η hη
      obtain ⟨δ₁, hδ₁, K₁, h1⟩ := ihp (η / 2) (half_pos hη)
      obtain ⟨δ₂, hδ₂, K₂, h2⟩ := ihq (η / 2) (half_pos hη)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ K₂, fun bx K hbx hK => ?_⟩
      have hp := h1 bx K (fun i => QInterval.within_mono (hbx i) (min_le_left _ _)) (le_trans (le_max_left _ _) hK)
      have hq := h2 bx K (fun i => QInterval.within_mono (hbx i) (min_le_right _ _)) (le_trans (le_max_right _ _) hK)
      have hadd := QInterval.within_add hp hq
      simpa [evalI, evalR, add_halves] using hadd
  | mul p q ihp ihq =>
      intro η hη
      set M := |p.evalR x| + |q.evalR x| + 1
      have hM : 0 < M := by positivity
      set ε := min 1 (η / M)
      have hε : 0 < ε := lt_min one_pos (div_pos hη hM)
      obtain ⟨δ₁, hδ₁, K₁, h1⟩ := ihp ε hε
      obtain ⟨δ₂, hδ₂, K₂, h2⟩ := ihq ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ K₂, fun bx K hbx hK => ?_⟩
      have hp := h1 bx K (fun i => QInterval.within_mono (hbx i) (min_le_left _ _)) (le_trans (le_max_left _ _) hK)
      have hq := h2 bx K (fun i => QInterval.within_mono (hbx i) (min_le_right _ _)) (le_trans (le_max_right _ _) hK)
      have hmul := QInterval.within_mul hp hq
      refine QInterval.within_mono hmul ?_
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ η / M := min_le_right _ _
      have hMε : M * ε ≤ η := by
        calc M * ε ≤ M * (η / M) := mul_le_mul_of_nonneg_left hε2 (le_of_lt hM)
          _ = η := mul_div_cancel₀ η (ne_of_gt hM)
      have hsq : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 (le_of_lt hε)
      nlinarith

/-- Extend a finite vector `x : Fin n → ℝ` by `0` outside `Fin n`. -/
def extVec {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ :=
  fun i => if h : i < n then x ⟨i, h⟩ else 0

lemma hasDerivAt_evalR_line {n : ℕ} (x v : Fin n → ℝ) (t : ℝ) :
    ∀ p : ExpPoly,
      HasDerivAt (fun s : ℝ => p.evalR (extVec fun j => x j + s * v j))
        (∑ j : Fin n, (p.dExp j.val).evalR (extVec fun k => x k + t * v k) * v j) t
  | .const c => by
      have h0 : (∑ j : Fin n, ((ExpPoly.const c).dExp j.val).evalR
          (extVec fun k => x k + t * v k) * v j) = 0 := by
        simp [dExp, dX, dY, evalR]
      rw [h0]
      exact hasDerivAt_const t (c : ℝ)
  | .varX i => by
      have hsum : (∑ j : Fin n, ((ExpPoly.varX i).dExp j.val).evalR
          (extVec fun k => x k + t * v k) * v j) =
          if h : i < n then v ⟨i, h⟩ else 0 := by
        by_cases hi : i < n
        · rw [dif_pos hi]
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp [dExp, dX, dY, evalR]
          · intro j _ hj
            have hne : (i == j.val) = false := beq_eq_false_iff_ne.mpr (fun h => hj (Fin.ext h.symm))
            simp [dExp, dX, dY, hne, evalR]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dif_neg hi]
          apply Finset.sum_eq_zero
          intro j _
          have hne : (i == j.val) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [dExp, dX, dY, hne, evalR]
      rw [hsum]
      by_cases hi : i < n
      · simp only [evalR, extVec, dif_pos hi]
        simpa using (hasDerivAt_const t (x ⟨i, hi⟩)).fun_add ((hasDerivAt_id t).mul_const (v ⟨i, hi⟩))
      · simp only [evalR, extVec, dif_neg hi]
        exact hasDerivAt_const t (0 : ℝ)
  | .varY i => by
      have hsum : (∑ j : Fin n, ((ExpPoly.varY i).dExp j.val).evalR
          (extVec fun k => x k + t * v k) * v j) =
          if h : i < n then Real.exp (x ⟨i, h⟩ + t * v ⟨i, h⟩) * v ⟨i, h⟩ else 0 := by
        by_cases hi : i < n
        · rw [dif_pos hi]
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp [dExp, dX, dY, evalR, extVec, hi]
          · intro j _ hj
            have hne : (i == j.val) = false := beq_eq_false_iff_ne.mpr (fun h => hj (Fin.ext h.symm))
            simp [dExp, dX, dY, hne, evalR]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dif_neg hi]
          apply Finset.sum_eq_zero
          intro j _
          have hne : (i == j.val) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [dExp, dX, dY, hne, evalR]
      rw [hsum]
      by_cases hi : i < n
      · simp only [evalR, extVec, dif_pos hi]
        have hlin : HasDerivAt (fun s : ℝ => x ⟨i, hi⟩ + s * v ⟨i, hi⟩) (v ⟨i, hi⟩) t := by
          simpa using (hasDerivAt_const t (x ⟨i, hi⟩)).fun_add ((hasDerivAt_id t).mul_const (v ⟨i, hi⟩))
        exact hlin.exp
      · simp only [evalR, extVec, dif_neg hi]
        exact hasDerivAt_const t (Real.exp 0)
  | .add p q => by
      have hp := hasDerivAt_evalR_line x v t p
      have hq := hasDerivAt_evalR_line x v t q
      have hsum : (∑ j : Fin n, ((ExpPoly.add p q).dExp j.val).evalR
          (extVec fun k => x k + t * v k) * v j) =
          (∑ j : Fin n, (p.dExp j.val).evalR (extVec fun k => x k + t * v k) * v j) +
          (∑ j : Fin n, (q.dExp j.val).evalR (extVec fun k => x k + t * v k) * v j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [dExp, dX, dY, evalR]; ring
      rw [hsum]
      exact hp.add hq
  | .mul p q => by
      have hp := hasDerivAt_evalR_line x v t p
      have hq := hasDerivAt_evalR_line x v t q
      have hsum : (∑ j : Fin n, ((ExpPoly.mul p q).dExp j.val).evalR
          (extVec fun k => x k + t * v k) * v j) =
          (∑ j : Fin n, (p.dExp j.val).evalR (extVec fun k => x k + t * v k) * v j) *
            q.evalR (extVec fun k => x k + t * v k) +
          p.evalR (extVec fun k => x k + t * v k) *
            (∑ j : Fin n, (q.dExp j.val).evalR (extVec fun k => x k + t * v k) * v j) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [dExp, dX, dY, evalR]; ring
      rw [hsum]
      exact hp.mul hq

end ExpPoly

/-! ## Section 3: Computable Newton–Kantorovich Box Certificates -/

/-- A computable Newton–Kantorovich box certificate for an exponential system `F(x, e^x) = 0`
    with strict inequalities `G(x, e^x) > 0`. -/
structure KantorovichCert where
  n : ℕ
  eqs : List ExpPoly
  ineqs : List ExpPoly
  center : List ℚ
  radius : ℚ
  invJ : List (List ℚ)
  taylorOrder : ℕ
  deriving DecidableEq, Repr

/-- Exponential Jacobian matrix `J_{k,j}(x) = (D_j F_k)(x, e^x)`. -/
noncomputable def expJacobian (n : ℕ) (eqs : List ExpPoly) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun k j => ((eqs.getD k.val (.const 0)).dExp j.val).evalR (ExpPoly.extVec x)

/-- Interval evaluation of `(A * F(c))_i = ∑_{k < n} A_{i,k} * F_k(c)` at `cBox`. -/
def kantCenterRes (cert : KantorovichCert) (i : ℕ) : QInterval :=
  let cBox : ℕ → QInterval := fun j => QInterval.point (cert.center.getD j 0)
  let row := cert.invJ.getD i []
  QInterval.sum ((List.range cert.n).map fun k =>
    (QInterval.point (row.getD k 0)).mul
      ((cert.eqs.getD k (.const 0)).evalI cert.taylorOrder cBox))

/-- Interval evaluation of `(I - A * J_F(B))_{i,j}` on the box `B(c, r)`. -/
def kantContrEntry (cert : KantorovichCert) (i j : ℕ) : QInterval :=
  let box : ℕ → QInterval := fun l =>
    let cl := cert.center.getD l 0
    ⟨cl - cert.radius, cl + cert.radius⟩
  let row := cert.invJ.getD i []
  let prod := QInterval.sum ((List.range cert.n).map fun k =>
    (QInterval.point (row.getD k 0)).mul
      (((cert.eqs.getD k (.const 0)).dExp j).evalI cert.taylorOrder box))
  (QInterval.point (if i == j then 1 else 0)).sub prod

/-- Row `i` norm bound `∑_{j < n} |(I - A * J_F(B))_{i,j}|`. -/
def kantRowSum (cert : KantorovichCert) (i : ℕ) : ℚ :=
  ((List.range cert.n).map fun j => (kantContrEntry cert i j).absMax).sum

/-- Computable Newton–Kantorovich box certificate checker. -/
def checkKantorovichBox (cert : KantorovichCert) : Bool :=
  let box : ℕ → QInterval := fun l =>
    let cl := cert.center.getD l 0
    ⟨cl - cert.radius, cl + cert.radius⟩
  decide (cert.eqs.length = cert.n) &&
  decide (cert.center.length = cert.n) &&
  decide (cert.invJ.length = cert.n) &&
  cert.invJ.all (fun row => decide (row.length = cert.n)) &&
  decide (0 < cert.radius) &&
  decide (1 ≤ cert.taylorOrder) &&
  (List.range cert.n).all (fun i =>
    decide ((kantCenterRes cert i).absMax ≤ cert.radius / 2)) &&
  (List.range cert.n).all (fun i =>
    decide (kantRowSum cert i ≤ 1 / 2)) &&
  cert.ineqs.all (fun G =>
    decide (0 < (G.evalI cert.taylorOrder box).lo))

/-! ### Helper lemmas for `QInterval.sum` and `List.range` -/

private lemma sum_append (l₁ l₂ : List QInterval) :
    QInterval.sum (l₁ ++ l₂) = (QInterval.sum l₁).add (QInterval.sum l₂) := by
  induction l₁ with
  | nil =>
      simp [QInterval.sum, QInterval.point, QInterval.add]
  | cons a l₁ ih =>
      simp only [List.cons_append, QInterval.sum, ih, QInterval.add]
      ext <;> ring

private lemma mem_sum_range {n : ℕ} (fI : ℕ → QInterval) (fR : ℕ → ℝ)
    (h : ∀ k < n, (fI k).mem (fR k)) :
    (QInterval.sum ((List.range n).map fI)).mem (∑ k : Fin n, fR k.val) := by
  induction n with
  | zero =>
      simpa [QInterval.sum] using QInterval.mem_point 0
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sum_append, Fin.sum_univ_castSucc]
      refine QInterval.mem_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) ?_
      have hlast := h n (Nat.lt_succ_self n)
      simp only [QInterval.sum, QInterval.add, QInterval.point, add_zero]
      exact hlast

private lemma list_sum_range_eq_fin_sum {n : ℕ} (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℝ) = ∑ j : Fin n, (f j.val : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Rat.cast_add, ih, Fin.sum_univ_castSucc]
      rfl

/-! ### Soundness of `checkKantorovichBox` -/

theorem checkKantorovichBox_sound (cert : KantorovichCert)
    (hcheck : checkKantorovichBox cert = true) :
    ∃ x : Fin cert.n → ℝ,
      (∀ i : Fin cert.n, |x i - (cert.center.getD i.val 0 : ℝ)| ≤ (cert.radius : ℝ)) ∧
      (∀ i : Fin cert.n, (cert.eqs.getD i.val (.const 0)).evalR (ExpPoly.extVec x) = 0) ∧
      (∀ G ∈ cert.ineqs, 0 < G.evalR (ExpPoly.extVec x)) := by
  -- Unpack all boolean conditions from `checkKantorovichBox`
  simp only [checkKantorovichBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨heqs_len, hcenter_len⟩, hinvJ_len⟩, hinvJ_rows⟩, hrad_pos⟩, hK_ge1⟩,
    hres⟩, hcontr⟩, hineqs⟩
  set n := cert.n
  set r : ℝ := (cert.radius : ℝ)
  have hr_pos : 0 < r := by simpa [r] using (Rat.cast_lt (K := ℝ)).mpr hrad_pos
  set c : Fin n → ℝ := fun i => (cert.center.getD i.val 0 : ℝ)
  set A : Matrix (Fin n) (Fin n) ℝ := fun i k => ((cert.invJ.getD i.val []).getD k.val 0 : ℝ)
  set F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x k => (cert.eqs.getD k.val (.const 0)).evalR (ExpPoly.extVec x)
  set T : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x i => x i - ∑ k : Fin n, A i k * F x k
  set B : Set (Fin n → ℝ) := Metric.closedBall c r
  -- Step 1: Center residual bound: dist (T c) c ≤ r / 2
  have hTc_dist : dist (T c) c ≤ r / 2 := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    have hdiff : T c i - c i = -(∑ k : Fin n, A i k * F c k) := by simp [T]
    rw [hdiff, abs_neg]
    have hmem : (kantCenterRes cert i.val).mem (∑ k : Fin n, A i k * F c k) := by
      unfold kantCenterRes
      convert mem_sum_range (n := n)
        (fI := fun k => (QInterval.point ((cert.invJ.getD i.val []).getD k 0)).mul
          ((cert.eqs.getD k (.const 0)).evalI cert.taylorOrder
            (fun j => QInterval.point (cert.center.getD j 0))))
        (fR := fun k => ((cert.invJ.getD i.val []).getD k 0 : ℝ) *
          ((cert.eqs.getD k (.const 0)).evalR (ExpPoly.extVec c)))
        (fun k _ => QInterval.mem_mul (QInterval.mem_point _) (ExpPoly.evalI_mem (fun j => by
          by_cases hj : j < n
          · simp only [ExpPoly.extVec, dif_pos hj, c]
            exact QInterval.mem_point _
          · have hget : cert.center.getD j 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            simp only [ExpPoly.extVec, dif_neg hj, hget]
            simpa using QInterval.mem_point 0) _)) using 1
    have habs := QInterval.abs_le_absMax hmem
    have hle : ((kantCenterRes cert i.val).absMax : ℝ) ≤ r / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr (hres i.val i.isLt)
      simpa [r] using this
    linarith
  -- Step 2: Contraction on B: ∀ x y ∈ B, dist (T x) (T y) ≤ (1/2) * dist x y
  have hB_box : ∀ x ∈ B, ∀ l : ℕ,
      (QInterval.mk (cert.center.getD l 0 - cert.radius) (cert.center.getD l 0 + cert.radius)).mem
        (ExpPoly.extVec x l) := by
    intro x hx l
    rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hr_pos)] at hx
    by_cases hl : l < n
    · have hxl := hx ⟨l, hl⟩
      rw [Real.dist_eq, abs_sub_le_iff] at hxl
      simp only [ExpPoly.extVec, dif_pos hl, QInterval.mem, Rat.cast_sub, Rat.cast_add]
      exact ⟨by linarith [hxl.2], by linarith [hxl.1]⟩
    · have hget : cert.center.getD l 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      simp only [ExpPoly.extVec, dif_neg hl, hget, QInterval.mem, zero_sub, zero_add,
        Rat.cast_neg]
      have hr0 : (0 : ℝ) < (cert.radius : ℝ) := hr_pos
      exact ⟨by linarith, by linarith⟩
  have hM_bound : ∀ x ∈ B, ∀ i : Fin n,
      ∑ j : Fin n, |(if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin n, A i k * expJacobian n cert.eqs x k j| ≤ 1 / 2 := by
    intro x hx i
    have hrow : (kantRowSum cert i.val : ℝ) ≤ 1 / 2 := by
      have := hcontr i.val i.isLt
      simpa using (Rat.cast_le (K := ℝ)).mpr this
    have hrow_eq : (kantRowSum cert i.val : ℝ) =
        ∑ j : Fin n, ((kantContrEntry cert i.val j.val).absMax : ℝ) := by
      unfold kantRowSum
      exact list_sum_range_eq_fin_sum _
    rw [hrow_eq] at hrow
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hrow
    refine QInterval.abs_le_absMax ?_
    unfold kantContrEntry
    refine QInterval.mem_sub ?_ ?_
    · by_cases hij : i = j
      · subst hij; simpa using QInterval.mem_point 1
      · have hne : (i.val == j.val) = false := beq_eq_false_iff_ne.mpr (fun h => hij (Fin.ext h))
        simpa [hij, hne] using QInterval.mem_point 0
    · convert mem_sum_range (n := n)
        (fI := fun k => (QInterval.point ((cert.invJ.getD i.val []).getD k 0)).mul
          (((cert.eqs.getD k (.const 0)).dExp j.val).evalI cert.taylorOrder
            (fun l => ⟨cert.center.getD l 0 - cert.radius, cert.center.getD l 0 + cert.radius⟩)))
        (fR := fun k => ((cert.invJ.getD i.val []).getD k 0 : ℝ) *
          (((cert.eqs.getD k (.const 0)).dExp j.val).evalR (ExpPoly.extVec x)))
        (fun k _ => QInterval.mem_mul (QInterval.mem_point _) (ExpPoly.evalI_mem (hB_box x hx) _)) using 1
      rfl
  have hLip : ∀ x ∈ B, ∀ y ∈ B, dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y := by
    intro x hx y hy
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    set v : Fin n → ℝ := fun j => x j - y j
    -- Consider g(t) = T(y + t * v)_i on [0, 1]; g(0) = T y i, g(1) = T x i
    set g : ℝ → ℝ := fun t => T (fun j => y j + t * v j) i
    have hg0 : g 0 = T y i := by simp [g]
    have hg1 : g 1 = T x i := by
      have hfun : (fun j => y j + 1 * v j) = x := funext fun j => by simp [v]
      simp only [g, hfun]
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g
          (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + t * v l) k j) * v j) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => y i + s * v i) (v i) t := by
        simpa using (hasDerivAt_const t (y i)).fun_add ((hasDerivAt_id t).mul_const (v i))
      have h2 : HasDerivAt (fun s : ℝ => ∑ k : Fin n, A i k * F (fun l => y l + s * v l) k)
          (∑ k : Fin n, A i k * (∑ j : Fin n, expJacobian n cert.eqs (fun l => y l + t * v l) k j * v j)) t := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        exact (ExpPoly.hasDerivAt_evalR_line y v t (cert.eqs.getD k.val (.const 0))).const_mul (A i k)
      have hsub := h1.sub h2
      convert hsub using 1
      have hswap : (∑ k : Fin n, A i k *
          (∑ j : Fin n, expJacobian n cert.eqs (fun l => y l + t * v l) k j * v j)) =
          ∑ j : Fin n, (∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + t * v l) k j) * v j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        ring
      rw [hswap]
      have hvi : v i = ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j := by
        simp
      conv_rhs => rw [hvi, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hcont : ContinuousOn g (Set.Icc 0 1) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g t :=
      fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 1) hcont
      (fun t ht => (hdiff t ht).differentiableWithinAt)
    have hξ_mem : (fun l => y l + ξ * v l) ∈ B := by
      have hconv : Convex ℝ B := convex_closedBall c r
      have hcomb : (fun l => y l + ξ * v l) = (1 - ξ) • y + ξ • x := by
        funext l; simp [v]; ring
      rw [hcomb]
      exact hconv hy hx (by linarith [hξ.2]) (le_of_lt hξ.1) (by ring)
    have hderiv_eq : deriv g ξ = ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + ξ * v l) k j) * v j :=
      (hderiv ξ (Set.Ioo_subset_Icc_self hξ)).deriv
    rw [hg1, hg0, sub_zero, div_one, hderiv_eq] at hslope
    rw [← hslope]
    calc |∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + ξ * v l) k j) * v j|
        ≤ ∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + ξ * v l) k j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + ξ * v l) k j)| * |v j| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + ξ * v l) k j)| * dist x y := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (by simpa [v, Real.dist_eq] using dist_le_pi_dist x y j) (abs_nonneg _)
      _ = (∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * expJacobian n cert.eqs (fun l => y l + ξ * v l) k j)|) * dist x y := by
          rw [← Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right (hM_bound _ hξ_mem i) dist_nonneg
  -- Step 3: T maps B into B
  have hMapsTo : Set.MapsTo T B B := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist (T x) c ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) * dist x c + r / 2 := by
          linarith [hLip x hx c (Metric.mem_closedBall_self (le_of_lt hr_pos)), hTc_dist]
      _ ≤ (1 / 2 : ℝ) * r + r / 2 := by linarith
      _ = r := by ring
  -- Step 4: Apply Banach fixed point theorem on B
  have hB_complete : IsComplete B := Metric.isClosed_closedBall.isComplete
  have hContr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (hMapsTo.restrict T B B) :=
    ⟨by show (1 / 2 : ℝ) < 1; norm_num,
     lipschitzWith_iff_dist_le_mul.mpr fun x y => hLip x.1 x.2 y.1 y.2⟩
  have hcB : c ∈ B := Metric.mem_closedBall_self (le_of_lt hr_pos)
  obtain ⟨xstar, hxstar_B, hfix, _, _⟩ :=
    hContr.exists_fixedPoint' hB_complete hMapsTo hcB (edist_ne_top _ _)
  -- Step 5: A is invertible because ‖I - A * J_F(c)‖_∞ ≤ 1/2 < 1
  have hA_inj : Function.Injective (Matrix.mulVec A) := by
    set J := expJacobian n cert.eqs c
    have hAJ_inj : Function.Injective (Matrix.mulVec (A * J)) := by
      change Function.Injective (Matrix.mulVecLin (A * J))
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      have hnorm_pos : 0 < dist w 0 := dist_pos.mpr hw0
      have hle : dist w 0 ≤ (1 / 2 : ℝ) * dist w 0 := by
        rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
        intro i
        have hwi0 : ((A * J).mulVec w) i = 0 := congr_fun hw i
        have hwi : w i = ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin n, A i k * J k j) * w j := by
          have h1 : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * w j) = w i := by simp
          have h2 : (∑ j : Fin n, (∑ k : Fin n, A i k * J k j) * w j) = 0 := by
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hwi0
          have h3 : (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin n, A i k * J k j) * w j) =
              (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * w j) -
              (∑ j : Fin n, (∑ k : Fin n, A i k * J k j) * w j) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
          linarith
        simp only [Real.dist_eq, Pi.zero_apply, sub_zero, hwi]
        calc |∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin n, A i k * J k j) * w j|
            ≤ ∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin n, A i k * J k j)| * |w j| := by
              calc _ ≤ ∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
                    ∑ k : Fin n, A i k * J k j) * w j| := Finset.abs_sum_le_sum_abs _ _
                _ = _ := by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin n, A i k * J k j)| * dist w 0 := by
              apply Finset.sum_le_sum; intro j _
              exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist w 0 j) (abs_nonneg _)
          _ = (∑ j : Fin n, |((if i = j then (1 : ℝ) else 0) -
                ∑ k : Fin n, A i k * J k j)|) * dist w 0 := by rw [← Finset.sum_mul]
          _ ≤ (1 / 2 : ℝ) * dist w 0 :=
              mul_le_mul_of_nonneg_right (hM_bound c hcB i) dist_nonneg
      linarith
    have hunit_AJ : IsUnit (A * J) := Matrix.mulVec_injective_iff_isUnit.mp hAJ_inj
    have hdet_AJ : (A * J).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A * J)).mp hunit_AJ)
    have hdetA : A.det ≠ 0 := by
      rw [Matrix.det_mul] at hdet_AJ
      exact left_ne_zero_of_mul hdet_AJ
    intro u v huv
    have hinv := congr_arg (Matrix.mulVec A⁻¹) huv
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA),
      Matrix.one_mulVec] at hinv
    exact hinv
  -- Step 6: From T(xstar) = xstar, deduce A * F(xstar) = 0, hence F(xstar) = 0
  have hFxstar : F xstar = 0 := by
    apply hA_inj
    funext i
    have hfi : T xstar i = xstar i := congr_fun hfix i
    simp only [T, sub_eq_self] at hfi
    simpa [Matrix.mulVec, dotProduct] using hfi
  -- Step 7: Package xstar and verify box membership, equations, and inequalities
  refine ⟨xstar, ?_, ?_, ?_⟩
  · intro i
    rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hr_pos)] at hxstar_B
    simpa [Real.dist_eq, c] using hxstar_B i
  · intro i
    exact congr_fun hFxstar i
  · intro G hG
    have hpos : (0 : ℝ) < ((G.evalI cert.taylorOrder
        (fun l => ⟨cert.center.getD l 0 - cert.radius, cert.center.getD l 0 + cert.radius⟩)).lo : ℝ) := by
      exact_mod_cast hineqs G hG
    have hmem := ExpPoly.evalI_mem (hB_box xstar hxstar_B) (K := cert.taylorOrder) G
    linarith [hmem.1]

/-! ### Completeness of `checkKantorovichBox` -/

private lemma exists_rat_approx (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, |(q : ℝ) - x| < ε := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

private lemma within_sum_range {n : ℕ} (fI : ℕ → QInterval) (fR : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ k < n, (fI k).within (fR k) ε) :
    (QInterval.sum ((List.range n).map fI)).within (∑ k : Fin n, fR k.val) ((n : ℝ) * ε) := by
  induction n with
  | zero =>
      simp only [List.range_zero, List.map_nil, QInterval.sum, Finset.univ_eq_empty,
        Finset.sum_empty, Nat.cast_zero, zero_mul]
      exact QInterval.within_point (by simp)
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sum_append, Fin.sum_univ_castSucc]
      have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 : (QInterval.sum [fI n]).within (fR n) ε := by
        simpa [QInterval.sum, QInterval.add, QInterval.point] using h n (Nat.lt_succ_self n)
      have hadd := QInterval.within_add h1 h2
      have hmul : (n : ℝ) * ε + ε = ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring
      rwa [hmul] at hadd

private lemma exists_common_evalI_within (ps : List ExpPoly) (x : ℕ → ℝ) :
    ∀ η > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ p ∈ ps, ∀ (bx : ℕ → QInterval) (K : ℕ),
      (∀ i, (bx i).within (x i) δ) → K₀ ≤ K → (p.evalI K bx).within (p.evalR x) η := by
  induction ps with
  | nil =>
      intro η _
      exact ⟨1, one_pos, 0, fun _ hp => nomatch hp⟩
  | cons p ps ih =>
      intro η hη
      obtain ⟨δ₁, hδ₁, K₁, h1⟩ := p.evalI_within x η hη
      obtain ⟨δ₂, hδ₂, K₂, h2⟩ := ih η hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ K₂, fun q hq bx K hbx hK => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h1 bx K (fun i => QInterval.within_mono (hbx i) (min_le_left _ _))
          (le_trans (le_max_left _ _) hK)
      · exact h2 q hq' bx K (fun i => QInterval.within_mono (hbx i) (min_le_right _ _))
          (le_trans (le_max_right _ _) hK)

theorem checkKantorovichBox_complete (n : ℕ) (eqs ineqs : List ExpPoly)
    (heqs_len : eqs.length = n) (a : Fin n → ℝ)
    (hzeros : ∀ i : Fin n, (eqs.getD i.val (.const 0)).evalR (ExpPoly.extVec a) = 0)
    (hdet : (expJacobian n eqs a).det ≠ 0)
    (hineqs : ∀ G ∈ ineqs, 0 < G.evalR (ExpPoly.extVec a)) :
    ∃ cert : KantorovichCert,
      cert.n = n ∧ cert.eqs = eqs ∧ cert.ineqs = ineqs ∧
      checkKantorovichBox cert = true := by
  set J : Matrix (Fin n) (Fin n) ℝ := expJacobian n eqs a
  set Jinv : Matrix (Fin n) (Fin n) ℝ := J⁻¹
  have hJinv_mul : Jinv * J = 1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet)
  -- Step 1: Choose rational matrix Aq approximating Jinv so that ‖I - Aq * J‖_∞ ≤ 1/4
  set M_J : ℝ := (∑ k : Fin n, ∑ j : Fin n, |J k j|) + 1
  have hMJ_pos : 0 < M_J := by
    have : 0 ≤ ∑ k : Fin n, ∑ j : Fin n, |J k j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hAq_exists : ∀ i k : Fin n, ∃ q : ℚ, |(q : ℝ) - Jinv i k| < 1 / (4 * M_J) :=
    fun i k => exists_rat_approx (Jinv i k) (by positivity)
  choose Aq hAq using hAq_exists
  set A : Matrix (Fin n) (Fin n) ℝ := fun i k => (Aq i k : ℝ)
  have hIAJ_bound : ∀ i : Fin n,
      ∑ j : Fin n, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, A i k * J k j| ≤ 1 / 4 := by
    intro i
    have hdiff_eq : ∀ j : Fin n,
        (if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, A i k * J k j =
          ∑ k : Fin n, (Jinv i k - A i k) * J k j := by
      intro j
      have h1 : (if i = j then (1 : ℝ) else 0) = (Jinv * J) i j := by
        rw [hJinv_mul, Matrix.one_apply]
      rw [h1, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    calc ∑ j : Fin n, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, A i k * J k j|
        = ∑ j : Fin n, |∑ k : Fin n, (Jinv i k - A i k) * J k j| := by
            apply Finset.sum_congr rfl; intro j _; rw [hdiff_eq j]
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, |(Jinv i k - A i k) * J k j| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, (1 / (4 * M_J)) * |J k j| := by
            apply Finset.sum_le_sum; intro j _
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hAq i k)) (abs_nonneg _)
      _ = (1 / (4 * M_J)) * (∑ k : Fin n, ∑ j : Fin n, |J k j|) := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ ≤ (1 / (4 * M_J)) * M_J := by
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 4 := by field_simp
  -- Step 2: Uniform approximation of all dExp entries and ineqs on boxes near `a`
  set M_A : ℝ := (∑ i : Fin n, ∑ k : Fin n, |A i k|) + 1
  have hMA_pos : 0 < M_A := by
    have : 0 ≤ ∑ i : Fin n, ∑ k : Fin n, |A i k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set η_jac : ℝ := 1 / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 1) * M_A)
  have hη_jac : 0 < η_jac := by positivity
  -- Collect all dExp polynomials
  let jacPolys : List ExpPoly :=
    (List.range n).flatMap fun k =>
      (List.range n).map fun j => (eqs.getD k (.const 0)).dExp j
  obtain ⟨δ_jac, hδ_jac, K_jac, hjac_within⟩ :=
    exists_common_evalI_within jacPolys (ExpPoly.extVec a) η_jac hη_jac
  -- Collect positivity margin for ineqs
  have hineqs_within : ∃ δ_in > 0, ∃ K_in : ℕ, ∀ G ∈ ineqs, ∀ (bx : ℕ → QInterval) (K : ℕ),
      (∀ i, (bx i).within (ExpPoly.extVec a i) δ_in) → K_in ≤ K →
        0 < ((G.evalI K bx).lo : ℝ) := by
    induction ineqs with
    | nil => exact ⟨1, one_pos, 0, fun _ h => nomatch h⟩
    | cons G Gs ih =>
        have hGpos : 0 < G.evalR (ExpPoly.extVec a) := hineqs G List.mem_cons_self
        obtain ⟨δ₁, hδ₁, K₁, h1⟩ := G.evalI_within (ExpPoly.extVec a) (G.evalR (ExpPoly.extVec a) / 2) (half_pos hGpos)
        obtain ⟨δ₂, hδ₂, K₂, h2⟩ := ih (fun H hH => hineqs H (List.mem_cons_of_mem G hH))
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ K₂, fun H hH bx K hbx hK => ?_⟩
        rcases List.mem_cons.mp hH with rfl | hH'
        · have hw := h1 bx K (fun i => QInterval.within_mono (hbx i) (min_le_left _ _))
            (le_trans (le_max_left _ _) hK)
          have hlo := QInterval.within_lo_ge hw
          linarith
        · exact h2 H hH' bx K (fun i => QInterval.within_mono (hbx i) (min_le_right _ _))
            (le_trans (le_max_right _ _) hK)
  obtain ⟨δ_in, hδ_in, K_in, hin_pos⟩ := hineqs_within
  -- Step 3: Fix rational radius `r > 0` with `2 * r < min δ_jac δ_in`
  set δ_box := min δ_jac δ_in
  have hδ_box : 0 < δ_box := lt_min hδ_jac hδ_in
  obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (show (0 : ℝ) < δ_box / 3 by positivity)
  have hrq_pos : (0 : ℚ) < rq := by exact_mod_cast hrq1
  -- Step 4: Choose rational center `cq` close to `a` and `K` large enough for center residual ≤ rq/2
  set η_res : ℝ := (rq : ℝ) / (2 * ((n : ℝ) + 1) * M_A)
  have hη_res : 0 < η_res := by positivity
  obtain ⟨δ_res, hδ_res, K_res, hres_within⟩ :=
    exists_common_evalI_within eqs (ExpPoly.extVec a) η_res hη_res
  set δ_c := min (rq : ℝ) δ_res
  have hδ_c : 0 < δ_c := lt_min hrq1 hδ_res
  have hcq_exists : ∀ i : Fin n, ∃ q : ℚ, |(q : ℝ) - a i| < δ_c :=
    fun i => exists_rat_approx (a i) hδ_c
  choose cq hcq using hcq_exists
  -- Build the certificate
  set K := max 1 (max K_jac (max K_in K_res))
  let cert : KantorovichCert := {
    n := n
    eqs := eqs
    ineqs := ineqs
    center := List.ofFn cq
    radius := rq
    invJ := List.ofFn fun i => List.ofFn fun k => Aq i k
    taylorOrder := K
  }
  refine ⟨cert, rfl, rfl, rfl, ?_⟩
  -- Verify `checkKantorovichBox cert = true`
  have hcenter_getD : ∀ l : ℕ, cert.center.getD l 0 = if h : l < n then cq ⟨l, h⟩ else 0 := by
    intro l
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : l < n
    · rw [dif_pos hl, List.getElem?_eq_getElem (by simp [cert, hl])]
      simp [cert]
    · rw [dif_neg hl, List.getElem?_eq_none (by simp [cert]; omega)]
      rfl
  have hinvJ_getD : ∀ (i k : Fin n), (cert.invJ.getD i.val []).getD k.val 0 = Aq i k := by
    intro i k
    simp only [cert, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : i.val < (List.ofFn fun i => List.ofFn fun k => Aq i k).length),
      List.getElem_ofFn, Option.getD_some,
      List.getElem?_eq_getElem (by simp : k.val < (List.ofFn fun k => Aq i k).length)]
  have hcBox_within : ∀ l : ℕ, (QInterval.point (cert.center.getD l 0)).within (ExpPoly.extVec a l) δ_res := by
    intro l
    rw [hcenter_getD l]
    by_cases hl : l < n
    · simp only [dif_pos hl, ExpPoly.extVec]
      exact QInterval.within_point (le_trans (le_of_lt (hcq ⟨l, hl⟩)) (min_le_right _ _))
    · simp only [dif_neg hl, ExpPoly.extVec]
      exact QInterval.within_point (by simp; linarith)
  have hbox_within : ∀ l : ℕ,
      (QInterval.mk (cert.center.getD l 0 - rq) (cert.center.getD l 0 + rq)).within
        (ExpPoly.extVec a l) δ_box := by
    intro l
    rw [hcenter_getD l]
    by_cases hl : l < n
    · simp only [dif_pos hl, ExpPoly.extVec, QInterval.within, Rat.cast_sub, Rat.cast_add]
      have hc_le : |(cq ⟨l, hl⟩ : ℝ) - a ⟨l, hl⟩| < (rq : ℝ) :=
        lt_of_lt_of_le (hcq ⟨l, hl⟩) (min_le_left _ _)
      rw [abs_sub_lt_iff] at hc_le
      constructor
      · rw [abs_sub_le_iff]; constructor <;> linarith
      · rw [abs_sub_le_iff]; constructor <;> linarith
    · simp only [dif_neg hl, ExpPoly.extVec, QInterval.within, zero_sub, zero_add,
        Rat.cast_neg, sub_zero, abs_neg, abs_of_pos hrq1]
      exact ⟨by linarith, by linarith⟩
  simp only [checkKantorovichBox, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨heqs_len, by simp [cert]⟩, by simp [cert]⟩, ?_⟩, hrq_pos⟩,
    le_max_left _ _⟩, ?_⟩, ?_⟩, ?_⟩
  · intro row hrow
    simp only [cert, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    simp [cert]
  · -- Center residual bound: (kantCenterRes cert i).absMax ≤ rq / 2
    intro i hi
    have hKres : K_res ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hwithin : (kantCenterRes cert i).within 0 ((rq : ℝ) / 2) := by
      have h0 : (0 : ℝ) = ∑ k : Fin n, A ⟨i, hi⟩ k * (eqs.getD k.val (.const 0)).evalR (ExpPoly.extVec a) := by
        symm; apply Finset.sum_eq_zero; intro k _; rw [hzeros k, mul_zero]
      rw [h0]
      unfold kantCenterRes
      have hsum := within_sum_range (n := n)
        (fI := fun k => (QInterval.point ((cert.invJ.getD i []).getD k 0)).mul
          ((cert.eqs.getD k (.const 0)).evalI cert.taylorOrder (fun j => QInterval.point (cert.center.getD j 0))))
        (fR := fun k => if hk : k < n then A ⟨i, hi⟩ ⟨k, hk⟩ * (eqs.getD k (.const 0)).evalR (ExpPoly.extVec a) else 0)
        (ε := M_A * η_res) (by positivity) (fun k hk => ?_)
      · convert QInterval.within_mono hsum ?_ using 1
        · apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
        · have hle : (n : ℝ) * (M_A * η_res) ≤ ((n : ℝ) + 1) * (M_A * η_res) := by nlinarith
          have heq : ((n : ℝ) + 1) * (M_A * η_res) = (rq : ℝ) / 2 := by
            simp only [η_res]; field_simp
          linarith
      · simp only [dif_pos hk]
        have hget_mem : eqs.getD k (.const 0) ∈ eqs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        have hFk := hres_within (eqs.getD k (.const 0)) hget_mem
          (fun j => QInterval.point (cert.center.getD j 0)) K hcBox_within hKres
        have hAk : (QInterval.point ((cert.invJ.getD i []).getD k 0)).within (A ⟨i, hi⟩ ⟨k, hk⟩) 0 := by
          rw [hinvJ_getD ⟨i, hi⟩ ⟨k, hk⟩]
          exact QInterval.within_point (by simp [A])
        have hmul := QInterval.within_mul hAk hFk
        refine QInterval.within_mono hmul ?_
        have hA_le : |A ⟨i, hi⟩ ⟨k, hk⟩| ≤ M_A := by
          have h1 : |A ⟨i, hi⟩ ⟨k, hk⟩| ≤ ∑ k' : Fin n, |A ⟨i, hi⟩ k'| :=
            Finset.single_le_sum (f := fun k' => |A ⟨i, hi⟩ k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
          have h2 : ∑ k' : Fin n, |A ⟨i, hi⟩ k'| ≤ ∑ i' : Fin n, ∑ k' : Fin n, |A i' k'| :=
            Finset.single_le_sum (f := fun i' => ∑ k' : Fin n, |A i' k'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hA_le (le_of_lt hη_res)]
    have habs := QInterval.within_absMax_le hwithin
    simp only [abs_zero, zero_add] at habs
    exact_mod_cast habs
  · -- Contraction row sum bound: kantRowSum cert i ≤ 1 / 2
    intro i hi
    have hKjac : K_jac ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hrow_eq : (kantRowSum cert i : ℝ) =
        ∑ j : Fin n, ((kantContrEntry cert i j.val).absMax : ℝ) := by
      unfold kantRowSum; exact list_sum_range_eq_fin_sum _
    suffices hR : (kantRowSum cert i : ℝ) ≤ 1 / 2 by
      have hR' : (kantRowSum cert i : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by simpa using hR
      exact (Rat.cast_le (K := ℝ)).mp hR'
    rw [hrow_eq]
    have hentry : ∀ j : Fin n,
        ((kantContrEntry cert i j.val).absMax : ℝ) ≤
          |(if (⟨i, hi⟩ : Fin n) = j then (1 : ℝ) else 0) - ∑ k : Fin n, A ⟨i, hi⟩ k * J k j| +
          1 / (4 * ((n : ℝ) + 1)) := by
      intro j
      refine le_trans (QInterval.within_absMax_le (ε := 1 / (4 * ((n : ℝ) + 1))) ?_) le_rfl
      unfold kantContrEntry
      have h1 : (QInterval.point (if i == j.val then (1 : ℚ) else 0)).within
          (if (⟨i, hi⟩ : Fin n) = j then (1 : ℝ) else 0) 0 := by
        by_cases hij : (⟨i, hi⟩ : Fin n) = j
        · subst hij; simp [QInterval.within_point]
        · have hne : (i == j.val) = false := beq_eq_false_iff_ne.mpr (fun h => hij (Fin.ext h))
          simp [hij, hne, QInterval.within_point]
      have h2 := within_sum_range (n := n)
        (fI := fun k => (QInterval.point ((cert.invJ.getD i []).getD k 0)).mul
          (((cert.eqs.getD k (.const 0)).dExp j.val).evalI cert.taylorOrder
            (fun l => ⟨cert.center.getD l 0 - cert.radius, cert.center.getD l 0 + cert.radius⟩)))
        (fR := fun k => if hk : k < n then A ⟨i, hi⟩ ⟨k, hk⟩ * J ⟨k, hk⟩ j else 0)
        (ε := M_A * η_jac) (by positivity) (fun k hk => ?_)
      · have hsub := QInterval.within_sub h1 h2
        rw [zero_add] at hsub
        convert QInterval.within_mono hsub ?_ using 1
        · congr 1; apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
        · have hle : (n : ℝ) * (M_A * η_jac) ≤ ((n : ℝ) + 1) * (M_A * η_jac) := by nlinarith
          have heq : ((n : ℝ) + 1) * (M_A * η_jac) = 1 / (4 * ((n : ℝ) + 1)) := by
            simp only [η_jac]; field_simp
          linarith
      · simp only [dif_pos hk]
        have hmem_jac : (eqs.getD k (.const 0)).dExp j.val ∈ jacPolys := by
          simp only [jacPolys, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨k, hk, j.val, j.isLt, rfl⟩
        have hJk := hjac_within ((eqs.getD k (.const 0)).dExp j.val) hmem_jac
          (fun l => ⟨cert.center.getD l 0 - rq, cert.center.getD l 0 + rq⟩) K
          (fun l => QInterval.within_mono (hbox_within l) (min_le_left _ _)) hKjac
        have hAk : (QInterval.point ((cert.invJ.getD i []).getD k 0)).within (A ⟨i, hi⟩ ⟨k, hk⟩) 0 := by
          rw [hinvJ_getD ⟨i, hi⟩ ⟨k, hk⟩]
          exact QInterval.within_point (by simp [A])
        have hmul := QInterval.within_mul hAk hJk
        refine QInterval.within_mono hmul ?_
        have hA_le : |A ⟨i, hi⟩ ⟨k, hk⟩| ≤ M_A := by
          have h1 : |A ⟨i, hi⟩ ⟨k, hk⟩| ≤ ∑ k' : Fin n, |A ⟨i, hi⟩ k'| :=
            Finset.single_le_sum (f := fun k' => |A ⟨i, hi⟩ k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
          have h2 : ∑ k' : Fin n, |A ⟨i, hi⟩ k'| ≤ ∑ i' : Fin n, ∑ k' : Fin n, |A i' k'| :=
            Finset.single_le_sum (f := fun i' => ∑ k' : Fin n, |A i' k'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hA_le (le_of_lt hη_jac)]
    calc ∑ j : Fin n, ((kantContrEntry cert i j.val).absMax : ℝ)
        ≤ ∑ j : Fin n, (|(if (⟨i, hi⟩ : Fin n) = j then (1 : ℝ) else 0) - ∑ k : Fin n, A ⟨i, hi⟩ k * J k j| +
            1 / (4 * ((n : ℝ) + 1))) := Finset.sum_le_sum fun j _ => hentry j
      _ = (∑ j : Fin n, |(if (⟨i, hi⟩ : Fin n) = j then (1 : ℝ) else 0) - ∑ k : Fin n, A ⟨i, hi⟩ k * J k j|) +
            (n : ℝ) * (1 / (4 * ((n : ℝ) + 1))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 1 / 4 + 1 / 4 := by
          have hIAJ := hIAJ_bound ⟨i, hi⟩
          have hn_le : (n : ℝ) * (1 / (4 * ((n : ℝ) + 1))) ≤ 1 / 4 := by
            have hpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
            rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
            linarith
          linarith
      _ = 1 / 2 := by norm_num
  · -- Strict inequalities on box
    intro G hG
    have hKin : K_in ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpos := hin_pos G hG
      (fun l => ⟨cert.center.getD l 0 - rq, cert.center.getD l 0 + rq⟩) K
      (fun l => QInterval.within_mono (hbox_within l) (min_le_right _ _)) hKin
    exact_mod_cast hpos

/-! ## Section 4: Computable Cantor Encoding/Decoding for `ExpPoly` and `KantorovichCert` -/

def encodeInt (z : ℤ) : ℕ :=
  match z with
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def decodeInt (n : ℕ) : ℤ :=
  if n % 2 == 0 then .ofNat (n / 2) else .negSucc (n / 2)

lemma decodeInt_encode (z : ℤ) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat n => simp [encodeInt, decodeInt]
  | negSucc n =>
      simp only [encodeInt, decodeInt]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h1, h2]

def encodeRat (q : ℚ) : ℕ :=
  Nat.pair (encodeInt q.num) (q.den - 1)

def decodeRat (n : ℕ) : ℚ :=
  let (a, b) := Nat.unpair n
  (decodeInt a : ℚ) / ((b + 1 : ℕ) : ℚ)

lemma decodeRat_encode (q : ℚ) : decodeRat (encodeRat q) = q := by
  simp only [encodeRat, decodeRat, Nat.unpair_pair, decodeInt_encode]
  have hden : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
  rw [hden]
  exact Rat.num_div_den q

def encodeListAux {α : Type} (enc : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => Nat.pair (enc x) (encodeListAux enc xs) + 1

def decodeListAux {α : Type} (dec : ℕ → Option α) : ℕ → ℕ → Option (List α)
  | 0, _ => none
  | _ + 1, 0 => some []
  | fuel + 1, n + 1 =>
      let (a, b) := Nat.unpair n
      match dec a, decodeListAux dec fuel b with
      | some x, some xs => some (x :: xs)
      | _, _ => none

def decodeList {α : Type} (dec : ℕ → Option α) (n : ℕ) : Option (List α) :=
  decodeListAux dec (n + 1) n

lemma decodeListAux_encode {α : Type} (enc : α → ℕ) (dec : ℕ → Option α)
    (hdec : ∀ x, dec (enc x) = some x) :
    ∀ (xs : List α) (fuel : ℕ), encodeListAux enc xs < fuel →
      decodeListAux dec fuel (encodeListAux enc xs) = some xs
  | [], fuel, hf => by
      cases fuel with
      | zero => omega
      | succ f => rfl
  | x :: xs, fuel, hf => by
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [encodeListAux] at hf ⊢
          have hlt : encodeListAux enc xs < f := by
            have := Nat.right_le_pair (enc x) (encodeListAux enc xs); omega
          simp only [decodeListAux, Nat.unpair_pair, hdec x, decodeListAux_encode enc dec hdec xs f hlt]

lemma decodeList_encode {α : Type} (enc : α → ℕ) (dec : ℕ → Option α)
    (hdec : ∀ x, dec (enc x) = some x) (xs : List α) :
    decodeList dec (encodeListAux enc xs) = some xs :=
  decodeListAux_encode enc dec hdec xs _ (Nat.lt_succ_self _)

def encodeExpPoly : ExpPoly → ℕ
  | .const c => 5 * encodeInt c
  | .varX i => 5 * i + 1
  | .varY i => 5 * i + 2
  | .add p q => 5 * Nat.pair (encodeExpPoly p) (encodeExpPoly q) + 3
  | .mul p q => 5 * Nat.pair (encodeExpPoly p) (encodeExpPoly q) + 4

def decodeExpPolyAux : ℕ → ℕ → Option ExpPoly
  | 0, _ => none
  | fuel + 1, n =>
      let q := n / 5
      match n % 5 with
      | 0 => some (.const (decodeInt q))
      | 1 => some (.varX q)
      | 2 => some (.varY q)
      | 3 =>
          let (a, b) := Nat.unpair q
          match decodeExpPolyAux fuel a, decodeExpPolyAux fuel b with
          | some p, some r => some (.add p r)
          | _, _ => none
      | _ =>
          let (a, b) := Nat.unpair q
          match decodeExpPolyAux fuel a, decodeExpPolyAux fuel b with
          | some p, some r => some (.mul p r)
          | _, _ => none

def decodeExpPoly (n : ℕ) : Option ExpPoly :=
  decodeExpPolyAux (n + 1) n

lemma decodeExpPolyAux_encode (p : ExpPoly) :
    ∀ fuel, encodeExpPoly p < fuel → decodeExpPolyAux fuel (encodeExpPoly p) = some p := by
  induction p with
  | const c =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeExpPoly, decodeExpPolyAux]
      have h1 : 5 * encodeInt c / 5 = encodeInt c := by omega
      have h2 : 5 * encodeInt c % 5 = 0 := by omega
      rw [h1, h2]; simp [decodeInt_encode]
  | varX i =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeExpPoly, decodeExpPolyAux]
      have h1 : (5 * i + 1) / 5 = i := by omega
      have h2 : (5 * i + 1) % 5 = 1 := by omega
      rw [h1, h2]; rfl
  | varY i =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeExpPoly, decodeExpPolyAux]
      have h1 : (5 * i + 2) / 5 = i := by omega
      have h2 : (5 * i + 2) % 5 = 2 := by omega
      rw [h1, h2]; rfl
  | add p q ihp ihq =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeExpPoly] at hf ⊢
      have h1 : (5 * Nat.pair (encodeExpPoly p) (encodeExpPoly q) + 3) / 5 =
          Nat.pair (encodeExpPoly p) (encodeExpPoly q) := by omega
      have h2 : (5 * Nat.pair (encodeExpPoly p) (encodeExpPoly q) + 3) % 5 = 3 := by omega
      have hp : encodeExpPoly p < f := by
        have := Nat.left_le_pair (encodeExpPoly p) (encodeExpPoly q); omega
      have hq : encodeExpPoly q < f := by
        have := Nat.right_le_pair (encodeExpPoly p) (encodeExpPoly q); omega
      simp only [decodeExpPolyAux, h1, h2, Nat.unpair_pair, ihp f hp, ihq f hq]
  | mul p q ihp ihq =>
      intro fuel hf; cases fuel with | zero => omega | succ f =>
      simp only [encodeExpPoly] at hf ⊢
      have h1 : (5 * Nat.pair (encodeExpPoly p) (encodeExpPoly q) + 4) / 5 =
          Nat.pair (encodeExpPoly p) (encodeExpPoly q) := by omega
      have h2 : (5 * Nat.pair (encodeExpPoly p) (encodeExpPoly q) + 4) % 5 = 4 := by omega
      have hp : encodeExpPoly p < f := by
        have := Nat.left_le_pair (encodeExpPoly p) (encodeExpPoly q); omega
      have hq : encodeExpPoly q < f := by
        have := Nat.right_le_pair (encodeExpPoly p) (encodeExpPoly q); omega
      simp only [decodeExpPolyAux, h1, h2, Nat.unpair_pair, ihp f hp, ihq f hq]

lemma decodeExpPoly_encode (p : ExpPoly) : decodeExpPoly (encodeExpPoly p) = some p :=
  decodeExpPolyAux_encode p _ (Nat.lt_succ_self _)

def encodeKantorovichCert (c : KantorovichCert) : ℕ :=
  let a := Nat.pair c.n (encodeListAux encodeExpPoly c.eqs)
  let b := Nat.pair (encodeListAux encodeExpPoly c.ineqs) (encodeListAux encodeRat c.center)
  let d := Nat.pair (encodeRat c.radius)
    (Nat.pair (encodeListAux (encodeListAux encodeRat) c.invJ) c.taylorOrder)
  Nat.pair a (Nat.pair b d)

def decodeKantorovichCert (code : ℕ) : Option KantorovichCert :=
  let (a, bd) := Nat.unpair code
  let (b, d) := Nat.unpair bd
  let (n, eqsCode) := Nat.unpair a
  let (ineqsCode, centerCode) := Nat.unpair b
  let (radCode, invK) := Nat.unpair d
  let (invJCode, K) := Nat.unpair invK
  match decodeList decodeExpPoly eqsCode,
        decodeList decodeExpPoly ineqsCode,
        decodeList (fun m => some (decodeRat m)) centerCode,
        decodeList (decodeList (fun m => some (decodeRat m))) invJCode with
  | some eqs, some ineqs, some center, some invJ =>
      some {
        n := n
        eqs := eqs
        ineqs := ineqs
        center := center
        radius := decodeRat radCode
        invJ := invJ
        taylorOrder := K
      }
  | _, _, _, _ => none

lemma decodeKantorovichCert_encode (c : KantorovichCert) :
    decodeKantorovichCert (encodeKantorovichCert c) = some c := by
  simp only [encodeKantorovichCert, decodeKantorovichCert, Nat.unpair_pair,
    decodeList_encode encodeExpPoly decodeExpPoly decodeExpPoly_encode,
    decodeList_encode encodeRat (fun m => some (decodeRat m)) (fun q => by simp [decodeRat_encode]),
    decodeList_encode (encodeListAux encodeRat) (decodeList (fun m => some (decodeRat m)))
      (fun l => decodeList_encode encodeRat (fun m => some (decodeRat m))
        (fun q => by simp [decodeRat_encode]) l),
    decodeRat_encode]

end FODecide.RealExp
