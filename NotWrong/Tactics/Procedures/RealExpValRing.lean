module

public import NotWrong.Tactics.Procedures.RealExpSchanuel
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

set_option maxHeartbeats 800000

/-!
# Convex Valuation Ring and Residue Exponential Field for `M ↪ N ⊨ mwAxioms`

Given two models `M, N ⊨ mwAxioms` and an embedding `ι : M ↪[ringUnaryLang] N`, this module
constructs:
1. The **convex hull** `convexHullSubring hM hN ι : Subring N` of `ι(M)` in `N` (a valuation ring),
2. Its unique maximal ideal of **infinitesimals** `infinitesimalIdeal hM hN ι`,
3. The **residue field** `ResField hM hN ι := convexHullSubring ⧸ infinitesimalIdeal`,
4. The induced **exponential function** `resExp` on `ResField` (well-defined because
   `|mExp t - 1| ≤ 2 |t|` for `|t| < 1/2` in any model of `mwAxioms`, and `convexHullSubring` is
   closed under `mExp`), together with the canonical exponential-field embedding `resEmb : M →+* ResField`.
-/

namespace FODecide.RealExp

open FirstOrder FirstOrder.Language FODecide.Theories

section ExpModelBasics

variable {M : Type*} [ringUnaryLang.Structure M]

/-- In any model of `mwAxioms`, every positive element is in the image of `mExp`. -/
lemma mw_exp_surj (hM : ModelsMW M) (a : M)
    (ha : letI := mwField hM; letI := mwLinearOrder hM; (0 : M) < a) :
    ∃ t : M, mExp t = a := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have h := core_holds_get hM 16 (by decide) (fun _ => mZero) a
  rw [REForm.eval, REForm.posForm, REForm.eval_and, REForm.eval_not, REForm.eval_ex,
    REForm.eval_ex] at h
  have hpos_raw : a ≠ mZero ∧ ∃ w : M, a = mMul w w := by
    refine ⟨ne_of_gt ha, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : M, a = 0 + w * w := le_of_lt ha
    rw [zero_add] at hw
    exact ⟨w, hw⟩
  exact h hpos_raw

/-- In any model of `mwAxioms`, `1 + x ≤ mExp x`. -/
lemma mw_exp_ge (hM : ModelsMW M) (x : M) :
    letI := mwField hM; letI := mwLinearOrder hM; (1 : M) + x ≤ mExp x := by
  letI := mwField hM; letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have h := core_holds_get hM 17 (by decide) (fun _ => mZero) x
  rw [REForm.leForm, REForm.eval_ex] at h
  obtain ⟨w, hw⟩ := h
  change mExp x = (1 + x) + w * w at hw
  have hsq : (0 : M) ≤ w * w := mul_self_nonneg w
  linarith

/-- In any model of `mwAxioms`, `mExp` is monotone: `x ≤ y → mExp x ≤ mExp y`. -/
lemma mExp_mono (hM : ModelsMW M) {x y : M}
    (hxy : letI := mwLinearOrder hM; x ≤ y) :
    letI := mwLinearOrder hM; mExp x ≤ mExp y := by
  letI := mwField hM
  letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have hpos : (0 : M) < mExp x := mw_exp_pos hM x
  have h1 : (1 : M) ≤ mExp (y - x) := by
    have hge := mw_exp_ge hM (y - x)
    have hsub : (0 : M) ≤ y - x := sub_nonneg.mpr hxy
    linarith
  have hmul : mExp y = mExp x * mExp (y - x) := by
    have ha := m_exp_add hM x (y - x)
    change mExp (x + (y - x)) = mExp x * mExp (y - x) at ha
    rw [add_sub_cancel] at ha
    exact ha
  rw [hmul]
  nlinarith

/-- In any model of `mwAxioms`, for `|t| ≤ 1 / 2`, `|mExp t - 1| ≤ 2 * |t|`. -/
lemma abs_mExp_sub_one_le (hM : ModelsMW M) {t : M}
    (ht : letI := mwField hM; letI := mwLinearOrder hM; |t| ≤ (2 : M)⁻¹) :
    letI := mwField hM; letI := mwLinearOrder hM; |mExp t - 1| ≤ 2 * |t| := by
  letI := mwField hM
  letI := mwLinearOrder hM
  haveI := mwIsStrictOrderedRing hM
  have htwo_pos : (0 : M) < 2 := by norm_num
  have hhalf_pos : (0 : M) < (2 : M)⁻¹ := inv_pos.mpr htwo_pos
  have htabs : -(2 : M)⁻¹ ≤ t ∧ t ≤ (2 : M)⁻¹ := abs_le.mp ht
  have h1mt : (2 : M)⁻¹ ≤ 1 - t := by
    have : (2 : M)⁻¹ + (2 : M)⁻¹ = 1 := by ring
    linarith
  have h1mt_pos : (0 : M) < 1 - t := lt_of_lt_of_le hhalf_pos h1mt
  have hge_t : 1 + t ≤ mExp t := mw_exp_ge hM t
  have hge_neg : 1 - t ≤ mExp (-t) := by
    have := mw_exp_ge hM (-t)
    linarith
  have hexp_pos : (0 : M) < mExp t := mw_exp_pos hM t
  have hexp_le : mExp t ≤ (1 - t)⁻¹ := by
    have hmul : (1 - t) * mExp t ≤ 1 := by
      have h1 : mExp (-t) * mExp t = 1 := by
        rw [mw_exp_neg hM t, inv_mul_cancel₀ (ne_of_gt hexp_pos)]
      nlinarith
    have hinv : mExp t ≤ (1 - t)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos.mpr h1mt_pos))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1mt_pos), one_mul, mul_one] at this
      exact this
    exact hinv
  have hdiff_le : mExp t - 1 ≤ 2 * |t| := by
    by_cases h0 : 0 ≤ t
    · rw [abs_of_nonneg h0]
      have h1 : (1 - t)⁻¹ - 1 = t * (1 - t)⁻¹ := by
        field_simp [ne_of_gt h1mt_pos]; ring
      have h2 : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1mt_pos htwo_pos]; exact h1mt
      have h3 : t * (1 - t)⁻¹ ≤ t * 2 := mul_le_mul_of_nonneg_left h2 h0
      linarith
    · push Not at h0
      have hle1 : mExp t ≤ 1 := by
        have := mExp_mono hM (le_of_lt h0)
        change mExp t ≤ mExp mZero at this
        rw [m_exp_zero hM] at this
        exact this
      have habs : 0 ≤ |t| := abs_nonneg t
      linarith
  have hneg_diff_le : -(mExp t - 1) ≤ 2 * |t| := by
    have h1 : -t ≤ |t| := neg_le_abs t
    have habs : 0 ≤ |t| := abs_nonneg t
    linarith
  exact abs_le.mpr ⟨by linarith, hdiff_le⟩

end ExpModelBasics

/-! ## Section 1: Embedding Properties for `ι : M ↪[ringUnaryLang] N` -/

section ValRing

variable {M N : Type*} [ringUnaryLang.Structure M] [ringUnaryLang.Structure N]
variable (hM : ModelsMW M) (hN : ModelsMW N) (ι : M ↪[ringUnaryLang] N)

lemma emb_zero :
    letI := mwField hM; letI := mwField hN
    ι (0 : M) = (0 : N) := by
  letI := mwField hM; letI := mwField hN
  have h := ι.map_fun RingUnaryFunc.zero ![]
  exact h.trans (by congr 1; exact Subsingleton.elim _ _)

lemma emb_one :
    letI := mwField hM; letI := mwField hN
    ι (1 : M) = (1 : N) := by
  letI := mwField hM; letI := mwField hN
  have h := ι.map_fun RingUnaryFunc.one ![]
  exact h.trans (by congr 1; exact Subsingleton.elim _ _)

lemma emb_add (a b : M) :
    letI := mwField hM; letI := mwField hN
    ι (a + b) = ι a + ι b := by
  letI := mwField hM; letI := mwField hN
  have h := ι.map_fun RingUnaryFunc.add ![a, b]
  exact h.trans (by congr 1; ext i; fin_cases i <;> rfl)

lemma emb_mul (a b : M) :
    letI := mwField hM; letI := mwField hN
    ι (a * b) = ι a * ι b := by
  letI := mwField hM; letI := mwField hN
  have h := ι.map_fun RingUnaryFunc.mul ![a, b]
  exact h.trans (by congr 1; ext i; fin_cases i <;> rfl)

lemma emb_neg (a : M) :
    letI := mwField hM; letI := mwField hN
    ι (-a) = -ι a := by
  letI := mwField hM; letI := mwField hN
  have h := ι.map_fun RingUnaryFunc.neg ![a]
  exact h.trans (by congr 1; ext i; fin_cases i; rfl)

lemma emb_exp (a : M) :
    ι (mExp a) = mExp (ι a) := by
  have h := ι.map_fun RingUnaryFunc.f ![a]
  exact h.trans (by congr 1; ext i; fin_cases i; rfl)

/-- `ι` as a `RingHom` from `M` to `N`. -/
def embRingHom :
    letI := mwField hM; letI := mwField hN
    M →+* N :=
  letI := mwField hM; letI := mwField hN
  { toFun := ι
    map_one' := emb_one hM hN ι
    map_mul' := emb_mul hM hN ι
    map_zero' := emb_zero hM hN ι
    map_add' := emb_add hM hN ι }

/-- `ι` preserves nonnegativity (`0 ≤ a ↔ ∃ u, a = u * u` in real closed fields). -/
lemma emb_nonneg {a : M}
    (ha : letI := mwField hM; letI := mwLinearOrder hM; (0 : M) ≤ a) :
    letI := mwField hN; letI := mwLinearOrder hN; (0 : N) ≤ ι a := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  -- In `mwLinearOrder`, `0 ≤ a` iff `a = 0 ∨ ∃ u, u * u = a` (squares are ≥ 0)
  by_cases ha0 : a = 0
  · subst ha0; rw [emb_zero hM hN ι]
  · have hpos : (0 : M) < a := lt_of_le_of_ne ha (Ne.symm ha0)
    -- Every positive element in `M ⊨ mwAxioms` is `mExp t` for some `t : M`!
    obtain ⟨t, ht⟩ := mw_exp_surj hM a hpos
    rw [← ht, emb_exp ι t]
    exact le_of_lt (mw_exp_pos hN (ι t))

lemma emb_le {a b : M}
    (hab : letI := mwLinearOrder hM; a ≤ b) :
    letI := mwLinearOrder hN; ι a ≤ ι b := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  have hsub : (0 : M) ≤ b - a := sub_nonneg.mpr hab
  have h := emb_nonneg hM hN ι hsub
  have heq : ι (b - a) = ι b - ι a := by
    rw [sub_eq_add_neg, emb_add hM hN ι, emb_neg hM hN ι, ← sub_eq_add_neg]
  rw [heq] at h
  exact sub_nonneg.mp h

lemma emb_lt {a b : M}
    (hab : letI := mwLinearOrder hM; a < b) :
    letI := mwLinearOrder hN; ι a < ι b := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  exact lt_of_le_of_ne (emb_le hM hN ι (le_of_lt hab)) (fun h => ne_of_lt hab (ι.injective h))

lemma emb_abs (a : M) :
    letI := mwField hM; letI := mwLinearOrder hM
    letI := mwField hN; letI := mwLinearOrder hN
    ι |a| = |ι a| := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, abs_of_nonneg (emb_nonneg hM hN ι ha)]
  · push Not at ha
    rw [abs_of_neg ha, emb_neg hM hN ι,
      abs_of_neg (by rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι ha)]

/-! ## Section 2: Convex Hull Valuation Ring & Infinitesimal Maximal Ideal -/

/-- The convex hull of `ι(M)` in `N`: `{ z : N | ∃ c : M, |z| ≤ ι c }`. -/
def convexHullSubring :
    letI := mwField hN
    Subring N :=
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  { carrier := { z : N | ∃ c : M, |z| ≤ ι c }
    zero_mem' := ⟨0, by rw [abs_zero, emb_zero hM hN ι]⟩
    one_mem' := ⟨1, by rw [abs_one, emb_one hM hN ι]⟩
    add_mem' := fun {x y} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
      ⟨c₁ + c₂, by
        rw [emb_add hM hN ι]
        exact le_trans (abs_add_le x y) (add_le_add hc₁ hc₂)⟩
    neg_mem' := fun {x} ⟨c, hc⟩ => ⟨c, by rwa [abs_neg]⟩
    mul_mem' := fun {x y} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
      ⟨c₁ * c₂, by
        rw [abs_mul, emb_mul hM hN ι]
        exact mul_le_mul hc₁ hc₂ (abs_nonneg y) (le_trans (abs_nonneg x) hc₁)⟩ }

/-- `convexHullSubring` is a valuation ring of `N`: for every nonzero `z : N`, either `z` or `z⁻¹`
lies in `convexHullSubring`. -/
lemma mem_or_inv_mem_convexHull (z : N) (hz : letI := mwField hN; z ≠ 0) :
    letI := mwField hN
    z ∈ convexHullSubring hM hN ι ∨ z⁻¹ ∈ convexHullSubring hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  by_cases h1 : |z| ≤ 1
  · left; exact ⟨1, by rwa [emb_one hM hN ι]⟩
  · right
    push Not at h1
    refine ⟨1, ?_⟩
    rw [emb_one hM hN ι, abs_inv]
    exact le_of_lt (inv_lt_one_of_one_lt₀ h1)

/-- `convexHullSubring` contains the image of `ι`. -/
lemma emb_mem_convexHull (a : M) :
    letI := mwField hN
    ι a ∈ convexHullSubring hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  exact ⟨|a|, by rw [emb_abs hM hN ι]⟩

/-- `convexHullSubring` is closed under `mExp`. -/
lemma mExp_mem_convexHull {z : N}
    (hz : letI := mwField hN; z ∈ convexHullSubring hM hN ι) :
    letI := mwField hN; mExp z ∈ convexHullSubring hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  obtain ⟨c, hc⟩ := hz
  refine ⟨mExp c, ?_⟩
  rw [abs_of_pos (mw_exp_pos hN z), emb_exp ι c]
  exact mExp_mono hN (le_trans (le_abs_self z) hc)

/-- The ideal of infinitesimals in `convexHullSubring`:
`{ z | ∀ c : M, 0 < c → |z.1| < ι c }`. -/
def infinitesimalIdeal :
    letI := mwField hN
    Ideal (convexHullSubring hM hN ι) :=
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  { carrier := { z | ∀ c : M, (0 : M) < c → |z.1| < ι c }
    zero_mem' := fun c hc => by
      change |(0 : N)| < ι c
      rw [abs_zero, ← emb_zero hM hN ι]
      exact emb_lt hM hN ι hc
    add_mem' := fun {x y} hx hy c hc => by
      have hc2 : (0 : M) < c / 2 := half_pos hc
      have hx' := hx (c / 2) hc2
      have hy' := hy (c / 2) hc2
      have hsum : ι (c / 2) + ι (c / 2) = ι c := by
        rw [← emb_add hM hN ι, add_halves]
      calc |x.1 + y.1| ≤ |x.1| + |y.1| := abs_add_le x.1 y.1
        _ < ι (c / 2) + ι (c / 2) := add_lt_add hx' hy'
        _ = ι c := hsum
    smul_mem' := fun a {b} hb c hc => by
      obtain ⟨B, hB⟩ := a.2
      have hB1 : (0 : M) < B + 1 := by
        have h0 : (0 : N) ≤ ι B := le_trans (abs_nonneg a.1) hB
        have hB0 : (0 : M) ≤ B := by
          by_contra hlt; push Not at hlt
          have := emb_lt hM hN ι hlt
          rw [emb_zero hM hN ι] at this
          exact not_lt_of_ge h0 this
        linarith
      have hcB : (0 : M) < c / (B + 1) := div_pos hc hB1
      have hb' := hb (c / (B + 1)) hcB
      have hB_lt : |a.1| < ι (B + 1) := by
        calc |a.1| ≤ ι B := hB
          _ < ι (B + 1) := emb_lt hM hN ι (lt_add_one B)
      have hιB1_pos : (0 : N) < ι (B + 1) := by
        rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hB1
      have hmul_eq : ι (B + 1) * ι (c / (B + 1)) = ι c := by
        rw [← emb_mul hM hN ι, mul_div_cancel₀ c (ne_of_gt hB1)]
      change |a.1 * b.1| < ι c
      rw [abs_mul, ← hmul_eq]
      exact mul_lt_mul'' hB_lt hb' (abs_nonneg a.1) (abs_nonneg b.1) }

/-- `infinitesimalIdeal` is a maximal ideal of `convexHullSubring`. -/
instance infinitesimalIdeal_isMaximal :
    letI := mwField hN
    (infinitesimalIdeal hM hN ι).IsMaximal := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have h := h1 (1 : M) zero_lt_one
    change |(1 : N)| < ι 1 at h
    rw [abs_one, emb_one hM hN ι] at h
    exact lt_irrefl 1 h
  · intro J x hJ hxnot hxJ
    -- Since `x ∉ infinitesimalIdeal`, `∃ c > 0, ι c ≤ |x.1|`, so `x` is a unit in `convexHullSubring`!
    change ¬ (∀ c : M, (0 : M) < c → |x.1| < ι c) at hxnot
    push Not at hxnot
    obtain ⟨c, hc_pos, hcx⟩ := hxnot
    have hιc_pos : (0 : N) < ι c := by
      rw [← emb_zero hM hN ι]; exact emb_lt hM hN ι hc_pos
    have hx_ne : x.1 ≠ 0 := by
      intro hx0; rw [hx0, abs_zero] at hcx; exact not_lt_of_ge hcx hιc_pos
    have hxinv_mem : x.1⁻¹ ∈ convexHullSubring hM hN ι := by
      refine ⟨c⁻¹, ?_⟩
      rw [abs_inv]
      have hinv_eq : ι c⁻¹ = (ι c)⁻¹ := by
        have hmul : ι c * ι c⁻¹ = 1 := by
          rw [← emb_mul hM hN ι, mul_inv_cancel₀ (ne_of_gt hc_pos), emb_one hM hN ι]
        exact eq_inv_of_mul_eq_one_right hmul
      rw [hinv_eq]
      exact (inv_le_inv₀ (lt_of_lt_of_le hιc_pos hcx) hιc_pos).mpr hcx
    let y : convexHullSubring hM hN ι := ⟨x.1⁻¹, hxinv_mem⟩
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx_ne)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

/-- The residue field `convexHullSubring ⧸ infinitesimalIdeal`. -/
abbrev ResField :=
  letI := mwField hN
  convexHullSubring hM hN ι ⧸ infinitesimalIdeal hM hN ι

noncomputable instance resFieldField : Field (ResField hM hN ι) := by
  letI := mwField hN
  exact Ideal.Quotient.field (infinitesimalIdeal hM hN ι)

/-- Canonical ring embedding `M →+* ResField hM hN ι`. -/
noncomputable def resEmb :
    letI := mwField hM
    M →+* ResField hM hN ι :=
  letI := mwField hM; letI := mwField hN
  (Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)).comp
    ((embRingHom hM hN ι).codRestrict (convexHullSubring hM hN ι) (emb_mem_convexHull hM hN ι))

/-- If `x - y ∈ infinitesimalIdeal`, then `mExp x - mExp y ∈ infinitesimalIdeal`. -/
lemma mExp_sub_mem_infinitesimal {x y : convexHullSubring hM hN ι}
    (hxy : letI := mwField hN; x - y ∈ infinitesimalIdeal hM hN ι) :
    letI := mwField hN
    (⟨mExp x.1, mExp_mem_convexHull hM hN ι x.2⟩ : convexHullSubring hM hN ι) -
      ⟨mExp y.1, mExp_mem_convexHull hM hN ι y.2⟩ ∈ infinitesimalIdeal hM hN ι := by
  letI := mwField hM; letI := mwLinearOrder hM
  letI := mwField hN; letI := mwLinearOrder hN
  haveI := mwIsStrictOrderedRing hM
  haveI := mwIsStrictOrderedRing hN
  intro c hc
  obtain ⟨B, hB⟩ := mExp_mem_convexHull hM hN ι y.2
  have hB1_pos : (0 : M) < B + 1 := by
    have h0 : (0 : N) ≤ ι B := le_trans (abs_nonneg _) hB
    have hB0 : (0 : M) ≤ B := by
      by_contra hlt; push Not at hlt
      have := emb_lt hM hN ι hlt; rw [emb_zero hM hN ι] at this
      exact not_lt_of_ge h0 this
    linarith
  let δ : M := min (2 : M)⁻¹ (c / (2 * (B + 1)))
  have hδ_pos : (0 : M) < δ := lt_min (by norm_num) (div_pos hc (by positivity))
  have hdiff_lt : |x.1 - y.1| < ι δ := hxy δ hδ_pos
  have hdiff_half : |x.1 - y.1| ≤ (2 : N)⁻¹ := by
    have hle : ι δ ≤ ι (2 : M)⁻¹ := emb_le hM hN ι (min_le_left _ _)
    have h2 : ι (2 : M)⁻¹ = (2 : N)⁻¹ := by
      have hmul : ι (2 : M) * ι (2 : M)⁻¹ = 1 := by
        rw [← emb_mul hM hN ι, mul_inv_cancel₀ (by norm_num), emb_one hM hN ι]
      have hι2 : ι (2 : M) = (2 : N) := by
        have : (2 : M) = 1 + 1 := by norm_num
        rw [this, emb_add hM hN ι, emb_one hM hN ι]; norm_num
      rw [hι2] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rw [h2] at hle
    exact le_trans (le_of_lt hdiff_lt) hle
  have hexp_diff : |mExp (x.1 - y.1) - 1| ≤ 2 * |x.1 - y.1| :=
    abs_mExp_sub_one_le hN hdiff_half
  have hfac : mExp x.1 - mExp y.1 = mExp y.1 * (mExp (x.1 - y.1) - 1) := by
    have ha := m_exp_add hN y.1 (x.1 - y.1)
    change mExp (y.1 + (x.1 - y.1)) = mExp y.1 * mExp (x.1 - y.1) at ha
    rw [add_sub_cancel] at ha
    rw [ha]; ring
  change |mExp x.1 - mExp y.1| < ι c
  rw [hfac, abs_mul]
  have hBy : |mExp y.1| < ι (B + 1) :=
    lt_of_le_of_lt hB (emb_lt hM hN ι (lt_add_one B))
  have hδ_le : ι δ ≤ ι (c / (2 * (B + 1))) := emb_le hM hN ι (min_le_right _ _)
  have h2δ : 2 * |x.1 - y.1| < 2 * ι (c / (2 * (B + 1))) := by
    have : |x.1 - y.1| < ι (c / (2 * (B + 1))) := lt_of_lt_of_le hdiff_lt hδ_le
    linarith
  have hprod_eq : ι (B + 1) * (2 * ι (c / (2 * (B + 1)))) = ι c := by
    have hι2 : (2 : N) = ι (2 : M) := by
      have : (2 : M) = 1 + 1 := by norm_num
      rw [this, emb_add hM hN ι, emb_one hM hN ι]; norm_num
    rw [hι2, ← emb_mul hM hN ι, ← emb_mul hM hN ι]
    congr 1; field_simp [ne_of_gt hB1_pos]
  calc |mExp y.1| * |mExp (x.1 - y.1) - 1|
      ≤ |mExp y.1| * (2 * |x.1 - y.1|) := mul_le_mul_of_nonneg_left hexp_diff (abs_nonneg _)
    _ < ι (B + 1) * (2 * ι (c / (2 * (B + 1)))) :=
        mul_lt_mul'' hBy h2δ (abs_nonneg _) (by positivity)
    _ = ι c := hprod_eq

/-- The induced exponential function on `ResField hM hN ι`. -/
noncomputable def resExp : ResField hM hN ι → ResField hM hN ι :=
  letI := mwField hN
  Quotient.lift
    (fun x : convexHullSubring hM hN ι =>
      Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
        ⟨mExp x.1, mExp_mem_convexHull hM hN ι x.2⟩)
    (fun x y hxy => by
      apply Ideal.Quotient.eq.mpr
      have hmem : x - y ∈ infinitesimalIdeal hM hN ι :=
        (Submodule.quotientRel_def (infinitesimalIdeal hM hN ι)).mp hxy
      exact mExp_sub_mem_infinitesimal hM hN ι hmem)

lemma resExp_mk (x : convexHullSubring hM hN ι) :
    letI := mwField hN
    resExp hM hN ι (Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) x) =
      Ideal.Quotient.mk (infinitesimalIdeal hM hN ι)
        ⟨mExp x.1, mExp_mem_convexHull hM hN ι x.2⟩ := rfl

lemma resExp_emb (a : M) :
    letI := mwField hM
    resExp hM hN ι (resEmb hM hN ι a) = resEmb hM hN ι (mExp a) := by
  letI := mwField hM; letI := mwField hN
  change Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨mExp (ι a), _⟩ =
    Ideal.Quotient.mk (infinitesimalIdeal hM hN ι) ⟨ι (mExp a), _⟩
  congr 1; exact Subtype.ext (emb_exp ι a).symm

end ValRing

end FODecide.RealExp
