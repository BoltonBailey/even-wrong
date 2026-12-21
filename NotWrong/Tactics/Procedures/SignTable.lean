/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-!
# Sign tables

A *table* describes a function `o : ℝ → V` that is piecewise constant: there are points
`x₁ < ⋯ < xₘ` such that `o` is constant on each open interval `(-∞, x₁)`, `(x₁, x₂)`, …,
`(xₘ, ∞)`. The table lists the value on the first interval, then for each point its value (under a
possibly different observation `op`) and the value on the following interval.

For the Cohen–Hörmander procedure, the observation is the vector of signs of a family of real
polynomials. This file proves the facts about tables that do not depend on the family:

* `Valid.map`: a table can be transformed pointwise;
* `Valid.mem_vals`, `Valid.exists_of_mem_vals`: every value of `o` appears in a table of `o`, and
  every value listed in a table is taken;
* `Valid.merge`: points where `o` is locally constant can be removed;
* `Valid.ins`: the signs of a function that is monotone on every interval of the table can be
  added, splitting an interval at a root when the signs at its ends are opposite.
-/

@[expose] public section

namespace FODecide.SignTable

open Filter Topology Set

variable {V W S : Type*}

/-- A table: the value on the first interval, then pairs of the value at a point and on the
following interval. -/
structure Tab (V W : Type*) where
  /-- The value on `(-∞, x₁)`. -/
  first : V
  /-- The values at `xᵢ` and on `(xᵢ, xᵢ₊₁)`. -/
  cells : List (W × V)

/-- Validity of the cells after a point `lo` (or after `-∞`): the interval value is `iv`. -/
def ValidFrom (oi : ℝ → V) (op : ℝ → W) : WithBot ℝ → V → List (W × V) → Prop
  | lo, iv, [] => ∀ x : ℝ, lo < x → oi x = iv
  | lo, iv, (pv, iv') :: cs => ∃ a : ℝ, lo < a ∧ (∀ x : ℝ, lo < x → x < a → oi x = iv) ∧
      op a = pv ∧ ValidFrom oi op a iv' cs

/-- A table of `oi` on intervals and `op` at points. -/
def Valid (oi : ℝ → V) (op : ℝ → W) (T : Tab V W) : Prop := ValidFrom oi op ⊥ T.first T.cells

/-! ### Maps -/

/-- Apply functions to the values. -/
def mapCells (fi : V → V') (fp : W → W') (cs : List (W × V)) : List (W' × V') :=
  cs.map fun c => (fp c.1, fi c.2)

theorem ValidFrom.map {V' W' : Type*} {oi : ℝ → V} {op : ℝ → W} {oi' : ℝ → V'} {op' : ℝ → W'}
    {fi : V → V'} {fp : W → W'} (hi : ∀ x, fi (oi x) = oi' x) (hp : ∀ x, fp (op x) = op' x)
    {lo : WithBot ℝ} {iv : V} {cs : List (W × V)} (h : ValidFrom oi op lo iv cs) :
    ValidFrom oi' op' lo (fi iv) (mapCells fi fp cs) := by
  induction cs generalizing lo iv with
  | nil =>
    intro x hx
    rw [← hi, h x hx]
  | cons c cs ih =>
    obtain ⟨a, hla, h1, h2, h3⟩ := h
    exact ⟨a, hla, fun x hx hxa => by rw [← hi, h1 x hx hxa], by rw [← hp, h2], ih h3⟩

/-- Apply functions to the values of a table. -/
def Tab.map {V' W' : Type*} (fi : V → V') (fp : W → W') (T : Tab V W) : Tab V' W' :=
  ⟨fi T.first, mapCells fi fp T.cells⟩

theorem Valid.map {V' W' : Type*} {oi : ℝ → V} {op : ℝ → W} {oi' : ℝ → V'} {op' : ℝ → W'}
    {fi : V → V'} {fp : W → W'} (hi : ∀ x, fi (oi x) = oi' x) (hp : ∀ x, fp (op x) = op' x)
    {T : Tab V W} (h : Valid oi op T) : Valid oi' op' (T.map fi fp) :=
  ValidFrom.map hi hp h

/-! ### Values -/

/-- All values listed after the first interval. -/
def valsCells : List (V × V) → List V
  | [] => []
  | (p, i) :: cs => p :: i :: valsCells cs

/-- All values listed in a table. -/
def Tab.vals (T : Tab V V) : List V := T.first :: valsCells T.cells

theorem exists_between_lo (lo : WithBot ℝ) (a : ℝ) (h : lo < a) : ∃ x : ℝ, lo < x ∧ x < a := by
  induction lo using WithBot.recBotCoe with
  | bot => exact ⟨a - 1, WithBot.bot_lt_coe _, by linarith⟩
  | coe l =>
    have h' : l < a := WithBot.coe_lt_coe.1 h
    exact ⟨(l + a) / 2, WithBot.coe_lt_coe.2 (by linarith), by linarith⟩

theorem exists_gt_lo (lo : WithBot ℝ) : ∃ x : ℝ, lo < x := by
  induction lo using WithBot.recBotCoe with
  | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
  | coe l => exact ⟨l + 1, WithBot.coe_lt_coe.2 (by linarith)⟩

theorem ValidFrom.mem_vals {oi : ℝ → V} {lo : WithBot ℝ} {iv : V} {cs : List (V × V)}
    (h : ValidFrom oi oi lo iv cs) (x : ℝ) (hx : lo < x) : oi x ∈ iv :: valsCells cs := by
  induction cs generalizing lo iv with
  | nil => simp [h x hx]
  | cons c cs ih =>
    obtain ⟨a, hla, h1, h2, h3⟩ := h
    rcases lt_trichotomy x a with hxa | rfl | hxa
    · simp [h1 x hx hxa]
    · simp [valsCells, h2]
    · have := ih h3 (WithBot.coe_lt_coe.2 hxa)
      simp only [valsCells, List.mem_cons] at this ⊢
      tauto

theorem Valid.mem_vals {oi : ℝ → V} {T : Tab V V} (h : Valid oi oi T) (x : ℝ) :
    oi x ∈ T.vals :=
  ValidFrom.mem_vals h x (WithBot.bot_lt_coe x)

theorem ValidFrom.exists_of_mem {oi : ℝ → V} {lo : WithBot ℝ} {iv : V} {cs : List (V × V)}
    (h : ValidFrom oi oi lo iv cs) {v : V} (hv : v ∈ iv :: valsCells cs) :
    ∃ x : ℝ, oi x = v := by
  induction cs generalizing lo iv with
  | nil =>
    obtain ⟨x, hx⟩ := exists_gt_lo lo
    simp only [valsCells, List.mem_singleton] at hv
    exact ⟨x, by rw [h x hx, hv]⟩
  | cons c cs ih =>
    obtain ⟨a, hla, h1, h2, h3⟩ := h
    simp only [valsCells, List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · obtain ⟨x, hx, hxa⟩ := exists_between_lo lo a hla
      exact ⟨x, h1 x hx hxa⟩
    · exact ⟨a, h2⟩
    · exact ih h3 (List.mem_cons.2 hv)

theorem Valid.exists_of_mem {oi : ℝ → V} {T : Tab V V} (h : Valid oi oi T) {v : V}
    (hv : v ∈ T.vals) : ∃ x : ℝ, oi x = v :=
  ValidFrom.exists_of_mem h hv

/-- `∃ x, P (oi x)` is decided by a table. -/
theorem Valid.exists_iff {oi : ℝ → V} {T : Tab V V} (h : Valid oi oi T) (P : V → Prop) :
    (∃ x, P (oi x)) ↔ ∃ v ∈ T.vals, P v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, h.mem_vals x, hx⟩
  · rintro ⟨v, hv, hP⟩
    obtain ⟨x, rfl⟩ := h.exists_of_mem hv
    exact ⟨x, hP⟩

/-! ### Merging -/

/-- Remove the points whose value has no second component. -/
def merge (iv : V) : List ((V × Option S) × V) → V × List ((V × S) × V)
  | [] => (iv, [])
  | ((_, none), _) :: cs => merge iv cs
  | ((pv, some t), iv') :: cs => (iv, ((pv, t), (merge iv' cs).1) :: (merge iv' cs).2)

theorem exists_near_left {lo : WithBot ℝ} {a : ℝ} (h : lo < a) {P : ℝ → Prop}
    (hP : ∀ᶠ x in 𝓝 a, P x) : ∃ x : ℝ, lo < x ∧ x < a ∧ P x := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨y, hy, hya⟩ := exists_between_lo lo a h
  refine ⟨max y (a - ε / 2), ?_, max_lt hya (by linarith), hP ?_⟩
  · exact lt_of_lt_of_le hy (WithBot.coe_le_coe.2 (le_max_left _ _))
  · rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right y (a - ε / 2)]
    · linarith [max_lt hya (show a - ε / 2 < a by linarith)]

theorem exists_near_right {a b : ℝ} (h : a < b) {P : ℝ → Prop}
    (hP : ∀ᶠ x in 𝓝 a, P x) : ∃ x : ℝ, a < x ∧ x < b ∧ P x := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨min ((a + b) / 2) (a + ε / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), hP ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [lt_min (show a < (a + b) / 2 by linarith) (show a < a + ε / 2 by linarith)]
  · linarith [min_le_right ((a + b) / 2) (a + ε / 2)]

theorem ValidFrom.first {oi : ℝ → V} {op : ℝ → W} {a : ℝ} {iv : V} {cs : List (W × V)}
    (h : ValidFrom oi op a iv cs) : ∃ b : ℝ, a < b ∧ ∀ x : ℝ, a < x → x < b → oi x = iv := by
  cases cs with
  | nil => exact ⟨a + 1, by linarith, fun x hx _ => h x (WithBot.coe_lt_coe.2 hx)⟩
  | cons c cs =>
    obtain ⟨b, hab, h1, -⟩ := h
    exact ⟨b, WithBot.coe_lt_coe.1 hab, fun x hx hxb => h1 x (WithBot.coe_lt_coe.2 hx) hxb⟩

theorem ValidFrom.extend {oi : ℝ → V} {op : ℝ → W} {lo : WithBot ℝ} {a : ℝ} {iv : V}
    {cs : List (W × V)} (h : ValidFrom oi op a iv cs) (hla : lo < a)
    (hl : ∀ x : ℝ, lo < x → x ≤ a → oi x = iv) : ValidFrom oi op lo iv cs := by
  cases cs with
  | nil =>
    intro x hx
    rcases le_or_gt x a with hxa | hxa
    · exact hl x hx hxa
    · exact h x (WithBot.coe_lt_coe.2 hxa)
  | cons c cs =>
    obtain ⟨b, hab, h1, h2, h3⟩ := h
    refine ⟨b, lt_trans hla hab, fun x hx hxb => ?_, h2, h3⟩
    rcases le_or_gt x a with hxa | hxa
    · exact hl x hx hxa
    · exact h1 x (WithBot.coe_lt_coe.2 hxa) hxb

theorem ValidFrom.merge {oi : ℝ → V} {o : ℝ → Option S} {sp : ℝ → S}
    (hloc : ∀ a, o a = none → ∀ᶠ x in 𝓝 a, oi x = oi a)
    (hsome : ∀ a t, o a = some t → sp a = t)
    {lo : WithBot ℝ} {iv : V} {cs : List ((V × Option S) × V)}
    (h : ValidFrom oi (fun x => (oi x, o x)) lo iv cs) :
    ValidFrom oi (fun x => (oi x, sp x)) lo (SignTable.merge iv cs).1
      (SignTable.merge iv cs).2 := by
  induction cs generalizing lo iv with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨⟨pv, t⟩, iv'⟩ := c
    obtain ⟨a, hla, h1, h2, h3⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    cases ht : o a with
    | none =>
      simp only [SignTable.merge]
      -- the values on both sides of `a` equal `oi a`
      have hl : iv = oi a := by
        obtain ⟨x, hx, hxa, hP⟩ := exists_near_left hla (hloc a ht)
        rw [← h1 x hx hxa, hP]
      obtain ⟨b, hab, hb⟩ := h3.first
      have hr : iv' = oi a := by
        obtain ⟨x, hx, hxb, hP⟩ := exists_near_right hab (hloc a ht)
        rw [← hb x hx hxb, hP]
      subst hl hr
      apply ih
      refine ValidFrom.extend h3 hla fun x hx hxa => ?_
      rcases lt_or_eq_of_le hxa with hxa | rfl
      · exact h1 x hx hxa
      · rfl
    | some t =>
      simp only [SignTable.merge]
      refine ⟨a, hla, h1, ?_, ih h3⟩
      change (oi a, sp a) = _
      rw [hsome a t ht]

/-! ### Inserting the signs of a monotone function -/

/-- An interval of the table, between `lo` and `hi` (with `hi = none` meaning `+∞`), split at the
root of the new function if its signs `slo`, `shi` at the ends are opposite. -/
def seg (slo shi : SignType) (iv : V) :
    (V × SignType) × List ((V × SignType) × (V × SignType)) :=
  if slo * shi = -1 then ((iv, slo), [((iv, 0), (iv, shi))])
  else ((iv, if slo = 0 then shi else slo), [])

/-- Insert the signs of the new function, given its sign `stop` near `+∞` and `slo` at the
start of the current interval. -/
def ins (stop slo : SignType) (iv : V) :
    List ((V × SignType) × V) → (V × SignType) × List ((V × SignType) × (V × SignType))
  | [] => seg slo stop iv
  | ((pv, sa), iv') :: cs =>
    ((seg slo sa iv).1, (seg slo sa iv).2 ++ ((pv, sa), (ins stop sa iv' cs).1) ::
      (ins stop sa iv' cs).2)

/-- A strictly monotone or antitone function takes values strictly between its values at the
ends. -/
theorem between {f : ℝ → ℝ} {a b : ℝ}
    (hf : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    (f a < f x ∧ f x < f b) ∨ (f b < f x ∧ f x < f a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, le_of_lt (hx.1.trans hx.2)⟩
  have hb : b ∈ Icc a b := ⟨le_of_lt (hx.1.trans hx.2), le_rfl⟩
  have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
  rcases hf with hf | hf
  · exact Or.inl ⟨hf ha hx' hx.1, hf hx' hb hx.2⟩
  · exact Or.inr ⟨hf hx' hb hx.2, hf ha hx' hx.1⟩

theorem sign_between {u v w : ℝ} (h : (u < v ∧ v < w) ∨ (w < v ∧ v < u))
    (hne : SignType.sign u * SignType.sign w ≠ -1) :
    SignType.sign v = if SignType.sign u = 0 then SignType.sign w else SignType.sign u := by
  have hv : ∀ a b : ℝ, (a < v ∧ v < b) ∨ (b < v ∧ v < a) → (0 ≤ a → 0 < b → 0 < v) ∧
      (a ≤ 0 → b < 0 → v < 0) ∧ (0 < a → 0 ≤ b → 0 < v) ∧ (a < 0 → b ≤ 0 → v < 0) := by
    intro a b h
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
      rcases h with h | h <;> linarith [h.1, h.2]
  obtain ⟨k1, k2, k3, k4⟩ := hv u w h
  rcases lt_trichotomy u 0 with hu | hu | hu <;> rcases lt_trichotomy w 0 with hw | hw | hw
  · rw [sign_neg hu, sign_neg (k4 hu hw.le)]; rfl
  · rw [sign_neg hu, sign_neg (k4 hu hw.le)]; rfl
  · rw [sign_neg hu, sign_pos hw] at hne; exact absurd rfl hne
  · rw [hu, sign_zero, sign_neg hw, sign_neg (k2 hu.le hw)]; rfl
  · exfalso; rcases h with h | h <;> linarith [h.1, h.2]
  · rw [hu, sign_zero, sign_pos hw, sign_pos (k1 hu.ge hw)]; rfl
  · rw [sign_pos hu, sign_neg hw] at hne; exact absurd rfl hne
  · rw [sign_pos hu, sign_pos (k3 hu hw.ge)]; rfl
  · rw [sign_pos hu, sign_pos (k3 hu hw.le)]; rfl

/-- What is known at the left end `lo` of an interval: the sign `s` there, or near `-∞`. -/
def LeftSign (f : ℝ → ℝ) : WithBot ℝ → SignType → Prop
  | ⊥, s => ∀ᶠ x in atBot, SignType.sign (f x) = s
  | (a : ℝ), s => SignType.sign (f a) = s

/-- What is known at the right end `hi` of an interval: the sign `s` there, or near `+∞`. -/
def RightSign (f : ℝ → ℝ) : WithTop ℝ → SignType → Prop
  | ⊤, s => ∀ᶠ x in atTop, SignType.sign (f x) = s
  | (a : ℝ), s => SignType.sign (f a) = s

/-- Choose a point at or near the left end, below `x`, where the sign is `s`. -/
theorem LeftSign.exists {f : ℝ → ℝ} {lo : WithBot ℝ} {s : SignType} (h : LeftSign f lo s)
    {x : ℝ} (hx : lo < x) :
    ∃ a : ℝ, a < x ∧ lo ≤ a ∧ SignType.sign (f a) = s ∧ ∀ y : ℝ, lo < y → a ≤ y ∨ y < a := by
  induction lo using WithBot.recBotCoe with
  | bot =>
    obtain ⟨M, hM⟩ := eventually_atBot.1 h
    exact ⟨min M (x - 1), by linarith [min_le_right M (x - 1)], bot_le, hM _ (min_le_left _ _),
      fun y _ => le_or_gt _ _⟩
  | coe l =>
    exact ⟨l, WithBot.coe_lt_coe.1 hx, le_rfl, h, fun y _ => le_or_gt _ _⟩

theorem RightSign.exists {f : ℝ → ℝ} {hi : WithTop ℝ} {s : SignType} (h : RightSign f hi s)
    {x : ℝ} (hx : (x : WithTop ℝ) < hi) : ∃ b : ℝ, x < b ∧ (b : WithTop ℝ) ≤ hi ∧
      SignType.sign (f b) = s := by
  induction hi using WithTop.recTopCoe with
  | top =>
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    exact ⟨max M (x + 1), by linarith [le_max_right M (x + 1)], le_top, hM _ (le_max_left _ _)⟩
  | coe h' => exact ⟨h', WithTop.coe_lt_coe.1 hx, le_rfl, h⟩

/-- `x` lies strictly between `lo` and `hi`. -/
def InI (lo : WithBot ℝ) (hi : WithTop ℝ) (x : ℝ) : Prop := lo < x ∧ (x : WithTop ℝ) < hi

theorem InI.of_le {lo : WithBot ℝ} {hi : WithTop ℝ} {a b x : ℝ} (ha : lo ≤ a)
    (hb : (b : WithTop ℝ) ≤ hi) (hx : x ∈ Ioo a b) : InI lo hi x :=
  ⟨lt_of_le_of_lt ha (WithBot.coe_lt_coe.2 hx.1), lt_of_lt_of_le (WithTop.coe_lt_coe.2 hx.2) hb⟩

/-- The analytic heart of the insertion step, on one interval. -/
theorem seg_sign {f : ℝ → ℝ} (hc : Continuous f) {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hmono : ∀ a b : ℝ, a < b → lo ≤ a → (b : WithTop ℝ) ≤ hi →
      StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    {slo shi : SignType} (hl : LeftSign f lo slo) (hr : RightSign f hi shi)
    (hne : ∃ x, InI lo hi x) :
    (slo * shi ≠ -1 → ∀ x, InI lo hi x → SignType.sign (f x) = if slo = 0 then shi else slo) ∧
    (slo * shi = -1 → ∃ c, InI lo hi c ∧ f c = 0 ∧ (∀ x, InI lo hi x → x < c →
      SignType.sign (f x) = slo) ∧ ∀ x, InI lo hi x → c < x → SignType.sign (f x) = shi) := by
  -- for `x` in the interval, choose `a < x < b` at or near the ends
  have key : ∀ x, InI lo hi x → ∃ a b : ℝ, a < x ∧ x < b ∧ lo ≤ a ∧ (b : WithTop ℝ) ≤ hi ∧
      SignType.sign (f a) = slo ∧ SignType.sign (f b) = shi := fun x hx => by
    obtain ⟨a, hax, hla, hfa, -⟩ := hl.exists hx.1
    obtain ⟨b, hxb, hbh, hfb⟩ := hr.exists hx.2
    exact ⟨a, b, hax, hxb, hla, hbh, hfa, hfb⟩
  refine ⟨fun hne x hx => ?_, fun hs => ?_⟩
  · obtain ⟨a, b, hax, hxb, hla, hbh, hfa, hfb⟩ := key x hx
    have := between (hmono a b (hax.trans hxb) hla hbh) ⟨hax, hxb⟩
    rw [sign_between this (by rwa [hfa, hfb]), hfa, hfb]
  · -- opposite signs: a root by the intermediate value theorem
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨a, b, hax, hxb, hla, hbh, hfa, hfb⟩ := key x0 hx0
    have hab : a < b := hax.trans hxb
    have hsgn : (slo = 1 ∧ shi = -1) ∨ (slo = -1 ∧ shi = 1) := by
      cases slo <;> cases shi <;> simp_all <;> exact absurd hs (by decide)
    obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Ioo a b, f c = 0 := by
      rcases hsgn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sign_eq_one_iff] at hfa
        rw [sign_eq_neg_one_iff] at hfb
        exact intermediate_value_Ioo' hab.le hc.continuousOn ⟨hfb, hfa⟩
      · rw [sign_eq_neg_one_iff] at hfa
        rw [sign_eq_one_iff] at hfb
        exact intermediate_value_Ioo hab.le hc.continuousOn ⟨hfa, hfb⟩
    have hcI : InI lo hi c := InI.of_le hla hbh hc
    have hslo : slo ≠ 0 := by rcases hsgn with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    have hshi : shi ≠ 0 := by rcases hsgn with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    refine ⟨c, hcI, hfc, fun x hx hxc => ?_, fun x hx hcx => ?_⟩
    · obtain ⟨a', -, hax', -, hla', -, hfa', -⟩ := key x hx
      have := between (hmono a' c (hax'.trans hxc) hla' hcI.2.le) ⟨hax', hxc⟩
      rw [sign_between this (by rw [hfc, sign_zero, mul_zero]; decide), hfa', if_neg hslo]
    · obtain ⟨-, b', -, hxb', -, hbh', -, hfb'⟩ := key x hx
      have := between (hmono c b' (hcx.trans hxb') hcI.1.le hbh') ⟨hcx, hxb'⟩
      rw [sign_between this (by rw [hfc, sign_zero, zero_mul]; decide), hfc, sign_zero,
        if_pos rfl, hfb']

theorem ValidFrom.ins {oi : ℝ → V} {f : ℝ → ℝ} (hc : Continuous f)
    (hmono : ∀ (a b : ℝ) (v : V), a < b → (∀ x, a < x → x < b → oi x = v) →
      StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    {stop : SignType} (htop : ∀ᶠ x in atTop, SignType.sign (f x) = stop)
    {lo : WithBot ℝ} {slo : SignType} {iv : V} {cs : List ((V × SignType) × V)}
    (hl : LeftSign f lo slo) (h : ValidFrom oi (fun x => (oi x, SignType.sign (f x))) lo iv cs) :
    ValidFrom (fun x => (oi x, SignType.sign (f x))) (fun x => (oi x, SignType.sign (f x))) lo
      (SignTable.ins stop slo iv cs).1 (SignTable.ins stop slo iv cs).2 := by
  induction cs generalizing lo slo iv with
  | nil =>
    have hm : ∀ a b : ℝ, a < b → lo ≤ a → (b : WithTop ℝ) ≤ ⊤ →
        StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := fun a b hab hla _ =>
      hmono a b iv hab fun x hx _ => h x (lt_of_le_of_lt hla (WithBot.coe_lt_coe.2 hx))
    obtain ⟨x0, hx0⟩ := exists_gt_lo lo
    have hs := seg_sign hc hm hl (hi := ⊤) htop ⟨x0, hx0, WithTop.coe_lt_top _⟩
    simp only [SignTable.ins, seg]
    by_cases hsplit : slo * stop = -1
    · rw [if_pos hsplit]
      obtain ⟨c, hc, hfc, h1, h2⟩ := hs.2 hsplit
      refine ⟨c, hc.1, fun x hx hxc => ?_, ?_, fun x hx => ?_⟩
      · dsimp only
        rw [h x hx, h1 x ⟨hx, WithTop.coe_lt_top _⟩ hxc]
      · dsimp only
        rw [h c hc.1, hfc, sign_zero]
      · have hx' : c < x := WithBot.coe_lt_coe.1 hx
        dsimp only
        rw [h x (hc.1.trans hx), h2 x ⟨hc.1.trans hx, WithTop.coe_lt_top _⟩ hx']
    · rw [if_neg hsplit]
      intro x hx
      dsimp only
      rw [h x hx, hs.1 hsplit x ⟨hx, WithTop.coe_lt_top _⟩]
  | cons c cs ih =>
    obtain ⟨⟨pv, sa⟩, iv'⟩ := c
    obtain ⟨a, hla, h1, h2, h3⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hm : ∀ u b : ℝ, u < b → lo ≤ u → (b : WithTop ℝ) ≤ (a : WithTop ℝ) →
        StrictMonoOn f (Icc u b) ∨ StrictAntiOn f (Icc u b) := fun u b hub hlu hb =>
      hmono u b iv hub fun x hx hxb => h1 x (lt_of_le_of_lt hlu (WithBot.coe_lt_coe.2 hx))
        (lt_of_lt_of_le hxb (WithTop.coe_le_coe.1 hb))
    obtain ⟨x0, hx0, hx0a⟩ := exists_between_lo lo a hla
    have hs := seg_sign hc hm hl (hi := (a : WithTop ℝ)) (shi := SignType.sign (f a))
      (show RightSign f (a : WithTop ℝ) _ from rfl) ⟨x0, hx0, WithTop.coe_lt_coe.2 hx0a⟩
    have hrest := ih (lo := a) (slo := SignType.sign (f a)) (show LeftSign f (a : WithBot ℝ) _
      from rfl) h3
    have hInI : ∀ x : ℝ, InI lo (a : WithTop ℝ) x ↔ lo < x ∧ x < a := fun x =>
      and_congr Iff.rfl WithTop.coe_lt_coe
    simp only [SignTable.ins, seg]
    by_cases hsplit : slo * SignType.sign (f a) = -1
    · rw [if_pos hsplit]
      obtain ⟨c, hc, hfc, k1, k2⟩ := hs.2 hsplit
      rw [hInI] at hc
      refine ⟨c, hc.1, fun x hx hxc => ?_, ?_, a, WithBot.coe_lt_coe.2 hc.2,
        fun x hx hxa => ?_, rfl, hrest⟩
      · dsimp only
        rw [h1 x hx (hxc.trans hc.2), k1 x ((hInI x).2 ⟨hx, hxc.trans hc.2⟩) hxc]
      · dsimp only
        rw [h1 c hc.1 hc.2, hfc, sign_zero]
      · have hx' : c < x := WithBot.coe_lt_coe.1 hx
        dsimp only
        rw [h1 x (hc.1.trans hx) hxa, k2 x ((hInI x).2 ⟨hc.1.trans hx, hxa⟩) hx']
    · rw [if_neg hsplit]
      refine ⟨a, hla, fun x hx hxa => ?_, rfl, hrest⟩
      dsimp only
      rw [h1 x hx hxa, hs.1 hsplit x ((hInI x).2 ⟨hx, hxa⟩)]

/-- Insert the signs of a new function into a table. -/
def Tab.ins (sbot stop : SignType) (T : Tab V (V × SignType)) :
    Tab (V × SignType) (V × SignType) :=
  ⟨(SignTable.ins stop sbot T.first T.cells).1, (SignTable.ins stop sbot T.first T.cells).2⟩

theorem Valid.ins {oi : ℝ → V} {f : ℝ → ℝ} (hc : Continuous f)
    (hmono : ∀ (a b : ℝ) (v : V), a < b → (∀ x, a < x → x < b → oi x = v) →
      StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    {sbot stop : SignType} (hbot : ∀ᶠ x in atBot, SignType.sign (f x) = sbot)
    (htop : ∀ᶠ x in atTop, SignType.sign (f x) = stop) {T : Tab V (V × SignType)}
    (h : Valid oi (fun x => (oi x, SignType.sign (f x))) T) :
    Valid (fun x => (oi x, SignType.sign (f x))) (fun x => (oi x, SignType.sign (f x)))
      (T.ins sbot stop) :=
  ValidFrom.ins hc hmono htop (lo := ⊥) hbot h

/-- Remove the points whose value has no second component. -/
def Tab.merge (T : Tab V (V × Option S)) : Tab V (V × S) :=
  ⟨(SignTable.merge T.first T.cells).1, (SignTable.merge T.first T.cells).2⟩

theorem Valid.merge {oi : ℝ → V} {o : ℝ → Option S} {sp : ℝ → S}
    (hloc : ∀ a, o a = none → ∀ᶠ x in 𝓝 a, oi x = oi a)
    (hsome : ∀ a t, o a = some t → sp a = t) {T : Tab V (V × Option S)}
    (h : Valid oi (fun x => (oi x, o x)) T) : Valid oi (fun x => (oi x, sp x)) T.merge :=
  ValidFrom.merge hloc hsome h

end FODecide.SignTable
